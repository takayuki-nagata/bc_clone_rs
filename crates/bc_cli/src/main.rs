// SPDX-License-Identifier: MIT

//! CLI entry point, POSIX option parsing, and REPL runner for the bc clone.
//!
//! Handles option checking on the arguments' bytes, the TTY and non-TTY execution paths, the
//! exit status (a failed write to standard output included), and mockable I/O streams for the
//! tests. SIGINT, and SIGPIPE on Unix, keep their default action.

use core::fmt::Write as FmtWrite;
use std::ffi::OsString;
use std::io::{BufRead, Write};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Arc, Mutex, PoisonError};

#[cfg(any(test, kani))]
use bc_core::verified_kernels::verified_repl_block_completeness;
use bc_core::verified_kernels::{
    CLI_ARG_END_OF_OPTIONS, CLI_ARG_FILE, CLI_ARG_OPT_CLUSTER, CLI_ARG_OPT_INVALID,
    CLI_PARSE_ERROR, CLI_PARSE_VERSION, CLI_POLICY_REJECT, CLI_POLICY_WARN,
    verified_cli_classify_arg, verified_cli_classify_option_char, verified_cli_exit_status,
    verified_cli_is_interactive, verified_cli_option_letter_len, verified_cli_parse_options,
};
use bc_core::{
    BcWriter, DEFAULT_MAX_DEPTH, Evaluator, ExtensionPolicy, InputRun, STDIN_SOURCE, UnitOutcome,
};

/// The first error of writing to a stream, shared by the stream's [`IoWriter`] and the front
/// end, which reports it (`docs/COMPATIBILITY.md` §3.1).
#[derive(Clone, Default)]
pub struct WriteStatus(Arc<Mutex<Option<std::io::Error>>>);

impl WriteStatus {
    // coverage: miri(test_output_that_cannot_be_written_stops_at_once); why: io
    /// Records `error` unless an earlier one is recorded.
    fn record(&self, error: std::io::Error) {
        let mut first = self.0.lock().unwrap_or_else(PoisonError::into_inner);
        if first.is_none() {
            *first = Some(error);
        }
    }

    // coverage: miri(test_output_that_cannot_be_written_stops_at_once); why: io, fmt
    /// The message of the first error, if a write has failed.
    fn message(&self) -> Option<String> {
        self.0
            .lock()
            .unwrap_or_else(PoisonError::into_inner)
            .as_ref()
            .map(ToString::to_string)
    }
}

/// Adapter converting any `std::io::Write + Send` into a `bc_core::BcWriter`, recording the
/// first error in its [`WriteStatus`].
pub struct IoWriter<W: Write + Send> {
    inner: W,
    status: WriteStatus,
}

impl<W: Write + Send> IoWriter<W> {
    // coverage: miri(test_io_writer_write_and_flush); why: io
    /// Creates a new IoWriter wrapping the given Write stream, recording its errors in `status`.
    pub fn new(inner: W, status: WriteStatus) -> Self {
        Self { inner, status }
    }

    // coverage: miri(test_io_writer_write_and_flush); why: io
    /// Passes the result of a write on, recording its error.
    fn check(&self, result: std::io::Result<()>) -> core::fmt::Result {
        result.map_err(|e| {
            self.status.record(e);
            core::fmt::Error
        })
    }
}

impl<W: Write + Send> FmtWrite for IoWriter<W> {
    // coverage: miri(test_io_writer_write_and_flush); why: io, trait
    fn write_str(&mut self, s: &str) -> core::fmt::Result {
        let result = self.inner.write_all(s.as_bytes());
        self.check(result)
    }
}

impl<W: Write + Send> BcWriter for IoWriter<W> {
    // coverage: miri(test_io_writer_write_and_flush); why: io, trait
    fn write_bytes(&mut self, b: &[u8]) -> core::fmt::Result {
        let result = self.inner.write_all(b);
        self.check(result)
    }

    // coverage: miri(test_io_writer_write_and_flush); why: io, trait
    fn flush(&mut self) -> core::fmt::Result {
        let result = self.inner.flush();
        self.check(result)
    }
}

// coverage: miri(test_run_repl_interactive); why: dyn, io
/// Helper to construct an Evaluator with std::io::Write streams. The errors of writing to
/// `stdout` are recorded in `out_status`; those of `stderr` are not reported (a diagnostic that
/// cannot be written cannot be reported either).
pub fn create_evaluator<O: Write + Send + 'static, E: Write + Send + 'static>(
    math_enabled: bool,
    stdout: O,
    stderr: E,
    out_status: &WriteStatus,
) -> Evaluator {
    Evaluator::new(
        math_enabled,
        Box::new(IoWriter::new(stdout, out_status.clone())),
        Box::new(IoWriter::new(stderr, WriteStatus::default())),
    )
}

/// Counts the number of open braces outside of strings and comments.
#[cfg(any(test, kani))]
pub fn count_open_braces(text: &[u8]) -> i32 {
    verified_repl_block_completeness(text).0
}

/// Checks if the block is incomplete (e.g. has open braces, or is inside an unterminated comment or string).
#[cfg(any(test, kani))]
pub fn is_block_incomplete(text: &[u8]) -> bool {
    verified_repl_block_completeness(text).1
}

thread_local! {
    /// Set while a unit runs under [`run_unit_guarded`], whose handler reports the panic itself.
    static IN_UNIT_GUARD: core::cell::Cell<bool> = const { core::cell::Cell::new(false) };
}

// coverage: miri(test_internal_panic_is_reported_and_counted); why: dyn
/// Extracts the message from a panic payload.
fn panic_message(payload: &(dyn std::any::Any + Send)) -> &str {
    payload
        .downcast_ref::<&str>()
        .copied()
        .or_else(|| payload.downcast_ref::<String>().map(String::as_str))
        .unwrap_or("unknown panic")
}

// coverage: miri(via run_non_interactive_block); why: dyn, fmt
/// Runs one input unit with `run`. `bc_core` reports every bc error through `Result`, so a
/// panic here is an internal bug; it is reported as such and counted as a failed unit instead of
/// aborting.
fn run_unit_guarded<T>(
    evaluator: &mut Evaluator,
    run: impl FnOnce(&mut Evaluator) -> T,
    failed: T,
) -> T {
    IN_UNIT_GUARD.with(|g| g.set(true));
    let result = std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| run(evaluator)));
    IN_UNIT_GUARD.with(|g| g.set(false));
    match result {
        Ok(outcome) => outcome,
        Err(payload) => {
            evaluator.reset_control_flags();
            let _ = writeln!(
                evaluator.stderr_writer(),
                "bc_clone: internal error: {}",
                panic_message(payload.as_ref())
            );
            failed
        }
    }
}

// coverage: miri(test_non_interactive_block_errors, test_internal_panic_skips_only_its_own_unit); why: dyn, io
/// Processes a complete file or standard-input text as the next input of `run`, continuing
/// after errors until its end, `quit`, or output that cannot be written
/// (`docs/COMPATIBILITY.md` §3.1). Each unit is run by the proved
/// `InputRun::run_next_unit`, which decides when the input has ended, guarded on its own; a
/// unit that panicked is counted as failed with `InputRun::record_unmodeled`.
pub fn run_non_interactive_block(
    content: Vec<u8>,
    source: &[u8],
    evaluator: &mut Evaluator,
    run: &mut InputRun,
) {
    run.start_input(content, source.to_vec());
    while let Some(outcome) = run_unit_guarded(
        evaluator,
        |ev| run.run_next_unit(ev).map(Ok),
        Some(Err(UnitOutcome::Failed)),
    ) {
        if let Err(failed) = outcome {
            run.record_unmodeled(failed);
        }
    }
}

// coverage: miri(test_run_interactive_loop_continues_the_run, test_output_that_cannot_be_written_stops_at_once, test_internal_panic_in_the_repl_skips_only_its_own_unit); why: io
/// Runs the interactive REPL as the next input of `run`, reading one line at a time and running
/// each unit as soon as its last line has been read, until the end of the input, `quit`, or
/// output that cannot be written. Each line is given to the proved
/// `InputRun::run_line`, and the end of the input to `InputRun::run_next_unit`, each guarded on
/// its own; a unit that panicked is counted as failed with `InputRun::record_unmodeled`. A read
/// error ends the input.
pub fn run_interactive_loop<R: BufRead>(
    mut reader: R,
    evaluator: &mut Evaluator,
    run: &mut InputRun,
) {
    run.start_line_input(STDIN_SOURCE.to_vec());
    loop {
        let mut bytes = Vec::new();
        match reader.read_until(b'\n', &mut bytes) {
            Ok(0) | Err(_) => break,
            Ok(_) => {}
        }
        if let Some(outcome) = run_unit_guarded(
            evaluator,
            |ev| run.run_line(ev, &bytes).map(Ok),
            Some(Err(UnitOutcome::Failed)),
        ) {
            if let Err(failed) = outcome {
                run.record_unmodeled(failed);
            }
            // After `quit` or a failed write nothing more is run.
            if run.is_stopped() {
                return;
            }
        }
    }
    while let Some(outcome) = run_unit_guarded(
        evaluator,
        |ev| run.run_next_unit(ev).map(Ok),
        Some(Err(UnitOutcome::Failed)),
    ) {
        if let Err(failed) = outcome {
            run.record_unmodeled(failed);
        }
    }
}

/// Where an entry of the classified command line came from (`run_app`).
enum ArgSource<'a> {
    /// An option letter of a group such as `-ls`: a well-formed UTF-8 sequence or one byte.
    Letter(&'a [u8]),
    /// A whole argument: a file, `--`, or a long option.
    Arg(&'a OsString),
}

// coverage: miri(test_run_app, test_option_syntax_follows_xbd_12_2, test_arguments_that_are_not_utf8); why: string, io, fmt
/// Main application entry point, extracted for testing. Returns the process exit status:
/// 0 if all input was processed without error and all output was written, 1 otherwise
/// (`docs/COMPATIBILITY.md` §3.1). The arguments are bytes and need not be UTF-8.
pub fn run_app<R, W, E>(
    args: &[OsString],
    mut stdin_reader: R,
    stdout_writer: W,
    stderr_writer: E,
    is_interactive: bool,
) -> i32
where
    R: std::io::Read + std::io::BufRead,
    W: std::io::Write + Send + 'static,
    E: std::io::Write + Send + 'static,
{
    // Classify the arguments: one entry of `kinds` per option letter and per other argument,
    // with the text it came from in `sources` for the diagnostics and the file names. The
    // verified `verified_cli_parse_options` then reads the options from left to right.
    let mut kinds = Vec::new();
    let mut sources = Vec::new();
    let mut options_ended = false;
    for arg in args.iter().skip(1) {
        let bytes = arg.as_encoded_bytes();
        let kind = verified_cli_classify_arg(bytes, options_ended);
        if kind == CLI_ARG_OPT_CLUSTER {
            // A letter takes at least one byte, so the cluster has fewer letters than the
            // argument has bytes. Bounding the rounds by that keeps the loop finite whatever
            // `pos` does (a wrong step would otherwise push letters until memory ran out).
            let mut pos = 1;
            for _ in 1..bytes.len() {
                let len = verified_cli_option_letter_len(bytes, pos);
                if len == 0 {
                    break;
                }
                let letter = &bytes[pos..pos + len];
                kinds.push(match letter {
                    [c] => verified_cli_classify_option_char(u32::from(*c)),
                    _ => CLI_ARG_OPT_INVALID,
                });
                sources.push(ArgSource::Letter(letter));
                pos += len;
            }
        } else {
            if kind == CLI_ARG_END_OF_OPTIONS {
                options_ended = true;
            }
            kinds.push(kind);
            sources.push(ArgSource::Arg(arg));
        }
    }
    let (outcome, stop, math_enabled, policy) = verified_cli_parse_options(&kinds);
    if outcome == CLI_PARSE_ERROR {
        let mut err_writer = stderr_writer;
        let parts: [&[u8]; 3] = match sources.get(stop) {
            Some(ArgSource::Letter(c)) => [b"bc: invalid option -- '", c, b"'\n"],
            Some(ArgSource::Arg(arg)) => {
                [b"bc: unrecognized option '", arg.as_encoded_bytes(), b"'\n"]
            }
            None => [b"", b"", b""],
        };
        let _ = parts.iter().try_for_each(|part| err_writer.write_all(part));
        return 1;
    }
    if outcome == CLI_PARSE_VERSION {
        let mut out_writer = stdout_writer;
        let written = writeln!(out_writer, "{}", bc_build_info::VERSION_LINE)
            .and_then(|()| out_writer.flush());
        if let Err(error) = &written {
            let mut err_writer = stderr_writer;
            let _ = writeln!(err_writer, "bc: cannot write standard output: {}", error);
        }
        return verified_cli_exit_status(0, written.is_err());
    }
    let extension_policy = if policy == CLI_POLICY_REJECT {
        ExtensionPolicy::Reject
    } else if policy == CLI_POLICY_WARN {
        ExtensionPolicy::Warn
    } else {
        ExtensionPolicy::Allow
    };
    let files: Vec<&OsString> = kinds
        .iter()
        .zip(&sources)
        .filter_map(|(&kind, source)| match source {
            ArgSource::Arg(arg) if kind == CLI_ARG_FILE => Some(*arg),
            _ => None,
        })
        .collect();
    let out_status = WriteStatus::default();
    let mut evaluator = create_evaluator(math_enabled, stdout_writer, stderr_writer, &out_status);
    evaluator.configure(
        MAX_DEPTH.load(Ordering::SeqCst),
        MAX_EVAL_DEPTH.load(Ordering::SeqCst),
        extension_policy,
    );

    // The files in order, then standard input, until `quit` or output that cannot be written.
    let mut run = InputRun::new(&evaluator);
    for filename in files {
        if run.is_stopped() {
            break;
        }
        let Ok(bytes) = std::fs::read(filename) else {
            let stderr = evaluator.stderr_writer();
            let _ = stderr
                .write_str("bc: cannot open file ")
                .and_then(|()| stderr.write_raw(filename.as_encoded_bytes()))
                .and_then(|()| stderr.write_str("\n"));
            return 1;
        };
        run_non_interactive_block(bytes, filename.as_encoded_bytes(), &mut evaluator, &mut run);
    }
    if !run.is_stopped() {
        if is_interactive {
            run_interactive_loop(stdin_reader, &mut evaluator, &mut run);
        } else {
            let mut bytes = Vec::new();
            if let Err(e) = stdin_reader.read_to_end(&mut bytes) {
                let _ = writeln!(
                    evaluator.stderr_writer(),
                    "bc: cannot read standard input: {}",
                    e
                );
                return 1;
            }
            run_non_interactive_block(bytes, STDIN_SOURCE, &mut evaluator, &mut run);
        }
    }
    let reason = out_status.message().unwrap_or_default();
    run.finish(&mut evaluator, reason.as_bytes())
}

// coverage: miri(test_internal_panic_is_reported_and_counted); why: dyn
/// Installs a panic hook that stays silent for panics inside [`run_unit_guarded`], which reports
/// them in bc's diagnostic format, and defers to the default hook otherwise.
fn install_panic_hook() {
    let default_hook = std::panic::take_hook();
    std::panic::set_hook(Box::new(move |info| {
        if !IN_UNIT_GUARD.with(|g| g.get()) {
            default_hook(info);
        }
    }));
}

/// Stack reserved for the thread that parses and evaluates the input. Only the pages actually
/// used are committed.
const ENGINE_STACK_SIZE: usize = 512 << 20;

/// Nesting limit on that stack (`docs/COMPATIBILITY.md` §2). One level takes at most about
/// 1.9 KB of stack in release builds and 16 KB in debug builds (measured on x86-64), so the
/// limit uses less than 40% (release) or 65% (debug) of `ENGINE_STACK_SIZE`.
const ENGINE_MAX_DEPTH: usize = if cfg!(debug_assertions) {
    20_000
} else {
    100_000
};

/// Nesting limit that [`run_app`] gives its evaluator: [`DEFAULT_MAX_DEPTH`] unless the input
/// runs on the large engine thread.
static MAX_DEPTH: AtomicUsize = AtomicUsize::new(DEFAULT_MAX_DEPTH);

/// Nesting limit of evaluation (`docs/COMPATIBILITY.md` §2). Evaluation runs on the heap, so it
/// does not depend on the thread's stack; it bounds the memory of runaway recursion.
const ENGINE_MAX_EVAL_DEPTH: usize = 2_000_000;

/// Evaluation limit that [`run_app`] gives its evaluator.
static MAX_EVAL_DEPTH: AtomicUsize = AtomicUsize::new(ENGINE_MAX_EVAL_DEPTH);

// coverage: shim(crates/bc_cli/tests/integration_tests.rs); why: io
/// Runs [`run_app`] on the process's standard streams.
fn run_on_stdio(args: &[OsString], is_interactive: bool) -> i32 {
    let stdin = std::io::stdin();
    run_app(
        args,
        stdin.lock(),
        std::io::stdout(),
        std::io::stderr(),
        is_interactive,
    )
}

// coverage: miri(test_run_with_engine_stack_falls_back_to_this_thread); why: io
/// Runs `run` on the engine thread that `spawn` creates, with the nesting limit
/// [`ENGINE_MAX_DEPTH`], and returns its status (1 if it panicked). If the thread cannot be
/// created (its large stack could not be reserved), runs `run` on this thread's default stack
/// with [`DEFAULT_MAX_DEPTH`].
fn run_with_engine_stack<F>(
    spawn: impl FnOnce(F) -> std::io::Result<std::thread::JoinHandle<i32>>,
    run: F,
) -> i32
where
    F: FnOnce() -> i32 + Send + Clone + 'static,
{
    MAX_DEPTH.store(ENGINE_MAX_DEPTH, Ordering::SeqCst);
    match spawn(run.clone()) {
        Ok(engine) => engine.join().unwrap_or(1),
        Err(_) => {
            MAX_DEPTH.store(DEFAULT_MAX_DEPTH, Ordering::SeqCst);
            run()
        }
    }
}

// coverage: shim(crates/bc_cli/tests/integration_tests.rs); why: io
/// Creates the engine thread, with [`ENGINE_STACK_SIZE`] bytes of stack, running `run`.
fn spawn_engine<F>(run: F) -> std::io::Result<std::thread::JoinHandle<i32>>
where
    F: FnOnce() -> i32 + Send + 'static,
{
    std::thread::Builder::new()
        .name(String::from("bc"))
        .stack_size(ENGINE_STACK_SIZE)
        .spawn(run)
}

// coverage: shim(crates/bc_cli/tests/integration_tests.rs); why: io, signal
/// Runs `bc_clone`. SIGINT keeps its default action, as POSIX specifies for `bc`, and so does
/// SIGPIPE on Unix, which the Rust runtime ignores: an interrupt or a closed pipe ends the
/// process at once (`docs/COMPATIBILITY.md` §3.1).
fn main() {
    // SAFETY: called before any other thread exists; `SIG_DFL` is a valid disposition for
    // SIGPIPE, and nothing in the process relies on SIGPIPE being ignored.
    #[cfg(unix)]
    unsafe {
        libc::signal(libc::SIGPIPE, libc::SIG_DFL);
    }
    install_panic_hook();

    let args: Vec<OsString> = std::env::args_os().collect();
    use std::io::IsTerminal;
    let is_interactive = verified_cli_is_interactive(
        std::io::stdin().is_terminal(),
        std::io::stdout().is_terminal(),
    );
    let status = run_with_engine_stack(spawn_engine, move || run_on_stdio(&args, is_interactive));
    std::process::exit(status);
}

#[cfg(test)]
mod tests {
    use super::*;
    use bc_core::RunSummary;
    use std::io::Read;

    /// Runs `content` as the only input of a new [`InputRun`], as `run_app` runs a file.
    fn run_block(content: Vec<u8>, source: &[u8], evaluator: &mut Evaluator) -> RunSummary {
        let mut run = InputRun::new(evaluator);
        run_non_interactive_block(content, source, evaluator, &mut run);
        run.summary()
    }

    /// Runs `reader` as the only input of a new [`InputRun`], as `run_app` runs an interactive
    /// standard input.
    fn repl<R: BufRead>(reader: R, evaluator: &mut Evaluator) -> RunSummary {
        let mut run = InputRun::new(evaluator);
        run_interactive_loop(reader, evaluator, &mut run);
        run.summary()
    }

    /// The command line `bc ARGS...`.
    fn os_args(args: &[&str]) -> Vec<OsString> {
        std::iter::once("bc")
            .chain(args.iter().copied())
            .map(OsString::from)
            .collect()
    }

    static TEST_MUTEX: std::sync::Mutex<()> = std::sync::Mutex::new(());

    #[derive(Clone)]
    struct TestWriter {
        buf: std::sync::Arc<std::sync::Mutex<Vec<u8>>>,
    }

    impl Write for TestWriter {
        fn write(&mut self, buf: &[u8]) -> std::io::Result<usize> {
            self.buf.lock().unwrap().write(buf)
        }
        fn flush(&mut self) -> std::io::Result<()> {
            self.buf.lock().unwrap().flush()
        }
    }

    #[test]
    fn test_count_open_braces() {
        assert_eq!(count_open_braces(b""), 0);
        assert_eq!(count_open_braces(b"{"), 1);
        assert_eq!(count_open_braces(b"}"), -1);
        assert_eq!(count_open_braces(b"/* { */"), 0);
        assert_eq!(count_open_braces(b"\"{\""), 0);
        assert_eq!(count_open_braces(b"a = 5 \\\n {"), 1);
        assert_eq!(count_open_braces(b"a = 5 \\\r\n {"), 1);
        assert_eq!(count_open_braces(b"a = \"hello \\\nworld\""), 0);
        assert_eq!(count_open_braces(b"a = \"hello \\\r\nworld\""), 0);
    }

    #[test]
    fn test_count_open_braces_and_block_incomplete_boundary_cases() {
        assert_eq!(count_open_braces(b"/* { */ { }"), 0);
        assert_eq!(count_open_braces(b"if (1) { a = 1; }"), 0);
        assert_eq!(count_open_braces(b"if (1) {\n  if (2) {\n    a = 1;\n"), 2);
        assert_eq!(count_open_braces(b"a = \"{\"\n"), 0);
        assert_eq!(count_open_braces(b"/* comment * { */ { }"), 0);

        assert!(is_block_incomplete(b"if (1) {"));
        assert!(is_block_incomplete(b"/* comment"));
        assert!(is_block_incomplete(b"\"string"));
        assert!(!is_block_incomplete(b"a = 1 + 2\n"));
        assert!(!is_block_incomplete(b"/* comment */ a = 1\n"));
    }

    #[test]
    fn test_run_repl_interactive() {
        let _guard = TEST_MUTEX.lock().unwrap();
        let input = "1 + 2\nif (1) {\n  3\n}\n";
        let stdout_buf = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
        let stderr_buf = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));

        let stdout = TestWriter {
            buf: stdout_buf.clone(),
        };
        let stderr = TestWriter {
            buf: stderr_buf.clone(),
        };

        let mut evaluator = create_evaluator(false, stdout, stderr, &WriteStatus::default());

        let summary = repl(input.as_bytes(), &mut evaluator);
        assert_eq!(summary, RunSummary::default());

        let out = String::from_utf8(stdout_buf.lock().unwrap().clone()).unwrap();
        assert_eq!(out, "3\n3\n");
    }

    #[test]
    fn test_run_interactive_loop_continues_the_run() {
        // After a file, the interactive input is the next input of the same run: it sees the
        // file's variables, its failures count in the exit status, and `quit` ends it.
        let _guard = TEST_MUTEX.lock().unwrap();
        let stdout_buf = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
        let stdout = TestWriter {
            buf: stdout_buf.clone(),
        };
        let mut evaluator = create_evaluator(false, stdout, Vec::new(), &WriteStatus::default());
        let mut run = InputRun::new(&evaluator);
        run_non_interactive_block(b"a = 4\n".to_vec(), b"f", &mut evaluator, &mut run);
        run_interactive_loop(&b"a\n1/0\n{ a\n}\nquit\n5\n"[..], &mut evaluator, &mut run);
        assert_eq!(
            run.summary(),
            RunSummary {
                errors: 1,
                quit: true,
                write_failed: false
            }
        );
        assert_eq!(run.finish(&mut evaluator, b""), 1);
        // The lines left at the end of the input are its last unit, here an incomplete one.
        let mut run2 = InputRun::new(&evaluator);
        run_interactive_loop(&b"a\n{ a"[..], &mut evaluator, &mut run2);
        assert_eq!(
            run2.summary(),
            RunSummary {
                errors: 1,
                quit: false,
                write_failed: false
            }
        );
        assert_eq!(
            String::from_utf8(stdout_buf.lock().unwrap().clone()).unwrap(),
            "4\n4\n4\n"
        );
    }

    #[test]
    fn test_run_repl_errors() {
        let _guard = TEST_MUTEX.lock().unwrap();
        let input = "1/0\n@\nsqrt(-1)\n";
        let stdout_buf = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
        let stderr_buf = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));

        let stdout = TestWriter {
            buf: stdout_buf.clone(),
        };
        let stderr = TestWriter {
            buf: stderr_buf.clone(),
        };

        let mut evaluator = create_evaluator(false, stdout, stderr, &WriteStatus::default());

        let summary = repl(input.as_bytes(), &mut evaluator);
        assert_eq!(summary.errors, 3);

        let err = String::from_utf8(stderr_buf.lock().unwrap().clone()).unwrap();
        assert_eq!(
            err,
            "Runtime error (func=(main)): Divide by zero\n\
             (standard_in) 2: illegal character: @\n\
             Runtime error (func=(main)): Square root of a negative number\n"
        );
    }

    #[test]
    fn test_non_interactive_block_errors() {
        let _guard = TEST_MUTEX.lock().unwrap();
        let content = "1/0";
        let stdout_buf = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
        let stderr_buf = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));

        let stdout = TestWriter {
            buf: stdout_buf.clone(),
        };
        let stderr = TestWriter {
            buf: stderr_buf.clone(),
        };

        let mut evaluator = create_evaluator(false, stdout, stderr, &WriteStatus::default());

        let mut run = InputRun::new(&evaluator);
        run_non_interactive_block(
            content.as_bytes().to_vec(),
            b"test.bc",
            &mut evaluator,
            &mut run,
        );
        assert_eq!(run.summary().errors, 1);
        assert_eq!(run.finish(&mut evaluator, b""), 1);

        let err = String::from_utf8(stderr_buf.lock().unwrap().clone()).unwrap();
        assert_eq!(err, "Runtime error (func=(main)): Divide by zero\n");
    }

    #[test]
    fn test_non_interactive_block_quit() {
        let _guard = TEST_MUTEX.lock().unwrap();
        let stdout_buf = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
        let stderr_buf = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
        let stdout = TestWriter {
            buf: stdout_buf.clone(),
        };
        let stderr = TestWriter {
            buf: stderr_buf.clone(),
        };
        let mut evaluator = create_evaluator(false, stdout, stderr, &WriteStatus::default());
        let summary = run_block(b"1 + 2\nquit\n3\n".to_vec(), b"test.bc", &mut evaluator);
        assert_eq!(
            summary,
            RunSummary {
                errors: 0,
                quit: true,
                write_failed: false
            }
        );
        let out = String::from_utf8(stdout_buf.lock().unwrap().clone()).unwrap();
        assert_eq!(out, "3\n");
    }

    struct PanickingWriter;
    impl Write for PanickingWriter {
        fn write(&mut self, _buf: &[u8]) -> std::io::Result<usize> {
            panic!("writer exploded");
        }
        fn flush(&mut self) -> std::io::Result<()> {
            Ok(())
        }
    }

    /// Panics on the write of `2`.
    struct PanicOnTwo(std::sync::Arc<std::sync::Mutex<Vec<u8>>>);
    impl Write for PanicOnTwo {
        fn write(&mut self, buf: &[u8]) -> std::io::Result<usize> {
            assert!(!buf.starts_with(b"2"), "writer exploded");
            self.0.lock().unwrap().write(buf)
        }
        fn flush(&mut self) -> std::io::Result<()> {
            Ok(())
        }
    }

    #[test]
    fn test_internal_panic_skips_only_its_own_unit() {
        let _guard = TEST_MUTEX.lock().unwrap();
        let stdout_buf = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
        let stderr_buf = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
        let stderr = TestWriter {
            buf: stderr_buf.clone(),
        };
        let mut evaluator = create_evaluator(
            false,
            PanicOnTwo(stdout_buf.clone()),
            stderr,
            &WriteStatus::default(),
        );
        let mut run = InputRun::new(&evaluator);
        run_non_interactive_block(b"1\n2\n3\n".to_vec(), b"test.bc", &mut evaluator, &mut run);
        assert_eq!(run.summary().errors, 1);
        assert!(!run.is_quit());
        assert_eq!(stdout_buf.lock().unwrap().as_slice(), b"1\n3\n");
        let err = String::from_utf8(stderr_buf.lock().unwrap().clone()).unwrap();
        assert_eq!(err, "bc_clone: internal error: writer exploded\n");
    }

    #[test]
    fn test_internal_panic_in_the_repl_skips_only_its_own_unit() {
        // A unit that panics, as a line or as the lines left at the end of the input.
        let _guard = TEST_MUTEX.lock().unwrap();
        for (input, out) in [(&b"1\n2\n3\n"[..], &b"1\n3\n"[..]), (b"1\n2", b"1\n")] {
            let stdout_buf = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
            let stderr_buf = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
            let stderr = TestWriter {
                buf: stderr_buf.clone(),
            };
            let mut evaluator = create_evaluator(
                false,
                PanicOnTwo(stdout_buf.clone()),
                stderr,
                &WriteStatus::default(),
            );
            let mut run = InputRun::new(&evaluator);
            run_interactive_loop(input, &mut evaluator, &mut run);
            assert_eq!(run.summary().errors, 1);
            assert!(!run.is_quit());
            assert_eq!(stdout_buf.lock().unwrap().as_slice(), out);
            let err = String::from_utf8(stderr_buf.lock().unwrap().clone()).unwrap();
            assert_eq!(err, "bc_clone: internal error: writer exploded\n");
        }
    }

    #[test]
    fn test_quit_in_a_file_after_an_error_exits_with_status_1() {
        let _guard = TEST_MUTEX.lock().unwrap();
        let path = std::env::temp_dir().join(format!("bc_clone_quit_{}.bc", std::process::id()));
        std::fs::write(&path, "1/0\nquit\n").unwrap();
        let args = [OsString::from("bc"), path.clone().into_os_string()];
        let status = run_app(&args, "2\n".as_bytes(), Vec::new(), Vec::new(), false);
        let clean = [OsString::from("bc"), path.clone().into_os_string()];
        std::fs::write(&path, "1\nquit\n").unwrap();
        let clean_status = run_app(&clean, "2\n".as_bytes(), Vec::new(), Vec::new(), false);
        let _ = std::fs::remove_file(&path);
        assert_eq!((status, clean_status), (1, 0));
    }

    #[test]
    fn test_incomplete_unit_at_end_of_input_is_reported() {
        let _guard = TEST_MUTEX.lock().unwrap();
        for interactive in [false, true] {
            let stderr_buf = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
            let stderr = TestWriter {
                buf: stderr_buf.clone(),
            };
            let mut evaluator =
                create_evaluator(false, Vec::new(), stderr, &WriteStatus::default());
            let input = "1\n{ 2\n";
            let summary = if interactive {
                repl(input.as_bytes(), &mut evaluator)
            } else {
                run_block(input.as_bytes().to_vec(), STDIN_SOURCE, &mut evaluator)
            };
            assert_eq!(summary.errors, 1);
            let err = String::from_utf8(stderr_buf.lock().unwrap().clone()).unwrap();
            assert_eq!(err, "(standard_in) 3: syntax error\n");
        }
    }

    #[test]
    fn test_internal_panic_is_reported_and_counted() {
        let _guard = TEST_MUTEX.lock().unwrap();
        let stderr_buf = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
        let stderr = TestWriter {
            buf: stderr_buf.clone(),
        };
        let mut evaluator =
            create_evaluator(false, PanickingWriter, stderr, &WriteStatus::default());
        let summary = run_block(b"1\n".to_vec(), b"test.bc", &mut evaluator);
        assert_eq!(summary.errors, 1);
        let err = String::from_utf8(stderr_buf.lock().unwrap().clone()).unwrap();
        assert_eq!(err, "bc_clone: internal error: writer exploded\n");
        assert_eq!(panic_message(&42), "unknown panic");
        assert!(PanickingWriter.flush().is_ok());

        // The hook defers to the default hook outside a guarded unit; installing it is harmless.
        install_panic_hook();
        assert!(std::panic::catch_unwind(|| panic!("outside a unit")).is_err());
    }

    struct ErrReader;
    impl std::io::Read for ErrReader {
        fn read(&mut self, _buf: &mut [u8]) -> std::io::Result<usize> {
            Err(std::io::Error::other("mock error"))
        }
    }
    impl std::io::BufRead for ErrReader {
        fn fill_buf(&mut self) -> std::io::Result<&[u8]> {
            Err(std::io::Error::other("mock error"))
        }
        fn consume(&mut self, _amt: usize) {}
    }

    #[test]
    fn test_run_repl_err_reader() {
        let _guard = TEST_MUTEX.lock().unwrap();
        let stdout_buf = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
        let stderr_buf = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
        let stdout = TestWriter { buf: stdout_buf };
        let stderr = TestWriter {
            buf: stderr_buf.clone(),
        };
        let mut evaluator = create_evaluator(false, stdout, stderr, &WriteStatus::default());

        let mut reader = ErrReader;
        let mut buf = [0; 10];
        let _ = reader.read(&mut buf);
        let _ = reader.fill_buf();
        reader.consume(0);

        assert_eq!(repl(reader, &mut evaluator), RunSummary::default());
        assert_eq!(
            run_block(b"1".to_vec(), b"test.bc", &mut evaluator,),
            RunSummary::default()
        );
    }

    #[test]
    fn test_is_block_incomplete() {
        assert!(!is_block_incomplete(b"a = 5"));
        assert!(is_block_incomplete(b"/* comment"));
        assert!(is_block_incomplete(b"\"string"));
        assert!(!is_block_incomplete(b"a = \"hello \\\nworld\""));
        assert!(!is_block_incomplete(b"a = \"hello \\\r\nworld\""));
    }

    #[test]
    fn test_run_repl_interactive_backslash_newline_and_quit() {
        let _guard = TEST_MUTEX.lock().unwrap();
        let stdout_buf = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
        let stderr_buf = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
        let stdout = TestWriter {
            buf: stdout_buf.clone(),
        };
        let stderr = TestWriter {
            buf: stderr_buf.clone(),
        };
        let mut evaluator = create_evaluator(false, stdout, stderr, &WriteStatus::default());

        // Pass lines that end in backslash-newline and quit (covers lines 288 and 317)
        let input = "a = 5 \\\n+ 10\na\nquit\n";
        let _ = repl(input.as_bytes(), &mut evaluator);

        let out_bytes = stdout_buf.lock().unwrap().clone();
        let out_str = String::from_utf8(out_bytes).unwrap();
        assert!(out_str.contains("15"));
    }

    #[test]
    fn test_run_app() {
        let _guard = TEST_MUTEX.lock().unwrap();
        let stdout_buf = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
        let stderr_buf = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));

        // A. Valid expression via stdin non-interactive
        let input = "1 + 2\n";
        let res = run_app(
            &os_args(&[]),
            input.as_bytes(),
            TestWriter {
                buf: stdout_buf.clone(),
            },
            TestWriter {
                buf: stderr_buf.clone(),
            },
            false,
        );
        assert_eq!(res, 0);
        let out_str = String::from_utf8(stdout_buf.lock().unwrap().clone()).unwrap();
        assert!(out_str.contains('3'));

        // B. Invalid CLI option
        let res_invalid = run_app(
            &os_args(&["-x"]),
            "".as_bytes(),
            TestWriter {
                buf: stdout_buf.clone(),
            },
            TestWriter {
                buf: stderr_buf.clone(),
            },
            false,
        );
        assert_eq!(res_invalid, 1);

        // C. Cannot open file
        let res_no_file = run_app(
            &os_args(&["nonexistent_file_xyz.bc"]),
            "".as_bytes(),
            TestWriter {
                buf: stdout_buf.clone(),
            },
            TestWriter {
                buf: stderr_buf.clone(),
            },
            false,
        );
        assert_eq!(res_no_file, 1);

        // D. Math library enabled (-l)
        let res_math = run_app(
            &os_args(&["-l"]),
            "s(0)\n".as_bytes(),
            TestWriter {
                buf: stdout_buf.clone(),
            },
            TestWriter {
                buf: stderr_buf.clone(),
            },
            false,
        );
        assert_eq!(res_math, 0);

        // E. Interactive mode via run_app (covers line 383)
        let input_interactive = "1 + 2\nquit\n";
        let res_interactive = run_app(
            &os_args(&[]),
            input_interactive.as_bytes(),
            TestWriter {
                buf: stdout_buf.clone(),
            },
            TestWriter {
                buf: stderr_buf.clone(),
            },
            true,
        );
        assert_eq!(res_interactive, 0);

        // F. Stdin read error via run_app (covers line 387)
        let res_err_read = run_app(
            &os_args(&[]),
            ErrReader,
            TestWriter {
                buf: stdout_buf.clone(),
            },
            TestWriter {
                buf: stderr_buf.clone(),
            },
            false,
        );
        assert_eq!(res_err_read, 1);
    }

    #[test]
    fn test_option_syntax_follows_xbd_12_2() {
        let _guard = TEST_MUTEX.lock().unwrap();
        let file = std::env::temp_dir().join(format!("bc_clone_opts_{}.bc", std::process::id()));
        std::fs::write(&file, "a = 7\n").unwrap();
        let file_name = file.to_string_lossy().into_owned();
        let run = |args: &[&str], stdin: &str| {
            let stdout_buf = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
            let stderr_buf = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
            let status = run_app(
                &os_args(args),
                stdin.as_bytes(),
                TestWriter {
                    buf: stdout_buf.clone(),
                },
                TestWriter {
                    buf: stderr_buf.clone(),
                },
                false,
            );
            let out = String::from_utf8(stdout_buf.lock().unwrap().clone()).unwrap();
            let err = String::from_utf8(stderr_buf.lock().unwrap().clone()).unwrap();
            (status, out, err)
        };

        // Grouped options (Guideline 5), in any order, and repeated letters.
        for group in ["-ls", "-sl", "-lw", "-ll"] {
            assert_eq!(
                run(&[group], "scale\n"),
                (0, "20\n".to_string(), String::new())
            );
        }
        // "--" ends the options (Guideline 10): a later "-l" is a file operand.
        assert_eq!(
            run(&["-l", "--", &file_name], "a\nscale\n"),
            (0, "7\n20\n".to_string(), String::new())
        );
        assert_eq!(
            run(&["--", "-l"], ""),
            (1, String::new(), "bc: cannot open file -l\n".to_string())
        );
        // "-" is an operand, not an option.
        assert_eq!(
            run(&["-"], ""),
            (1, String::new(), "bc: cannot open file -\n".to_string())
        );
        // The first invalid letter of a group is reported.
        assert_eq!(
            run(&["-lzq"], ""),
            (1, String::new(), "bc: invalid option -- 'z'\n".to_string())
        );
        assert_eq!(
            run(&["--mathlib"], ""),
            (
                1,
                String::new(),
                "bc: unrecognized option '--mathlib'\n".to_string()
            )
        );

        // `-v` and `--version` display the version and read nothing else: neither the files
        // nor standard input. Options are read from left to right, so an invalid option before
        // them is reported and anything after them is not read.
        let version = (
            0,
            format!("{}\n", bc_build_info::VERSION_LINE),
            String::new(),
        );
        for args in [
            &["-v"][..],
            &["--version"],
            &["-lv"],
            &["-s", "-v"],
            &["-v", "-z"],
            &["-v", "--mathlib"],
            &[&file_name, "-v"],
            &["-v", "/nonexistent/file.bc"],
        ] {
            assert_eq!(run(args, "1\n"), version, "{args:?}");
        }
        assert_eq!(
            run(&["-zv"], "1\n"),
            (1, String::new(), "bc: invalid option -- 'z'\n".to_string())
        );
        assert_eq!(
            run(&["--versio", "-v"], ""),
            (
                1,
                String::new(),
                "bc: unrecognized option '--versio'\n".to_string()
            )
        );
        // After "--", `-v` is a file operand.
        assert_eq!(
            run(&["--", "-v"], ""),
            (1, String::new(), "bc: cannot open file -v\n".to_string())
        );
        // `-s` rejects extensions of the language, not this option.
        assert_eq!(run(&["-sw", "--version"], ""), version);
        std::fs::remove_file(&file).unwrap();
    }

    #[test]
    fn test_invalid_utf8_input_is_read_as_bytes() {
        let _guard = TEST_MUTEX.lock().unwrap();
        // An invalid byte outside a string is an illegal character; inside a string it is printed
        // unchanged.
        let input: &[u8] = b"1\n\xff\n\"a\xffb\"\n2\n";
        let file =
            std::env::temp_dir().join(format!("bc_clone_invalid_utf8_{}.bc", std::process::id()));
        std::fs::write(&file, input).unwrap();
        let file_name = file.to_string_lossy().into_owned();

        let cases: [(Vec<OsString>, &[u8], bool, String); 3] = [
            (os_args(&[]), input, false, "(standard_in)".to_string()),
            (os_args(&[]), input, true, "(standard_in)".to_string()),
            (os_args(&[&file_name]), b"", false, file_name.clone()),
        ];
        for (args, stdin, interactive, source) in cases {
            let stdout_buf = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
            let stderr_buf = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
            let status = run_app(
                &args,
                stdin,
                TestWriter {
                    buf: stdout_buf.clone(),
                },
                TestWriter {
                    buf: stderr_buf.clone(),
                },
                interactive,
            );
            assert_eq!(status, 1);
            assert_eq!(*stdout_buf.lock().unwrap(), b"1\na\xffb2\n");
            let err = String::from_utf8(stderr_buf.lock().unwrap().clone()).unwrap();
            assert_eq!(err, format!("{source} 2: illegal character: \\377\n"));
        }
        std::fs::remove_file(&file).unwrap();
    }

    #[test]
    fn test_non_interactive_block_quit_flag_ok_path() {
        let _guard = TEST_MUTEX.lock().unwrap();
        // A quit flag already set when a unit finishes stops processing.
        // Pre-set quit_flag so the evaluator executes normally but the
        // outer loop detects the flag and returns Err(0).
        let stdout_buf = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
        let stderr_buf = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
        let stdout = TestWriter {
            buf: stdout_buf.clone(),
        };
        let stderr = TestWriter {
            buf: stderr_buf.clone(),
        };
        let mut evaluator = create_evaluator(false, stdout, stderr, &WriteStatus::default());
        evaluator.request_quit();
        let summary = run_block(b"1\n".to_vec(), b"test.bc", &mut evaluator);
        assert!(summary.quit);
    }

    #[test]
    fn test_interactive_loop_quit_flag_ok_path() {
        let _guard = TEST_MUTEX.lock().unwrap();
        // A quit flag already set when a unit finishes stops processing.
        let stdout_buf = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
        let stderr_buf = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
        let stdout = TestWriter {
            buf: stdout_buf.clone(),
        };
        let stderr = TestWriter {
            buf: stderr_buf.clone(),
        };
        let mut evaluator = create_evaluator(false, stdout, stderr, &WriteStatus::default());
        evaluator.request_quit();
        let input = "1\n";
        let summary = repl(input.as_bytes(), &mut evaluator);
        assert!(summary.quit);
    }

    #[test]
    fn test_run_repl_crlf_backslash_newline() {
        let _guard = TEST_MUTEX.lock().unwrap();
        let stdout_buf = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
        let stderr_buf = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
        let stdout = TestWriter {
            buf: stdout_buf.clone(),
        };
        let stderr = TestWriter {
            buf: stderr_buf.clone(),
        };
        let mut evaluator = create_evaluator(false, stdout, stderr, &WriteStatus::default());

        let input = "a = 5 \\\r\n+ 10\r\na\r\nquit\r\n";
        let _ = repl(input.as_bytes(), &mut evaluator);

        let out_bytes = stdout_buf.lock().unwrap().clone();
        let out_str = String::from_utf8(out_bytes).unwrap();
        assert!(out_str.contains("15"));
    }

    #[test]
    fn test_line_wrapping_70_chars_and_ibase_warnings() {
        let _guard = TEST_MUTEX.lock().unwrap();
        let stdout_buf = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
        let stderr_buf = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
        let stdout = TestWriter {
            buf: stdout_buf.clone(),
        };
        let stderr = TestWriter {
            buf: stderr_buf.clone(),
        };
        let mut evaluator = create_evaluator(false, stdout, stderr, &WriteStatus::default());

        // Evaluate 10^80 to test 70-character POSIX line wrapping and ibase > 16 warning
        let input = "scale = 0\n10^80\nibase = 17\n";
        let _ = repl(input.as_bytes(), &mut evaluator);

        let out_bytes = stdout_buf.lock().unwrap().clone();
        let out_str = String::from_utf8(out_bytes).unwrap();
        assert!(out_str.contains("\\\n"));

        let err_bytes = stderr_buf.lock().unwrap().clone();
        let err_str = String::from_utf8(err_bytes).unwrap();
        assert!(err_str.contains("ibase too large"));
    }

    #[test]
    fn test_repl_accumulator_comment_and_string_edge_cases() {
        // Comment boundary conditions
        assert!(is_block_incomplete(b"/*"));
        assert!(is_block_incomplete(b"a = 10 /* comment"));
        assert!(!is_block_incomplete(b"/* comment */ a = 5"));
        assert_eq!(count_open_braces(b"/* { */"), 0);

        // String boundary conditions
        assert!(is_block_incomplete(b"\"hello"));
        assert!(!is_block_incomplete(b"\"hello world\""));
        assert_eq!(count_open_braces(b"\"{\""), 0);

        // Block incomplete conditions
        assert!(is_block_incomplete(b"if (1) {"));
        assert!(!is_block_incomplete(b"a = 5\n"));
    }

    #[test]
    fn test_count_open_braces_and_block_incomplete_string_escapes() {
        // 1. Backslash-LF and CRLF continuation inside strings in count_open_braces
        assert_eq!(count_open_braces(b"\"str \\\n {\""), 0);
        assert_eq!(count_open_braces(b"\"str \\\r\n {\""), 0);
        assert_eq!(count_open_braces(b"\"str \\\r {\""), 0);
        assert_eq!(count_open_braces(b"/* comment \\\n { */"), 0);
        assert_eq!(count_open_braces(b"/* *** { ***/"), 0);
        assert_eq!(count_open_braces(b"/* * / { */"), 0);

        // 2. is_block_incomplete string backslash continuation
        assert!(is_block_incomplete(b"\"str \\\n"));
        assert!(is_block_incomplete(b"\"str \\\r\n"));
        assert!(is_block_incomplete(b"\"str \\\r"));
        assert!(is_block_incomplete(b"/* ***"));
        assert!(!is_block_incomplete(b"/* *** */ a = 1\n"));
        assert!(!is_block_incomplete(b"\"str \\\n\" a = 1\n"));
        assert!(!is_block_incomplete(b"\"str \\\r\n\" a = 1\n"));
    }

    #[test]
    fn test_offset_comment_and_string_brace_counting() {
        // Non-zero index offsets for comment and string skips (kills += vs *= mutants)
        assert_eq!(count_open_braces(b"abc/* */{"), 1);
        assert_eq!(count_open_braces(b"\"0123\\\n{\""), 0);
        assert_eq!(count_open_braces(b"\"0123\\\r\n{\""), 0);

        assert!(is_block_incomplete(b"abc/* */{"));
        assert!(is_block_incomplete(b"\"0123\\\n"));
        assert!(is_block_incomplete(b"\"0123\\\r\n"));
    }

    #[test]
    fn test_string_backslash_non_crlf_and_comment_slash_boundaries() {
        // String with backslash followed by ordinary non-CRLF character (e.g. \x)
        assert_eq!(count_open_braces(b"\"a \\x\" {"), 1);
        assert!(is_block_incomplete(b"\"a \\x\" {"));

        // Comment ending with extra asterisks: /***/ {
        assert_eq!(count_open_braces(b"/***/{"), 1);
        assert!(is_block_incomplete(b"/***/{"));

        // Comment with slash inside: /* / */ {
        assert_eq!(count_open_braces(b"/* / */{"), 1);
        assert!(is_block_incomplete(b"/* / */{"));
    }

    /// Takes `left` writes, and then fails.
    struct LimitedWriter {
        buf: std::sync::Arc<std::sync::Mutex<Vec<u8>>>,
        left: usize,
    }
    impl Write for LimitedWriter {
        fn write(&mut self, buf: &[u8]) -> std::io::Result<usize> {
            let no_space = || std::io::Error::other("no space");
            self.left = self.left.checked_sub(1).ok_or_else(no_space)?;
            self.buf.lock().unwrap().write(buf)
        }
        fn flush(&mut self) -> std::io::Result<()> {
            Ok(())
        }
    }

    struct FailingFlushWriter;
    impl Write for FailingFlushWriter {
        fn write(&mut self, buf: &[u8]) -> std::io::Result<usize> {
            Ok(buf.len())
        }
        fn flush(&mut self) -> std::io::Result<()> {
            Err(std::io::Error::other("flush failure"))
        }
    }

    #[test]
    fn test_io_writer_write_and_flush() {
        let mut failing = IoWriter::new(FailingFlushWriter, WriteStatus::default());
        assert!(failing.flush().is_err());

        let status = WriteStatus::default();
        let mut success = IoWriter::new(Vec::new(), status.clone());
        assert!(FmtWrite::write_str(&mut success, "hello").is_ok());
        assert!(BcWriter::write_bytes(&mut success, b" \xff").is_ok());
        assert!(success.flush().is_ok());
        assert!(success.check(Ok(())).is_ok());
        assert_eq!(success.inner, b"hello \xff");
        assert_eq!(status.message(), None);

        // Every failure is recorded in the shared status, the first one kept.
        let status = WriteStatus::default();
        let mut full = IoWriter::new(FullWriter, status.clone());
        assert!(BcWriter::write_bytes(&mut full, b"1").is_err());
        assert_eq!(status.message().as_deref(), Some("no space"));
        assert!(FmtWrite::write_str(&mut full, "2").is_err());
        assert!(full.check(Err(std::io::Error::other("later"))).is_err());
        assert_eq!(status.message().as_deref(), Some("no space"));
        let status = WriteStatus::default();
        let mut failing = IoWriter::new(FailingFlushWriter, status.clone());
        assert!(BcWriter::write_bytes(&mut failing, b"1").is_ok());
        assert_eq!(status.message(), None);
        assert!(BcWriter::flush(&mut failing).is_err());
        assert_eq!(status.message().as_deref(), Some("flush failure"));
    }

    #[test]
    fn test_version_that_cannot_be_written_exits_with_status_1() {
        let args = os_args(&["-v"]);
        let stderr = TestWriter {
            buf: std::sync::Arc::new(std::sync::Mutex::new(Vec::new())),
        };
        assert_eq!(
            run_app(&args, &b""[..], FailingFlushWriter, stderr.clone(), false),
            1
        );
        assert_eq!(
            stderr.buf.lock().unwrap().as_slice(),
            b"bc: cannot write standard output: flush failure\n"
        );
        assert_eq!(run_app(&args, &b""[..], Vec::new(), Vec::new(), false), 0);
    }

    /// Runs `run_app` with `args` after `bc` and returns the status, stdout and stderr.
    fn run_bytes(args: Vec<OsString>, stdin: &[u8], interactive: bool) -> (i32, Vec<u8>, Vec<u8>) {
        let stdout_buf = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
        let stderr_buf = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
        let mut argv = os_args(&[]);
        argv.extend(args);
        let status = run_app(
            &argv,
            stdin,
            TestWriter {
                buf: stdout_buf.clone(),
            },
            TestWriter {
                buf: stderr_buf.clone(),
            },
            interactive,
        );
        let out = stdout_buf.lock().unwrap().clone();
        let err = stderr_buf.lock().unwrap().clone();
        (status, out, err)
    }

    /// Arguments are bytes: an option letter that is not UTF-8 is reported as that byte, a
    /// well-formed sequence as itself, and a file name is opened and named as it is.
    #[cfg(unix)]
    #[test]
    fn test_arguments_that_are_not_utf8() {
        use std::os::unix::ffi::OsStringExt;
        let _guard = TEST_MUTEX.lock().unwrap();
        let arg = |b: &[u8]| OsString::from_vec(b.to_vec());

        let mut err = Vec::new();
        let stderr = TestWriter {
            buf: std::sync::Arc::new(std::sync::Mutex::new(Vec::new())),
        };
        let status = run_app(
            &[OsString::from("bc"), arg(b"-l\xffs")],
            &b""[..],
            Vec::new(),
            stderr.clone(),
            false,
        );
        err.extend_from_slice(&stderr.buf.lock().unwrap());
        assert_eq!(
            (status, err),
            (1, b"bc: invalid option -- '\xff'\n".to_vec())
        );
        assert_eq!(
            run_bytes(vec![arg("-lé".as_bytes())], b"", false),
            (
                1,
                Vec::new(),
                "bc: invalid option -- 'é'\n".as_bytes().to_vec()
            )
        );
        // A truncated sequence is one byte, and the letters before it are read.
        assert_eq!(
            run_bytes(vec![arg(b"-v\xc3")], b"", false).0,
            0,
            "`-v` ends the reading before the invalid letter"
        );
        assert_eq!(
            run_bytes(vec![arg(b"--\xff")], b"", false),
            (
                1,
                Vec::new(),
                b"bc: unrecognized option '--\xff'\n".to_vec()
            )
        );

        let dir = std::env::temp_dir();
        let mut name = format!("bc_clone_bytes_{}_", std::process::id()).into_bytes();
        name.extend_from_slice(b"\xff.bc");
        let path = dir.join(arg(&name));
        let mut expected_name = path.clone().into_os_string().into_vec();

        // A file that does not exist is named byte for byte.
        let mut expected = b"bc: cannot open file ".to_vec();
        expected.extend_from_slice(&expected_name);
        expected.push(b'\n');
        assert_eq!(
            run_bytes(vec![path.clone().into_os_string()], b"", false),
            (1, Vec::new(), expected)
        );

        // A file that exists is read, and its diagnostics name it byte for byte.
        std::fs::write(&path, b"1\n@\n").unwrap();
        let result = run_bytes(vec![path.clone().into_os_string()], b"2\n", false);
        std::fs::remove_file(&path).unwrap();
        expected_name.extend_from_slice(b" 2: illegal character: @\n");
        assert_eq!(result, (1, b"1\n2\n".to_vec(), expected_name));
    }

    /// Fails every write with "no space".
    struct FullWriter;
    impl Write for FullWriter {
        fn write(&mut self, _buf: &[u8]) -> std::io::Result<usize> {
            Err(std::io::Error::other("no space"))
        }
        fn flush(&mut self) -> std::io::Result<()> {
            Ok(())
        }
    }

    /// Output that cannot be written stops processing at the print that failed: the failure is
    /// reported once and the status is 1, whether the write or its flush fails, in a file, in
    /// piped standard input and in the REPL.
    #[test]
    fn test_output_that_cannot_be_written_stops_at_once() {
        let _guard = TEST_MUTEX.lock().unwrap();
        let run = |stdout: Box<dyn Fn() -> Box<dyn Write + Send>>, interactive: bool| {
            let stderr_buf = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
            // The second unit would report a runtime error and the third would print again.
            let status = run_app(
                &os_args(&[]),
                &b"1\n1/0\n3\n"[..],
                stdout(),
                TestWriter {
                    buf: stderr_buf.clone(),
                },
                interactive,
            );
            let err = String::from_utf8(stderr_buf.lock().unwrap().clone()).unwrap();
            (status, err)
        };
        for interactive in [false, true] {
            assert_eq!(
                run(Box::new(|| Box::new(FullWriter)), interactive),
                (
                    1,
                    "bc: cannot write standard output: no space\n".to_string()
                )
            );
            assert_eq!(
                run(Box::new(|| Box::new(FailingFlushWriter)), interactive),
                (
                    1,
                    "bc: cannot write standard output: flush failure\n".to_string()
                )
            );
        }

        // The loops themselves stop at the print that failed: `1/0` is not run.
        for interactive in [false, true] {
            let status = WriteStatus::default();
            let mut evaluator = create_evaluator(false, FullWriter, Vec::new(), &status);
            let summary = if interactive {
                let mut run = InputRun::new(&evaluator);
                run_interactive_loop(&b"1\n1/0\n"[..], &mut evaluator, &mut run);
                run.summary()
            } else {
                run_block(b"1\n1/0\n".to_vec(), b"f", &mut evaluator)
            };
            assert!(summary.write_failed && !summary.quit && summary.errors == 1);
            assert_eq!(status.message().as_deref(), Some("no space"));
        }

        // Nothing after the failed print runs, in its unit (which need not end) or after it.
        for interactive in [false, true] {
            for (input, left, out) in [
                (&b"1\n\"a\";2;3;1/0\n1/0\n"[..], 2, &b"1\na"[..]),
                (b"for (i=0; i<9; i++) i\n1/0\n", 3, b"0\n1\n2\n"),
                (b"define f() { 1; 2; return (1/0) }\nf()\n", 1, b"1\n"),
                (b"while (1) 1\n", 1, b"1\n"),
            ] {
                let buf = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
                let err = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
                let status = run_app(
                    &os_args(&[]),
                    input,
                    LimitedWriter {
                        buf: buf.clone(),
                        left,
                    },
                    TestWriter { buf: err.clone() },
                    interactive,
                );
                assert_eq!(status, 1);
                assert_eq!(buf.lock().unwrap().as_slice(), out);
                assert_eq!(
                    err.lock().unwrap().as_slice(),
                    b"bc: cannot write standard output: no space\n"
                );
            }
        }

        // A file whose output fails stops before the next file and standard input.
        let path = std::env::temp_dir().join(format!("bc_clone_full_{}.bc", std::process::id()));
        std::fs::write(&path, "1\n").unwrap();
        let stderr_buf = std::sync::Arc::new(std::sync::Mutex::new(Vec::new()));
        let status = run_app(
            &[
                OsString::from("bc"),
                path.clone().into_os_string(),
                OsString::from("/nonexistent/file.bc"),
            ],
            &b"1/0\n"[..],
            FullWriter,
            TestWriter {
                buf: stderr_buf.clone(),
            },
            false,
        );
        std::fs::remove_file(&path).unwrap();
        assert_eq!(status, 1);
        assert_eq!(
            String::from_utf8(stderr_buf.lock().unwrap().clone()).unwrap(),
            "bc: cannot write standard output: no space\n"
        );

        // Only the first error is kept.
        let status = WriteStatus::default();
        assert_eq!(status.message(), None);
        status.record(std::io::Error::other("first"));
        status.record(std::io::Error::other("second"));
        assert_eq!(status.message().as_deref(), Some("first"));
    }

    #[test]
    fn test_run_with_engine_stack_falls_back_to_this_thread() {
        let _guard = TEST_MUTEX.lock().unwrap();
        fn depth() -> i32 {
            i32::try_from(MAX_DEPTH.load(Ordering::SeqCst)).unwrap()
        }
        fn on_thread<F: FnOnce() -> i32 + Send + 'static>(
            f: F,
        ) -> std::io::Result<std::thread::JoinHandle<i32>> {
            Ok(std::thread::spawn(f))
        }
        fn no_thread<F>(_: F) -> std::io::Result<std::thread::JoinHandle<i32>> {
            Err(std::io::Error::other("no stack"))
        }
        let engine = i32::try_from(ENGINE_MAX_DEPTH).unwrap();
        let default = i32::try_from(DEFAULT_MAX_DEPTH).unwrap();

        // On the engine thread, with the engine's nesting limit.
        let main_thread = std::thread::current().id();
        let elsewhere = move || {
            assert_ne!(std::thread::current().id(), main_thread);
            depth() + 1
        };
        assert_eq!(run_with_engine_stack(on_thread, elsewhere), engine + 1);
        // Without the thread, here, with the default limit.
        let here = move || {
            assert_eq!(std::thread::current().id(), main_thread);
            depth() + 2
        };
        assert_eq!(run_with_engine_stack(no_thread, here), default + 2);
        // A panic of the engine thread gives status 1.
        let panics = || -> i32 { panic!("engine exploded") };
        assert_eq!(run_with_engine_stack(on_thread, panics), 1);

        MAX_DEPTH.store(DEFAULT_MAX_DEPTH, Ordering::SeqCst);
    }
}

#[cfg(kani)]
mod kani_proofs {
    use super::*;

    /// Verifies that `count_open_braces` and `is_block_incomplete` never panic and maintain
    /// strict consistency across arbitrary symbolic byte strings of up to 8 bytes.
    #[kani::proof]
    #[kani::unwind(9)]
    fn proof_cli_count_open_braces_and_incomplete() {
        let raw: [u8; 8] = kani::any();
        let len: usize = kani::any();
        kani::assume(len <= 8);
        let s = &raw[..len];

        let braces = count_open_braces(s);
        let incomplete = is_block_incomplete(s);
        assert!(braces >= -(len as i32) && braces <= (len as i32));
        if braces > 0 {
            assert!(incomplete);
        }
    }
}
