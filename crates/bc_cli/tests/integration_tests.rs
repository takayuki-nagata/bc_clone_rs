// SPDX-License-Identifier: MIT

//! Differential E2E integration tests comparing the bc_clone binary to the system bc utility.

mod common;

use common::{
    check_differential, expected_exit_code, normalize_gnu_stderr, run_command, run_command_raw,
};
use std::process::{Command, Stdio};

#[test]
fn test_basic_arithmetic() {
    let programs = [
        "1 + 2",
        "5 - 3",
        "4 * 3",
        "10 / 3",
        "10 % 3",
        "-5 + 3",
        "3 * -2",
        "2^3",
        "2^0",
        "2.5^2",
        "2.5^0",
        "2.5^-2",
        "1.2345 + 5.6789",
        "10.000 - 0.001",
        "0.1234 * 0.5678",
        "1 / 7",
        "1.0 / 7",
        "3.2 % 1",
        "0 % 5",
        "2^-3",
    ];
    for prog in &programs {
        check_differential(prog, &[]);
    }
}

#[test]
fn test_precedence_and_associativity() {
    let programs = [
        "2 + 3 * 4",
        "2 * 3 + 4",
        "10 - 4 - 3",
        "2 ^ 3 ^ 2",
        "(2 + 3) * 4",
        "2 * (3 + 4)",
        "2 + 3 * 4 ^ 2",
        "2 * 3 ^ 2 + 4",
        "a = 3; b = 4; a + b",
        "a = b = 5; a * b",
        "a = 2; b = 3; c = 4; a += b *= c; a; b; c",
    ];
    for prog in &programs {
        check_differential(prog, &[]);
    }
}

#[test]
fn test_incr_decr() {
    let programs = [
        "a = 5; ++a",
        "a = 5; a++",
        "a = 5; --a",
        "a = 5; a--",
        "a = 5; b = ++a; a; b",
        "a = 5; b = a++; a; b",
        "a = 5; b = --a; a; b",
        "a = 5; b = a--; a; b",
        "a = 5; ++a + a++",
        "a = 5; a[0] = 10; ++a[0]; a[0]++",
        "scale = 5; a = 2.5; ++a; a++",
    ];
    for prog in &programs {
        check_differential(prog, &[]);
    }
}

#[test]
fn test_scale_propagation() {
    let programs = [
        "scale = 5; 3 / 2",
        "scale = 0; 3 / 2",
        "scale = 10; 1 / 3",
        "scale = 2; a = 1.23; b = 4.567; a + b",
        "scale = 2; a = 1.23; b = 4.567; a - b",
        "scale = 2; a = 1.23; b = 4.567; a * b",
        "scale = 2; a = 1.23; b = 4.567; a / b",
        "scale = 2; a = 1.23; b = 4.567; a % b",
        "scale = 5; 2.5 ^ 3",
        "scale = 5; 2.5 ^ -3",
        "scale = 2; scale",
        "scale = 3; a = scale = 5; scale; a",
    ];
    for prog in &programs {
        check_differential(prog, &[]);
    }
}

#[test]
fn test_builtin_functions() {
    let programs = [
        "length(123.45)",
        "length(0.0012)",
        "length(0)",
        "length(-12.34)",
        "length(001.20)",
        "length(0.000)",
        "length(100.00)",
        "scale(123.45)",
        "scale(0.0012)",
        "scale(0)",
        "scale(-12.34)",
        "scale(001.20)",
        "sqrt(2)",
        "scale = 5; sqrt(2)",
        "scale = 2; sqrt(0.04)",
        "scale = 1; sqrt(0.04)",
        "sqrt(0)",
        "sqrt(100)",
        "length(sqrt(2))",
        "scale(sqrt(2))",
    ];
    for prog in &programs {
        check_differential(prog, &[]);
    }
}

#[test]
fn test_builtin_errors() {
    check_differential("sqrt(-2)", &[]);
    check_differential("1 / 0", &[]);
    check_differential("1 % 0", &[]);
    check_differential("a = 1; a /= 0", &[]);
    check_differential("a = 1; a %= 0", &[]);
}

#[test]
fn test_variables_and_arrays() {
    let programs = [
        "a = 5; a",
        "z = 10; z",
        "a[0] = 5; a[0]",
        "a[10] = 20; a[10]",
        "a[1.9] = 15; a[1]",
        "a[0]; a[1]; a[100]",
        "scale = 2; a[5.5] = 2.5; a[5]; scale(a[5])",
        "a = 2; a[2] = 5; a; a[2]",
    ];
    for prog in &programs {
        check_differential(prog, &[]);
    }
}

#[test]
fn test_bases() {
    let programs = [
        "ibase = 8; 10",
        "ibase = 16; A",
        "ibase = 16; FF",
        "ibase = 16; 1A.8",
        "obase = 2; 10",
        "obase = 8; 10",
        "obase = 16; 255",
        "obase = 25; 1024",
        "obase = 125; 1024",
        "scale = 2; obase = 8; 0.15",
        "scale = 2; obase = 16; 0.5/1",
        "scale = 2; obase = 25; 1.04",
        "scale = 2; obase = 25; 0.00",
        "scale = 2; obase = 25; 0.04",
        "scale = 2; obase = 25; -0.04",
        "ibase = 8; obase = 12; 10",
        "ibase = A; obase = A; 10",
        "ibase = 16; a = FF; obase = 10; a",
    ];
    for prog in &programs {
        check_differential(prog, &[]);
    }
}

#[test]
fn test_line_wrapping() {
    let programs = [
        "2^300",
        "obase=25; 2^150",
        "\"12345678901234567890123456789012345678901234567890123456789012345678901234567890\"",
    ];
    for prog in &programs {
        check_differential(prog, &[]);
    }
}

#[test]
fn test_control_flow() {
    let programs = [
        "if (1 == 1) 5",
        "if (1 == 0) 5",
        "if (1 < 2) 10",
        "a = 0; while (a < 5) a = a + 1; a",
        "a = 0; for (i = 0; i < 5; ++i) a = a + i; a; i",
        "a = 0; while (1) { a = a + 1; if (a == 3) break; }; a",
        "a = 0; for (i = 0; 1; ++i) { a = a + i; if (i == 4) break; }; a; i",
        "1; quit; 2",
        "if (1 == 1) { 10; 20; }",
        "a = 1; if (a) 5",
    ];
    for prog in &programs {
        check_differential(prog, &[]);
    }
}

#[test]
fn test_functions_and_scoping() {
    let programs = [
        "define f(x) { return (x * 2); }; f(5)",
        "define f() { a = 10; }; f()",
        "a = 100;\ndefine f() { auto a; a = 5; g(); };\ndefine g() { a; };\nf(); a",
        "a[0] = 100;\ndefine f() { auto a[]; a[0] = 5; g(); };\ndefine g() { a[0]; };\nf(); a[0]",
        "define f(x[]) { x[0] = 99; return(x[0]); };\na[0] = 5;\nf(a[]); a[0]",
        "define f(x) { if (x <= 1) return(1); return (x * f(x-1)); }; f(5)",
        "define fib(n) { if (n <= 1) return(n); return (fib(n-1) + fib(n-2)); }; fib(8)",
        "define f() { return (1); }; f(); define f() { return (2); }; f()",
    ];
    for prog in &programs {
        check_differential(prog, &[]);
    }
}

#[test]
fn test_math_library() {
    let flags = ["-l"];
    let programs = [
        "s(0)",
        "s(0.5)",
        "s(-0.5)",
        "s(4)",
        "s(-4)",
        "c(0)",
        "c(0.5)",
        "c(-0.5)",
        "c(4)",
        "c(-4)",
        "a(0)",
        "a(1)",
        "a(-1)",
        "a(0.5)",
        "l(1)",
        "l(2)",
        "l(0.5)",
        "e(0)",
        "e(1)",
        "e(-1)",
        "e(0.5)",
        "j(0, 0)",
        "j(0, 1.5)",
        "j(1, 2.0)",
        "j(2, 2.5)",
        "j(-2, 2.5)",
        "s(c(0.5))",
        "a(s(1)/c(1))",
        "scale = 25; s(1.0)",
        "scale = 10; e(1)",
    ];
    for prog in &programs {
        check_differential(prog, &flags);
    }
}

#[test]
fn test_math_library_errors() {
    let flags = ["-l"];
    check_differential("l(-1)", &flags);
    check_differential("l(0)", &flags);
}

#[test]
fn test_lexical_rules() {
    let programs = [
        "1 /* comment */ + 2",
        "1 /* multi-line\ncomment */ + 2",
        "a = 5\n b = 10\n a + b",
        "a = 5 + \\\n10; a",
        "\"hello world\"",
        "\"hello \\\nworld\"",
        "1.2\\\n34 + 1",
    ];
    for prog in &programs {
        check_differential(prog, &[]);
    }
}

#[test]
fn test_e2e_complex_calculations() {
    let complex_program = "
    scale = 15
    define pi() {
        return (4 * a(1))
    }
    
    define taylor_sin(x, n) {
        auto sum, term, i
        sum = 0
        term = x
        for (i = 1; i <= n; ++i) {
            sum = sum + term
            term = -term * x * x / ((2*i) * (2*i + 1))
        }
        return (sum)
    }

    p = pi()
    p
    s(p/6)
    taylor_sin(p/6, 10)

    obase = 16
    \"pi in base 16: \"
    p
    
    obase = 10
    define test_scoping(n) {
        auto val[], i
        for (i = 0; i < n; ++i) {
            val[i] = i * i
        }
        return (sum_array(val[], n))
    }
    
    define sum_array(arr[], size) {
        auto i, s
        s = 0
        for (i = 0; i < size; ++i) {
            s = s + arr[i]
        }
        return (s)
    }
    
    test_scoping(10)
    
    a = 10
    b = 20
    if (a < b) {
        if (b > 15) {
            \"ok\"
        }
    }
    ";
    check_differential(complex_program, &["-l"]);
}

#[test]
fn test_parser_and_evaluator_edge_cases() {
    check_differential("a = 5; a ^= 2; a", &[]);
    check_differential("a = 5; a -= 2; a", &[]);
    check_differential("5 >= 2", &[]);
    check_differential("5 != 2", &[]);
    check_differential("{ 1 }", &[]);
    check_differential("define f() { return; }; f()", &[]);
    check_differential("a", &[]);
    check_differential("1.2 > 1.23", &[]);
    check_differential("1.23 > 1.2", &[]);
    check_differential("++a; a", &[]);
    check_differential("++a[0]; a[0]", &[]);
    check_differential("scale = 5; ++scale; scale", &[]);
    check_differential("ibase = 10; ++ibase; ibase", &[]);
    check_differential("obase = 10; ++obase; obase", &[]);
    check_differential("define f(x[]) { return(1); }; f(a[])", &[]);
    check_differential("define f() { while(1) { return(42); }; }; f()", &[]);
    check_differential(
        "define g() { for(i=0; i<10; ++i) { return(42); }; }; g()",
        &[],
    );

    check_differential("f(1)", &[]);
}

#[test]
fn test_ibase_warnings_direct() {
    let bin_path = env!("CARGO_BIN_EXE_bc_clone");
    let (code1, stdout1, stderr1) = run_command(bin_path, &[], "ibase = 1; ibase\n");
    assert_eq!(code1, 0);
    assert_eq!(stdout1.trim(), "2");
    assert!(stderr1.contains("warning") || stderr1.contains("too small"));

    let (code2, stdout2, stderr2) = run_command(bin_path, &[], "ibase = 17; ibase\n");
    assert_eq!(code2, 0);
    assert_eq!(stdout2.trim(), "16");
    assert!(stderr2.contains("warning") || stderr2.contains("too large"));
}

#[test]
fn test_scale_register_preservation() {
    let programs = [
        "scale = 5; s(0.5); scale",
        "scale = 3; c(0.2); scale",
        "scale = 7; a(1); scale",
        "scale = 2; l(2); scale",
        "scale = 4; e(1); scale",
        "scale = 6; j(1, 2); scale",
    ];
    for prog in &programs {
        check_differential(prog, &["-l"]);
    }
}

#[test]
fn test_gnu_extension_return() {
    let programs = [
        "define f(x) { return x * 2; }; f(5)",
        "define f(x) { if (x == 0) return 0; return x + f(x-1); }; f(5)",
        "define f() { return; }; f()",
    ];
    for prog in &programs {
        check_differential(prog, &[]);
    }
}

#[test]
fn test_user_fib_sqrt_demo() {
    let demo_program = "
    scale = 5
    \"--- Complex Calculation Demo ---\\n\"
    \"1. Fibonacci Function\\n\"
    define fib(n) {
        auto a, b, c, i
        a = 0; b = 1
        if (n == 0) return a
        if (n == 1) return b
        for (i = 2; i <= n; ++i) {
            c = a + b
            a = b
            b = c
        }
        return b
    }
    \"fib(12) = \"
    fib(12)
    \"2. Square Root\\n\"
    \"sqrt(fib(12)) = \"
    sqrt(fib(12))
    \"3. Math Library (e^1)\\n\"
    \"e(1) = \"
    e(1)
    ";
    check_differential(demo_program, &["-l"]);
}

#[test]
fn test_clone_cli_invalid_option() {
    let bin_path = env!("CARGO_BIN_EXE_bc_clone");
    let (code, _, stderr) = run_command(bin_path, &["-x"], "");
    assert_eq!(code, 1);
    assert!(stderr.contains("invalid option"));
}

/// The commit `HEAD` of the git repository whose top level is the workspace root, if there is
/// one (the condition under which `bc_build_info`'s build script reads the commit from git).
fn workspace_head() -> Option<String> {
    let root = std::path::Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../..")
        .canonicalize()
        .ok()?;
    let git = |args: &[&str]| {
        let output = Command::new("git")
            .arg("-C")
            .arg(&root)
            .args(args)
            .output()
            .ok()?;
        let text = String::from_utf8(output.stdout).ok()?;
        output
            .status
            .success()
            .then(|| String::from(text.trim_end()))
    };
    let top_level = std::path::PathBuf::from(git(&["rev-parse", "--show-toplevel"])?)
        .canonicalize()
        .ok()?;
    if top_level != root {
        return None;
    }
    git(&["rev-parse", "--verify", "HEAD"])
}

/// `-v` and `--version` print `bc_clone VERSION (COMMIT)` and exit with status 0 without
/// reading standard input. GNU bc prints another text, so this is not a differential test.
#[test]
fn test_clone_cli_version() {
    let bin_path = env!("CARGO_BIN_EXE_bc_clone");
    for args in [&["-v"][..], &["--version"], &["-l", "-v", "missing.bc"]] {
        let (code, stdout, stderr) = run_command(bin_path, args, "1\n");
        assert_eq!((code, stderr.as_str()), (0, ""), "{args:?}");
        let line = stdout
            .strip_suffix('\n')
            .and_then(|l| l.strip_prefix("bc_clone "))
            .unwrap_or_else(|| panic!("{stdout:?}"));
        let (version, commit) = line
            .split_once(" (")
            .unwrap_or_else(|| panic!("{stdout:?}"));
        assert_eq!(version, env!("CARGO_PKG_VERSION"));
        let commit = commit
            .strip_suffix(')')
            .unwrap_or_else(|| panic!("{stdout:?}"));
        let hash = commit.strip_suffix("-dirty").unwrap_or(commit);
        assert!(
            commit == "unknown"
                || option_env!("BC_CLONE_GIT_COMMIT").is_some()
                || (hash.len() == 7
                    && hash
                        .bytes()
                        .all(|b| b.is_ascii_digit() || (b'a'..=b'f').contains(&b))),
            "{stdout:?}"
        );
        // In the work tree of the workspace, the build script of `bc_build_info` names HEAD
        // (a copy elsewhere, such as cargo-mutants' in `target/`, gives `unknown`). The script
        // reruns when a watched git file changes, which misses a few ways of moving HEAD (a
        // branch kept only in `packed-refs` and moved without touching the index, the reftable
        // backend, a binary built before a commit); a stale commit then fails here, and
        // `cargo clean -p bc_build_info` rebuilds it.
        if let (None, Some(head)) = (option_env!("BC_CLONE_GIT_COMMIT"), workspace_head()) {
            assert!(
                hash.len() == 7 && head.starts_with(hash),
                "{stdout:?} {head}"
            );
        }
    }
    let (code, stdout, stderr) = run_command(bin_path, &["--version=1"], "");
    assert_eq!((code, stdout.as_str()), (1, ""));
    assert!(stderr.contains("unrecognized option '--version=1'"));
}

#[test]
fn test_clone_cli_files() {
    let temp_dir = std::env::temp_dir();
    let file_path = temp_dir.join("test_file.bc");
    std::fs::write(&file_path, "3 * 5\n").unwrap();
    let file_path_str = file_path.to_str().unwrap();

    let bin_path = env!("CARGO_BIN_EXE_bc_clone");
    let (code, stdout, _) = run_command(bin_path, &[file_path_str], "");
    assert_eq!(code, 0);
    assert_eq!(stdout.trim(), "15");

    let _ = std::fs::remove_file(file_path);

    let (code2, _, stderr2) = run_command(bin_path, &["non_existent_file.bc"], "");
    assert_eq!(code2, 1);
    assert!(stderr2.contains("cannot open file"));
}

#[test]
fn test_clone_cli_file_quit() {
    let temp_dir = std::env::temp_dir();
    let file_path = temp_dir.join("quit.bc");
    std::fs::write(&file_path, "1\nquit\n2\n").unwrap();
    let file_path_str = file_path.to_str().unwrap();

    let bin_path = env!("CARGO_BIN_EXE_bc_clone");
    let (code, stdout, _) = run_command(bin_path, &[file_path_str], "");
    assert_eq!(code, 0);
    assert_eq!(stdout.trim(), "1");

    let _ = std::fs::remove_file(file_path);
}

#[test]
fn test_clone_cli_multiple_files_and_stdin() {
    let temp_dir = std::env::temp_dir();
    let p1 = temp_dir.join("test1.bc");
    p1.write_to_file_content("a = 10\n");
    let p2 = temp_dir.join("test2.bc");
    p2.write_to_file_content("b = 20; a + b\n");

    let bin_path = env!("CARGO_BIN_EXE_bc_clone");
    let (code, stdout, _) =
        run_command(bin_path, &[p1.to_str().unwrap(), p2.to_str().unwrap()], "");
    assert_eq!(code, 0);
    assert_eq!(stdout.trim(), "30");

    let _ = std::fs::remove_file(&p1);
    let _ = std::fs::remove_file(&p2);

    let p3 = temp_dir.join("test_stdin.bc");
    p3.write_to_file_content("scale = 5\n");
    let (code2, stdout2, _) = run_command(bin_path, &[p3.to_str().unwrap()], "1 / 3\n");
    assert_eq!(code2, 0);
    assert_eq!(stdout2.trim(), ".33333");

    let _ = std::fs::remove_file(&p3);
}

#[test]
fn test_clone_cli_math_scale() {
    let bin_path = env!("CARGO_BIN_EXE_bc_clone");
    let (code, stdout, _) = run_command(bin_path, &["-l"], "scale\n");
    assert_eq!(code, 0);
    assert_eq!(stdout.trim(), "20");
}

trait WriteHelper {
    fn write_to_file_content(&self, content: &str);
}

impl WriteHelper for std::path::PathBuf {
    fn write_to_file_content(&self, content: &str) {
        std::fs::write(self, content).unwrap();
    }
}

/// Starts `bc_clone` with SIGINT at its default action, whatever the test runner inherited (a
/// background job of a non-interactive shell starts with SIGINT ignored).
#[cfg(unix)]
fn spawn_with_default_sigint(cmd: &mut Command) -> std::process::Child {
    use std::os::unix::process::CommandExt;
    // SAFETY: `signal` is async-signal-safe, and the closure touches nothing else.
    unsafe {
        cmd.pre_exec(|| {
            libc::signal(libc::SIGINT, libc::SIG_DFL);
            Ok(())
        });
    }
    cmd.spawn().expect("failed to spawn")
}

/// Waits at most `secs` seconds for `child`, killing it if it is still running.
#[cfg(unix)]
fn wait_at_most(child: &mut std::process::Child, secs: u64) -> std::process::ExitStatus {
    let deadline = std::time::Instant::now() + std::time::Duration::from_secs(secs);
    loop {
        if let Some(status) = child.try_wait().expect("failed to wait") {
            return status;
        }
        if std::time::Instant::now() > deadline {
            let _ = child.kill();
            panic!("bc_clone did not end within {secs} s");
        }
        std::thread::sleep(std::time::Duration::from_millis(20));
    }
}

/// SIGINT keeps its default action, as POSIX specifies for `bc`: the process ends by the
/// signal, without a message, even while it reads its input.
#[cfg(unix)]
#[test]
fn test_real_ctrlc_signal() {
    use std::io::Read;
    use std::os::unix::process::ExitStatusExt;
    let bin_path = env!("CARGO_BIN_EXE_bc_clone");
    let mut child = spawn_with_default_sigint(
        Command::new(bin_path)
            .stdin(Stdio::piped())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped()),
    );
    // Held open, so that `bc_clone` is still reading when the signal arrives.
    let stdin = child.stdin.take();
    std::thread::sleep(std::time::Duration::from_millis(300));
    let pid = libc::pid_t::try_from(child.id()).unwrap();
    // SAFETY: sends a signal to the child, which has not been reaped yet.
    assert_eq!(unsafe { libc::kill(pid, libc::SIGINT) }, 0);
    let status = wait_at_most(&mut child, 10);
    drop(stdin);
    let mut stderr = String::new();
    child
        .stderr
        .take()
        .unwrap()
        .read_to_string(&mut stderr)
        .unwrap();
    assert_eq!(status.signal(), Some(libc::SIGINT), "{status:?}");
    assert_eq!(stderr, "");
}

/// A closed pipe on standard output ends `bc_clone` by SIGPIPE, as it does a C program, even
/// in the middle of a unit that never ends.
#[cfg(unix)]
#[test]
fn test_closed_pipe_ends_by_sigpipe() {
    use std::io::{Read, Write};
    use std::os::unix::process::ExitStatusExt;
    let bin_path = env!("CARGO_BIN_EXE_bc_clone");
    let mut child = Command::new(bin_path)
        .stdin(Stdio::piped())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("failed to spawn");
    let mut stdin = child.stdin.take().unwrap();
    stdin.write_all(b"while (1) 1\n").unwrap();
    drop(stdin);
    let mut stdout = child.stdout.take().unwrap();
    let mut first = [0u8; 2];
    stdout.read_exact(&mut first).unwrap();
    assert_eq!(&first, b"1\n");
    drop(stdout);
    let status = wait_at_most(&mut child, 20);
    assert_eq!(status.signal(), Some(libc::SIGPIPE), "{status:?}");
}

/// Output that cannot be written (`/dev/full`) stops processing at once, even in a unit that
/// never ends, is reported once, and makes the status 1; GNU bc exits with 0.
#[cfg(target_os = "linux")]
#[test]
fn test_output_to_a_full_device_fails() {
    let Ok(full) = std::fs::OpenOptions::new().write(true).open("/dev/full") else {
        eprintln!("skipped: no /dev/full");
        return;
    };
    let bin_path = env!("CARGO_BIN_EXE_bc_clone");
    for input in [&b"1\n1/0\n"[..], b"1; 1/0\n", b"while (1) 1\n"] {
        let mut child = Command::new(bin_path)
            .stdin(Stdio::piped())
            .stdout(full.try_clone().unwrap())
            .stderr(Stdio::piped())
            .spawn()
            .expect("failed to spawn");
        {
            use std::io::Write;
            let mut stdin = child.stdin.take().unwrap();
            stdin.write_all(input).unwrap();
        }
        let status = wait_at_most(&mut child, 20);
        assert_eq!(status.code(), Some(1));
        let output = child.wait_with_output().unwrap();
        let stderr = String::from_utf8_lossy(&output.stderr);
        assert!(
            stderr.starts_with("bc: cannot write standard output: ") && stderr.lines().count() == 1,
            "{stderr}"
        );
    }
}

/// A file name that is not UTF-8 is opened, and named byte for byte in the diagnostics, as
/// GNU bc does.
#[cfg(unix)]
#[test]
fn test_file_name_that_is_not_utf8() {
    use std::os::unix::ffi::{OsStrExt, OsStringExt};
    let bin_path = env!("CARGO_BIN_EXE_bc_clone");
    let mut name = format!("bc_clone_it_bytes_{}_", std::process::id()).into_bytes();
    name.extend_from_slice(b"\xff.bc");
    let path = std::env::temp_dir().join(std::ffi::OsString::from_vec(name));
    let name_bytes = path.as_os_str().as_bytes().to_vec();

    let missing = Command::new(bin_path)
        .arg(&path)
        .stdin(Stdio::null())
        .output()
        .unwrap();
    let mut expected = b"bc: cannot open file ".to_vec();
    expected.extend_from_slice(&name_bytes);
    expected.push(b'\n');
    assert_eq!((missing.status.code(), missing.stderr), (Some(1), expected));

    std::fs::write(&path, b"1\n@\n").unwrap();
    let found = Command::new(bin_path)
        .arg(&path)
        .stdin(Stdio::null())
        .output()
        .unwrap();
    std::fs::remove_file(&path).unwrap();
    let mut expected = name_bytes;
    expected.extend_from_slice(b" 2: illegal character: @\n");
    assert_eq!(
        (found.status.code(), found.stdout, found.stderr),
        (Some(1), b"1\n".to_vec(), expected)
    );
}

/// Error recovery per input unit, diagnostics, and exit status (`docs/COMPATIBILITY.md` §3).
#[test]
fn test_error_recovery_and_diagnostics() {
    let programs = [
        "1/0\n2+2",
        "1/0; 5\n7",
        "x = 5\n{ 1/0; x = 6 }\nx",
        "define f(x) { x = 99; return (1/0) }\nx = 5; f(1); x\nx",
        "define f() { return (sqrt(-1)) }\nf()",
        "define g() { return (1 % 0) }\ndefine f() { return (g()) }\nf()",
        "define f(x) { return (x) }\nf()\nf(1, 2)",
        "1\n2\n3 +\n4",
        "@\n1",
        "1 + * 2\n3",
        "1/0\nquit\n2",
        "scale = 3; x = 1/0; x",
    ];
    for prog in &programs {
        check_differential(prog, &[]);
    }
}

/// Syntax diagnostics name the file operand, and errors in an earlier file do not stop later
/// input from being processed.
#[test]
fn test_error_diagnostics_in_file_operands() {
    let path = std::env::temp_dir().join(format!("bc_clone_err_{}.bc", std::process::id()));
    std::fs::write(&path, "1\n1 + * 2\n1/0\n").unwrap();
    let path_str = path.to_str().unwrap();

    let (bc_code, bc_out, bc_err) = run_command("bc", &[path_str], "5\n");
    let bin_path = env!("CARGO_BIN_EXE_bc_clone");
    let (clone_code, clone_out, clone_err) = run_command(bin_path, &[path_str], "5\n");
    let _ = std::fs::remove_file(&path);

    let expected_err = normalize_gnu_stderr(&bc_err);
    assert_eq!(clone_out, bc_out);
    assert_eq!(clone_err, expected_err);
    assert_eq!(clone_code, expected_exit_code(bc_code, &expected_err));
    assert_eq!(clone_code, 1);
}

/// Register clamping, array subscript bounds, exponent rules, and digits >= ibase
/// (`docs/COMPATIBILITY.md` §2, §3.3), where bc_clone and GNU bc agree.
#[test]
fn test_limits_matching_gnu() {
    let programs = [
        "scale = -0.5; scale",
        "scale = 2.7; scale",
        "ibase = -5; ibase",
        "ibase = 1; ibase",
        "obase = 1; obase",
        "obase = -3; obase",
        "obase = 99999999999; obase",
        "x = (scale = 2.7); x",
        "a[1.5] = 3; a[1]",
        "a[-0.5] = 4; a[0]",
        "a[16777215] = 1; a[16777215]",
        "a[16777216] = 2",
        "x = a[-1]",
        "define f(n) { return (a[n]) }\nf(-1)",
        "ibase = 2; 12",
        "ibase = 2; 3",
        "ibase = 2; 1.1",
        "2^2.0",
        "2^2.5",
        "x = 2; x ^= 0.5; x",
        "2^9223372036854775808",
        "2^-9223372036854775809",
    ];
    for prog in &programs {
        check_differential(prog, &[]);
    }
    check_differential("scale = 3; l(0)", &["-l"]);
    check_differential("scale = 0; l(-1)", &["-l"]);
}

/// Implementation-defined limits that differ from GNU bc (`docs/COMPATIBILITY.md` §2, §5).
#[test]
fn test_limits_specific_to_bc_clone() {
    let bin_path = env!("CARGO_BIN_EXE_bc_clone");
    let cases: [(&str, &str, &str, i32); 6] = [
        (
            "scale = 99999999999999999999; scale\n",
            "1000000000\n",
            "Runtime warning (func=(main)): scale too large, set to 1000000000\n",
            0,
        ),
        (
            // Previously the scale was truncated to 32 bits and this printed 1.
            "scale = 4294967297; scale\n",
            "1000000000\n",
            "Runtime warning (func=(main)): scale too large, set to 1000000000\n",
            0,
        ),
        (
            "ibase = 20; ibase\n",
            "16\n",
            "Runtime warning (func=(main)): ibase too large, set to 16\n",
            0,
        ),
        (
            "0.5 ^ 2000000000\n1\n",
            "1\n",
            "Runtime error (func=(main)): scale too large\n",
            1,
        ),
        (
            "scale = 1000000000; 1 % 0.1\n2\n",
            "2\n",
            "Runtime error (func=(main)): scale too large\n",
            1,
        ),
        (
            "scale = 999999999; ++scale; ++scale; scale\n",
            "1000000000\n1000000000\n1000000000\n",
            "Runtime warning (func=(main)): scale too large, set to 1000000000\n",
            0,
        ),
    ];
    for (input, out, err, code) in cases {
        let (c, o, e) = run_command(bin_path, &[], input);
        assert_eq!(
            (o.as_str(), e.as_str(), c),
            (out, err, code),
            "input: {:?}",
            input
        );
    }
}

/// Checks a `-l` result against the exact value truncated toward zero
/// (`docs/COMPATIBILITY.md` §3.4).
///
/// The reference is GNU bc evaluated at `scale + 100` and then truncated; GNU's own argument
/// reduction loses digits for large arguments, hence the generous margin. Truncation is
/// ill-conditioned when the true value lies within the reference error of a multiple of
/// 10^-scale, so the truncations of the reference ± 10^-(scale+90) are accepted as well.
fn check_math_oracle(scale: usize, expr: &str) {
    let hi = scale + 100;
    let eps = scale + 90;
    let reference_prog =
        format!("scale={hi}; v={expr}; e=10^-{eps}; scale={scale}; v/1; (v+e)/1; (v-e)/1\n");
    let (_, reference, _) = run_command("bc", &["-l"], &reference_prog);
    let accepted: Vec<String> = reference
        .replace("\\\n", "")
        .lines()
        .map(str::to_string)
        .collect();

    let bin_path = env!("CARGO_BIN_EXE_bc_clone");
    let (code, out, err) = run_command(bin_path, &["-l"], &format!("scale={scale}; {expr}\n"));
    let got = out.replace("\\\n", "");
    let got = got.trim_end();
    assert_eq!((code, err.as_str()), (0, ""), "scale={scale}; {expr}");
    assert!(
        accepted.iter().any(|a| a == got),
        "scale={scale}; {expr}\nexpected one of {accepted:?}\ngot {got:?}"
    );
}

#[test]
fn test_math_library_against_high_precision_oracle() {
    let exprs = [
        "s(0)",
        "s(1)",
        "s(-3.14159)",
        "s(1000000)",
        "s(-10^30)",
        "s(10^40)",
        "s(7^50)",
        "c(0)",
        "c(355)",
        "c(-12345.678)",
        "c(10^40)",
        "a(0.001)",
        "a(-1)",
        "a(10^30)",
        "l(0.000000000000000000000000000001)",
        "l(2)",
        "l(123456789.123)",
        "l(100000000000000000000000000000000000000000000000000)",
        "e(-100)",
        "e(0.0000001)",
        "e(230.5)",
        "j(0,100)",
        "j(-3,7)",
        "j(20,1)",
        "j(2,-30)",
        // Around the thresholds below which e(x) and j(n,x) truncate to 0 without being
        // computed: x = -2.3026·(scale+1), and |n| >= max(3·ceil(|x|), 4·(scale+1)).
        "e(-0.5)",
        "e(-2.3025)",
        "e(-2.3026)",
        "e(-13.8155)",
        "e(-13.8156)",
        "e(-48.3545)",
        "e(-48.3546)",
        "j(4,1)",
        "j(-4,1)",
        "j(24,8)",
        "j(-25,8)",
        "j(83,27)",
        "j(84,27)",
    ];
    for scale in [0, 5, 20] {
        for expr in exprs {
            check_math_oracle(scale, expr);
        }
    }
}

/// Assignment targets, printing of assignment statements, and misplaced `break`/`return`.
#[test]
fn test_assignment_and_statement_placement() {
    let programs = [
        "A = 1; A",
        "1 = 2",
        "(a) = 2",
        "a[1] = 2 = 3",
        "a + b = 3; b",
        "-a = 5; a",
        "(a = 5)",
        "-(a = 5)",
        "x = (a = 3) + 1; x",
        "a = 1 + b = 2; a; b",
        "a = b = c = 4; a + b + c",
        "break\n1",
        "{ break }\n1",
        "define f() { break }\n1",
        "if (1) return\n1",
        "return (2)\n1",
        "define f() { while (1) { return (1) } }; f()",
        "for (i = 0; i < 3; i++) { if (i == 1) break }; i",
    ];
    for prog in &programs {
        check_differential(prog, &[]);
    }
}

/// `-s` rejects and `-w` warns about the extensions in `docs/COMPATIBILITY.md` §4, with GNU bc's
/// diagnostics; POSIX programs are unaffected.
#[test]
fn test_extension_policy_flags() {
    let programs = [
        "abc = 1; abc",
        "1 < 2",
        "2 == 2; 3",
        "define f(x) {\nreturn x\n}\nf(2)",
        "define f(x) { return (x) }\nf(2)",
        "define f() {\nauto ab\nreturn (1)\n}",
        "define fn() {\nreturn (1)\n}",
        "define f(ab) {\nreturn (1)\n}",
        "define f(x[]) {\nreturn (1)\n}\nf(ab[])",
        "x = 1; if (x) 5",
        "define f(x[]) {\nreturn (x[0])\n}\na[0] = 7; f(a[])",
        "for (i = 0; i < 2; i++) i",
    ];
    for flag in ["-s", "-w"] {
        for prog in &programs {
            check_differential(prog, &[flag]);
        }
    }
}

/// A named expression is evaluated once, before the right-hand side (found by the differential
/// proptest: `a[i++] += 5` used to evaluate `i++` twice and `c += c++` added the new value).
#[test]
fn test_assignment_target_evaluated_once_first() {
    let programs = [
        "i = 0; a[i++] += 5; i; a[0]; a[1]",
        "i = 0; a[i++]++; i; a[0]; a[1]",
        "i = 0; ++a[i++]; i; a[0]",
        "i = 0; x = a[i++]--; i; x; a[0]",
        "c = 5; c += c++; c",
        "c = 5; c -= c--; c",
        "c = 5; c *= (c = 2); c",
        "i = 0; a[i++] = i; a[0]; a[1]",
        "i = 5; i = i++; i",
        "define f(p) {\nauto q\nq = p\nreturn (q)\n}\nf(1)\np = 2; q = 3; p + q",
    ];
    for prog in &programs {
        check_differential(prog, &[]);
    }
}

/// Regressions for mutants that survived the full `cargo mutants` run.
#[test]
fn test_mutation_regressions() {
    let programs = [
        // A backslash in a string that is not a line continuation is printed as is.
        "\"a\\bcd\"",
        // The loop depth is restored after a loop body, so this `break` is outside any loop.
        "{ while (0) 1; break }\n2",
    ];
    for prog in &programs {
        check_differential(prog, &[]);
    }
}

/// A NUL or other control character is an illegal character, not the end of input: the
/// diagnostic is printed and the next input unit still runs.
#[test]
fn test_control_characters_in_input() {
    let programs = ["3\u{0}4\n5", "1\u{1}\n\u{7f}\n2"];
    for prog in &programs {
        check_differential(prog, &[]);
    }
}

/// Input is bytes and is not decoded: the bytes of a string are printed unchanged, UTF-8 or
/// not, and an invalid byte outside a string is an illegal character
/// (`docs/COMPATIBILITY.md` §3.1, §3.2). Output is compared as bytes.
#[test]
fn test_invalid_utf8_in_strings_is_printed_unchanged() {
    let programs: [&[u8]; 3] = [
        b"\"a\xffb\"\n1\n",
        b"\"\xed\xa0\x80\"\n\"\xe2\x82\"\n\"\xc0\x80\"\n2\n",
        b"\"\xc3\xa9\"\n\xff\n3\n",
    ];
    for prog in programs {
        let (gnu_code, gnu_out, gnu_err) = run_command_raw("bc", &[], &[], prog);
        let expected_err = normalize_gnu_stderr(&String::from_utf8_lossy(&gnu_err));
        let (code, out, err) = run_command_raw(env!("CARGO_BIN_EXE_bc_clone"), &[], &[], prog);
        assert_eq!(out, gnu_out, "stdout of {prog:?}");
        assert_eq!(
            String::from_utf8_lossy(&err),
            expected_err,
            "stderr of {prog:?}"
        );
        assert_eq!(
            code,
            expected_exit_code(gnu_code, &expected_err),
            "status of {prog:?}"
        );
    }
}

/// Math library arguments far outside the computable range: a result that truncates to 0 is
/// returned exactly, and anything else is an error rather than a wrong value or a crash.
#[test]
fn test_math_library_extreme_arguments() {
    let bin = env!("CARGO_BIN_EXE_bc_clone");
    let cases = [
        ("e(-(10^20))", "0\n", ""),
        ("e(-(2000000001))", "0\n", ""),
        (
            "e(10^20)",
            "",
            "Runtime error (func=(main)): argument too large\n",
        ),
        (
            "e(2000000001)",
            "",
            "Runtime error (func=(main)): argument too large\n",
        ),
        ("j(10^20, 1)", "0\n", ""),
        ("j(-(10^20), -1)", "0\n", ""),
        ("j(-9223372036854775808, 1)", "0\n", ""),
        ("j(9223372036854775808, 1.5)", "0\n", ""),
        (
            "j(10^20, 10^20)",
            "",
            "Runtime error (func=(main)): argument too large\n",
        ),
    ];
    for (expr, out, err) in cases {
        let (code, stdout, stderr) = run_command(bin, &["-l"], &format!("{expr}\n"));
        assert_eq!((stdout.as_str(), stderr.as_str()), (out, err), "{expr}");
        assert_eq!(code, i32::from(!err.is_empty()), "{expr}");
    }
}

/// Deep nesting runs on the CLI's large engine stack and deep recursion on the heap, and input
/// beyond either nesting limit is an error rather than a stack overflow or memory exhaustion
/// (`docs/COMPATIBILITY.md` §2). The sizes are within the limits of debug builds too. Reaching
/// the evaluation limit takes about 630 MB, so the unit tests of `bc_core` check it with a small
/// limit instead.
#[test]
fn test_deep_nesting_and_recursion() {
    let bin = env!("CARGO_BIN_EXE_bc_clone");
    let recursion = |n: usize| {
        format!("define f(n) {{\nif (n == 0) return (0)\nreturn (f(n - 1))\n}}\nf({n})\n")
    };
    let cases = [
        (recursion(5_000), "0\n".to_string(), ""),
        (recursion(200_000), "0\n".to_string(), ""),
        (
            format!("1{}\n", "+1".repeat(15_000)),
            "15001\n".to_string(),
            "",
        ),
        (
            format!("{}1{}\n", "(".repeat(15_000), ")".repeat(15_000)),
            "1\n".to_string(),
            "",
        ),
        (
            format!("1{}\n", "+1".repeat(300_000)),
            String::new(),
            "(standard_in) 1: nesting too deep\n",
        ),
        (
            format!("{}1{}\n", "{".repeat(300_000), "}".repeat(300_000)),
            String::new(),
            "(standard_in) 1: nesting too deep\n",
        ),
    ];
    for (input, out, err) in &cases {
        let (code, stdout, stderr) = run_command(bin, &[], input);
        let label = &input[..input.len().min(40)];
        assert_eq!(
            (stdout.as_str(), stderr.as_str()),
            (out.as_str(), *err),
            "{label}"
        );
        assert_eq!(code, i32::from(!err.is_empty()), "{label}");
    }
}

/// Numeric constants in a function body use the `ibase` in effect when the function was
/// invoked (POSIX), even after the body assigns `ibase`; top-level constants use the current one.
#[test]
fn test_ibase_of_function_constants() {
    let programs = [
        "define f() {\nibase = 16\nreturn (10)\n}\nf()\n10",
        "define f() {\nreturn (10)\n}\nibase = 16\nf()",
        "define g() {\nreturn (10)\n}\ndefine f() {\nibase = 16\nreturn (g() + 10)\n}\nf()",
        "define f(x) {\nreturn (x + 10)\n}\nf(ibase = 16)\n10",
        "define f() {\nibase = 2\n1/0\n}\nf()\n10\n11",
    ];
    for prog in &programs {
        check_differential(prog, &[]);
    }
}
