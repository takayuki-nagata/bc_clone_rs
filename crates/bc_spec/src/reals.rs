// SPDX-License-Identifier: MIT

//! The functions of the math library (`-l`): `s`, `c`, `a`, `l`, `e` and `j`.
//!
//! Their results are the exact values truncated toward zero at `scale`
//! (`docs/COMPATIBILITY.md` §3.4). The exact values are those of the real functions declared
//! without a definition in `trusted_reals` (`sin_r`, …): Verus has no theory of limits, so
//! `bc_core` states the facts of real analysis it needs about them as axioms
//! (`bc_core/src/trusted_math.rs`).
//!
//! `math_call` is not computable, so the oracle cannot run it. Its compiled form
//! (`trusted_math_exec::exec_math_call`) ends the oracle with `NOT_MODELED` instead of
//! returning, so a program that calls one of these functions leaves the oracle's model at the
//! call, while one that only loads the library (`scale` starts at 20) runs on it.

use crate::num::*;
use crate::power::*;
use crate::spec_num::*;
pub use crate::trusted_reals::*;
use vstd::prelude::*;

verus! {

/// (−1)^k.
pub open spec fn sign_r(k: nat) -> real {
    if k % 2 == 0 {
        1real
    } else {
        -1real
    }
}

/// The truncation of y toward zero.
pub open spec fn trunc_r(y: real) -> int {
    if y >= 0real {
        y.floor()
    } else {
        -((-y).floor())
    }
}

/// `-l`'s `j(n, x)` for an integer order: J_n(x), with J_−n(x) = (−1)^n J_n(x) (DLMF §10.4).
pub open spec fn bessel_int_r(n: int, x: real) -> real {
    if n >= 0 {
        bessel_r(n as nat, x)
    } else {
        sign_r((-n) as nat) * bessel_r((-n) as nat, x)
    }
}

/// The largest integer part of `|x|` that `e(x)` and `j(n, x)` accept (`bc_core`'s
/// `EXP_ARG_MAX`).
pub open spec fn exp_arg_max() -> int {
    2_000_000_000
}

/// The value of a number.
pub open spec fn num_real(a: Num) -> real {
    (num_coeff(a) as real) / (pow10(a.scale as nat) as real)
}

/// The integer part of `|a|`.
pub open spec fn abs_int(a: Num) -> int {
    mag_val(a.mag) / pow10(a.scale as nat)
}

/// The order of `j(n, x)`: n truncated toward zero to an integer.
pub open spec fn bessel_order_of(n: Num) -> int {
    spec_tdiv(num_coeff(n), pow10(n.scale as nat))
}

/// The little-endian decimal digits of `n`.
pub open spec fn nat_mag(n: nat) -> Seq<u8>
    decreases n,
{
    if n == 0 {
        seq![]
    } else {
        seq![(n % 10) as u8].add(nat_mag(n / 10))
    }
}

/// The number `c·10^−scale`.
pub open spec fn num_of(c: int, scale: u32) -> Num {
    mk_num(c < 0, nat_mag((if c < 0 { -c } else { c }) as nat), scale)
}

/// The exact value `v` truncated toward zero at `scale` digits.
pub open spec fn trunc_num(v: real, scale: u32) -> NumRes {
    NumRes::Ok(num_of(trunc_r(v * (pow10(scale as nat) as real)), scale))
}

/// `e(x)` returns 0 without computing when x <= −2.3026·(scale + 1) (then e^x < 10^−(scale+1)).
pub open spec fn exp_tiny(x: Num, scale: u32) -> bool {
    num_coeff(x) < 0 && (-num_coeff(x)) * 10000 >= 23026 * (scale + 1) * pow10(x.scale as nat)
}

/// `j(n, x)` returns 0 without computing when |n| >= 3·⌈|x|⌉ and |n| >= 4·(scale + 1).
pub open spec fn bessel_tiny(n: Num, x: Num, scale: u32) -> bool {
    let k = bessel_order_of(n);
    let na = if k < 0 { -k } else { k };
    let p = pow10(x.scale as nat);
    let x_ceil = (mag_val(x.mag) + p - 1) / p;
    na >= 3 * x_ceil && na >= 4 * (scale + 1)
}

/// An order that does not fit an `i64` (above `i64::MIN`).
pub open spec fn bessel_order_too_large(n: Num) -> bool {
    let k = bessel_order_of(n);
    k <= -0x8000_0000_0000_0000 || k > 0x7fff_ffff_ffff_ffff
}

/// The result of `-l`'s function `name` (one byte) at `a` (and `b` for `j`, whose order is `a`)
/// with `scale` digits: the exact value truncated toward zero, `l` of a non-positive argument
/// is 1 − 10^scale (as GNU's library), and `e` and `j` reject an argument whose integer part is
/// too large, after returning 0 for the results that are known to truncate to 0.
pub open spec fn math_call(name: Seq<u8>, a: Num, b: Num, scale: u32) -> NumRes {
    let x = num_real(a);
    if name == seq![115u8] {
        trunc_num(sin_r(x), scale)
    } else if name == seq![99u8] {
        trunc_num(cos_r(x), scale)
    } else if name == seq![97u8] {
        trunc_num(atan_r(x), scale)
    } else if name == seq![108u8] {
        if num_coeff(a) > 0 {
            trunc_num(ln_r(x), scale)
        } else {
            NumRes::Ok(num_of((1 - pow10(scale as nat)) * pow10(scale as nat), scale))
        }
    } else if name == seq![101u8] {
        if exp_tiny(a, scale) {
            NumRes::Ok(num_of(0, scale))
        } else if abs_int(a) > exp_arg_max() {
            NumRes::Err(NumErr::MathArgumentTooLarge)
        } else {
            trunc_num(exp_r(x), scale)
        }
    } else {
        if bessel_tiny(a, b, scale) {
            NumRes::Ok(num_of(0, scale))
        } else if bessel_order_too_large(a) {
            NumRes::Err(NumErr::MathArgumentTooLarge)
        } else if num_coeff(b) != 0 && abs_int(b) > exp_arg_max() {
            NumRes::Err(NumErr::MathArgumentTooLarge)
        } else {
            trunc_num(bessel_int_r(bessel_order_of(a), num_real(b)), scale)
        }
    }
}

pub proof fn lemma_nat_mag(n: nat)
    ensures
        wf_mag(nat_mag(n)),
        mag_val(nat_mag(n)) == n,
    decreases n,
{
    if n > 0 {
        lemma_nat_mag(n / 10);
        let s = nat_mag(n);
        assert(s.drop_first() =~= nat_mag(n / 10));
        assert(s[0] == (n % 10) as u8);
        assert(wf_mag(s)) by {
            assert forall|i: int| 0 <= i < s.len() implies s[i] <= 9 by {
                if i > 0 { assert(s[i] == nat_mag(n / 10)[i - 1]); }
            }
        }
    }
}

/// `num_of(c, scale)` is a well-formed number with coefficient `c`.
pub proof fn lemma_num_of(c: int, scale: u32)
    ensures
        wf_num(num_of(c, scale)),
        num_coeff(num_of(c, scale)) == c,
        num_of(c, scale).scale == scale,
{
    let m: nat = (if c < 0 { -c } else { c }) as nat;
    lemma_nat_mag(m);
    lemma_is_zero_mag(nat_mag(m));
}

/// The magnitude of a well-formed number is the absolute value of its coefficient.
pub proof fn lemma_abs_coeff(a: Num)
    requires
        wf_num(a),
    ensures
        mag_val(a.mag) >= 0,
        mag_val(a.mag) == (if num_coeff(a) < 0 { -num_coeff(a) } else { num_coeff(a) }),
{
    lemma_mag_bounds(a.mag);
}

} // verus!
