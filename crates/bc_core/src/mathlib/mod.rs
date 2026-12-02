// SPDX-License-Identifier: MIT

//! The `-l` math library — `s`, `c`, `a`, `l`, `e`, `j` — with certified results.
//!
//! Every function returns the exact mathematical value truncated toward zero at the caller's
//! `scale` (`docs/COMPATIBILITY.md` §3.4). Values are computed as [`Ball`]s, a midpoint and a
//! radius that bound the true value, and a result is accepted only when every value in the ball
//! truncates to the same number ([`certified_trunc`]). Otherwise the computation is repeated
//! with twice as many guard digits (Ziv's strategy, [`certify`]).
//!
//! Exact results (`s(0)`, `c(0)`, `a(0)`, `e(0)`, `l(1)`, `j(n,0)`) are returned directly. For
//! every other argument (a rational number) the result is transcendental (Lindemann–Weierstrass;
//! Siegel for the Bessel functions), so it is never exactly a truncation boundary and the loop
//! ends. `docs/MATH_ERROR_BOUNDS.md` derives every radius used here.

#[cfg(verus_keep_ghost)]
use crate::bigint::big_view;
use crate::bigint::{
    big_abs, big_add, big_add_i64, big_bits, big_clone, big_cmp, big_decimal_digits,
    big_div_mod_floor, big_from_i64, big_from_u64, big_from_usize, big_is_negative, big_is_zero,
    big_isqrt, big_mul, big_neg, big_shl, big_shr, big_signum, big_sub, big_tdiv, big_tdiv_u64,
    big_to_i64,
};
use crate::error::RuntimeError;
use crate::math::{BCNum, pow10_within};
#[cfg(verus_keep_ghost)]
use crate::real_arith::*;
#[cfg(verus_keep_ghost)]
use crate::spec_num;
#[cfg(verus_keep_ghost)]
use crate::spec_num::{lemma_pow10_add, lemma_pow10_pos, spec_pow_int, spec_tdiv, trunc_div};
#[cfg(verus_keep_ghost)]
use crate::trusted_math::*;
use crate::verified_kernels::{
    MAX_VERIFIED_SCALE, verified_bessel_negative_order_parity, verified_decimal_scale_shift,
    verified_transcendental_guard_prec,
};
#[cfg(verus_keep_ghost)]
use bc_spec::power::lemma_pow_positive;
use core::cmp::Ordering;
use num_bigint::BigInt;
use verus_builtin::{Ghost, real};
#[cfg(not(verus_keep_ghost))]
use verus_builtin_macros::verus;
#[cfg(verus_keep_ghost)]
use vstd::arithmetic::div_mod::lemma_div_denominator;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

mod atan;
mod ball;
mod bessel;
mod constants;
mod exp;
mod ln;
mod series;
mod sincos;
#[cfg(test)]
mod tests;

pub use atan::bc_atan;
pub use bessel::bc_bessel;
pub use exp::{EXP_ARG_MAX, bc_exp};
pub use ln::bc_ln;
pub use sincos::{bc_cos, bc_sin};
#[cfg(verus_keep_ghost)]
pub use {ball::bcnum_real, bessel::bessel_order};

// The submodules share their items through `use super::*`. Outside Verus some of these globs
// bring in nothing that is not also `pub use`d above.
#[allow(
    unused_imports,
    reason = "used by the proofs, which normal builds erase"
)]
use {atan::*, ball::*, bessel::*, constants::*, exp::*, ln::*, series::*, sincos::*};

verus! {

/// The exact result `value` at `scale` digits.
pub(crate) fn exact_result(value: i64, scale: usize) -> (r: BCNum)
    requires
        scale <= u32::MAX,
    ensures
        r.scale == scale,
        big_view(&r.coeff) == value * spec_num::pow10(scale as nat),
{
    BCNum::new(big_mul(&big_from_i64(value), &pow10_within(scale)), scale)
}

/// The integer part of |x|.
pub(crate) fn abs_int_part(x: &BCNum) -> (r: BigInt)
    requires
        x.scale <= u32::MAX,
    ensures
        big_view(&r) == abs_i(big_view(&x.coeff)) / spec_num::pow10(x.scale as nat),
        big_view(&r) >= 0,
{
    proof {
        lemma_pow10_pos(x.scale as nat);
    }
    big_tdiv(&big_abs(&x.coeff), &pow10_within(x.scale))
}

/// The number of decimal digits of the integer part of |x| (0 when |x| < 1).
pub(crate) fn int_digits(x: &BCNum) -> u64
    requires
        x.scale <= u32::MAX,
{
    let int_part = abs_int_part(x);
    if big_is_zero(&int_part) {
        0
    } else {
        big_decimal_digits(&int_part)
    }
}

} // verus!

verus! {

/// The integer part of |x|.
pub open spec fn abs_int(x: &BCNum) -> int {
    abs_i(big_view(&x.coeff)) / spec_num::pow10(x.scale as nat)
}

/// `e(x)` returns 0 without computing: x <= −2.3026·(scale + 1).
pub open spec fn exp_tiny(x: &BCNum, scale: nat) -> bool {
    big_view(&x.coeff) < 0 && (-big_view(&x.coeff)) * 10000 >= 23026 * (scale + 1) * spec_num::pow10(x.scale as nat)
}

/// `e(x)` rejects its argument (`MathArgumentTooLarge`).
pub open spec fn exp_rejects(x: &BCNum, scale: nat) -> bool {
    !exp_tiny(x, scale) && abs_int(x) > EXP_ARG_MAX
}

/// `j(n, x)` returns 0 without computing: |n| >= 3·⌈|x|⌉ and |n| >= 4·(scale + 1).
pub open spec fn bessel_tiny(n: &BCNum, x: &BCNum, scale: nat) -> bool {
    let na = abs_i(bessel::bessel_order(n));
    let p = spec_num::pow10(x.scale as nat);
    na >= 3 * ((abs_i(big_view(&x.coeff)) + p - 1) / p) && na >= 4 * (scale + 1)
}

/// `j(n, x)` rejects its arguments (`MathArgumentTooLarge`): an order outside `i64` (above
/// `i64::MIN`), or a non-zero `x` whose integer part exceeds `EXP_ARG_MAX`.
pub open spec fn bessel_rejects(n: &BCNum, x: &BCNum, scale: nat) -> bool {
    !bessel_tiny(n, x, scale) && (bessel::bessel_order(n) <= i64::MIN || bessel::bessel_order(n) > i64::MAX
        || (big_view(&x.coeff) != 0 && abs_int(x) > EXP_ARG_MAX))
}

/// The result `res` of `-l`'s function `name` at `a` (and `b`) is the specification's
/// `math_call` with `s` digits: the same value, the same rejection of the arguments, or the
/// error with which the function gave up at its largest working precision.
pub open spec fn math_matches(res: Result<BCNum, RuntimeError>, name: Seq<u8>, a: bc_spec::num::Num, b: bc_spec::num::Num, s: u32) -> bool {
    match res {
        Ok(v) => match bc_spec::reals::math_call(name, a, b, s) {
            bc_spec::power::NumRes::Ok(w) => v.scale == s && big_view(&v.coeff) == bc_spec::num::num_coeff(w)
                && bc_spec::num::wf_num(w) && w.scale == s,
            _ => false,
        },
        Err(RuntimeError::MathPrecisionExhausted) => true,
        Err(RuntimeError::MathArgumentTooLarge) => bc_spec::reals::math_call(name, a, b, s)
            == bc_spec::power::NumRes::Err(bc_spec::power::NumErr::MathArgumentTooLarge),
        Err(_) => false,
    }
}

/// The real value, the integer part and the shortcut of `e` of a production number are those of
/// the specification's number it corresponds to.
pub proof fn lemma_r_num_math(x: &BCNum, a: bc_spec::num::Num, scale: u32)
    requires
        crate::refine::r_num(*x, a),
    ensures
        bcnum_real(x) == bc_spec::reals::num_real(a),
        abs_int(x) == bc_spec::reals::abs_int(a),
        exp_tiny(x, scale as nat) == bc_spec::reals::exp_tiny(a, scale),
        exp_rejects(x, scale as nat) == (!bc_spec::reals::exp_tiny(a, scale) && bc_spec::reals::abs_int(a) > bc_spec::reals::exp_arg_max()),
        big_view(&x.coeff) == bc_spec::num::num_coeff(a),
{
    bc_spec::reals::lemma_abs_coeff(a);
}

/// The order, the shortcut and the rejection of `j` of production numbers are those of the
/// specification's numbers they correspond to.
pub proof fn lemma_r_num_bessel(n: &BCNum, x: &BCNum, a: bc_spec::num::Num, b: bc_spec::num::Num, scale: u32)
    requires
        crate::refine::r_num(*n, a),
        crate::refine::r_num(*x, b),
    ensures
        bessel::bessel_order(n) == bc_spec::reals::bessel_order_of(a),
        bcnum_real(x) == bc_spec::reals::num_real(b),
        bessel_tiny(n, x, scale as nat) == bc_spec::reals::bessel_tiny(a, b, scale),
        bessel_rejects(n, x, scale as nat) == (!bc_spec::reals::bessel_tiny(a, b, scale) && (bc_spec::reals::bessel_order_too_large(a)
            || (bc_spec::num::num_coeff(b) != 0 && bc_spec::reals::abs_int(b) > bc_spec::reals::exp_arg_max()))),
{
    bc_spec::reals::lemma_abs_coeff(a);
    bc_spec::reals::lemma_abs_coeff(b);
}

} // verus!
