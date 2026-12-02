// SPDX-License-Identifier: MIT

//! The real functions of the math library (`-l`), declared without a definition.
//!
//! Verus has no theory of limits or series, so these are uninterpreted: the specification
//! (`reals::math_call`) names the exact values through them, and `bc_core` states the facts of
//! real analysis its proofs need about them as axioms (`bc_core/src/trusted_math.rs`). A
//! declaration states nothing about its function; it is in a `trusted` file because what it
//! means (sine, cosine, …) is given only by its name and documentation, and by those axioms.

use vstd::prelude::*;

verus! {

/// sin x.
pub uninterp spec fn sin_r(x: real) -> real;

/// cos x.
pub uninterp spec fn cos_r(x: real) -> real;

/// atan x, the principal value in (−π/2, π/2).
pub uninterp spec fn atan_r(x: real) -> real;

/// e^x.
pub uninterp spec fn exp_r(x: real) -> real;

/// ln x (of a positive argument).
pub uninterp spec fn ln_r(x: real) -> real;

/// The Bessel function of the first kind J_n(x), for an order n >= 0.
pub uninterp spec fn bessel_r(n: nat, x: real) -> real;

} // verus!
