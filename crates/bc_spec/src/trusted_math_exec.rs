// SPDX-License-Identifier: MIT

//! The compiled form of `reals::math_call`, which the oracle cannot compute.
//!
//! `exec_spec_verified!` compiles a call of `math_call` into a call of `exec_math_call`, which
//! must return the specification's value. This function never returns: it ends the oracle with
//! `NOT_MODELED`, as the oracle did for every `-l` run before the specification modeled the
//! library. A function that never returns meets any postcondition, so the assumption is only
//! that `std::process::exit` does not return.

use crate::num::*;
use crate::power::*;
use crate::reals::*;
use crate::top::NOT_MODELED;
use vstd::contrib::exec_spec::*;
use vstd::prelude::*;

verus! {

/// Ends the oracle: the value of a math-library function is not computable here.
#[verifier::external_body]
pub fn exec_math_call(name: &[u8], a: &ExecNum, b: &ExecNum, scale: u32) -> (res: ExecNumRes)
    ensures
        res.deep_view() == math_call(name.deep_view(), a.deep_view(), b.deep_view(), scale),
{
    let _ = (name, a, b, scale);
    eprintln!("bc_spec_oracle: not modeled: a function of the math library");
    std::process::exit(i32::from(NOT_MODELED))
}

} // verus!
