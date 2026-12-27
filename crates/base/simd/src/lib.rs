//! Fixed byte-lane operations with plain Rust definitions.
//!
//! The build's target features select the sixteen-lane instruction bodies.
//! The definitions for any width are in [`plain`].
#![no_std]
// Aeneas models leading_zeros and wrapping_neg, but not ilog2 or isolate_lowest_one.
#![allow(clippy::manual_ilog2, clippy::manual_isolate_lowest_one)]

mod dispatch;
pub mod plain;

pub use dispatch::{
    FAST, add_16, and_16, eq_16, lt_16, mask, or_16, shl32_16, shr32_16, shuffle, sub_16, subs_16,
};
