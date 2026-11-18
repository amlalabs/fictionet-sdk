//! Fixed byte-lane operations with plain Rust definitions.
#![no_std]
// Aeneas models leading_zeros and wrapping_neg, but not ilog2 or isolate_lowest_one.
#![allow(clippy::manual_ilog2, clippy::manual_isolate_lowest_one)]

pub mod plain;

pub use plain::{
    Bytes, add, and, eq, load, lowest, lt, mask, or, shl32, shr32, shuffle, splat, store, sub, subs,
};
