//! Allocation-free Structured Fields and HTTP Message Signature bases.
#![no_std]
// Charon can duplicate continuations after short-circuit boolean operations.
#![allow(clippy::needless_bitwise_bool)]
// Testing nested enum patterns with matches! can fail Aeneas context joins.
#![allow(clippy::equatable_if_let)]
// Aeneas leaves checked integer conversions opaque. The codec checks widths and signs before casts.
#![allow(
    clippy::cast_possible_truncation,
    clippy::cast_possible_wrap,
    clippy::cast_sign_loss
)]

pub mod sf;
pub mod signature;
