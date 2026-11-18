#![no_std]
// The decoder is translated to Lean with Aeneas, which copies the rest of a
// function once per operand of `&&` before an early return, so its tests
// stay nested `if`s (CONTRIBUTING.md).
#![allow(clippy::collapsible_if)]
// `?` becomes a `Try::branch` step in the translation, which every proof
// about a caller then has to unfold; the decoder keeps explicit matches.
#![allow(clippy::question_mark)]

//! QPACK on the wire: the messages, with their parsers and
//! encoders, and no I/O; and the decoder of one connection.

extern crate alloc;

#[cfg(test)]
#[macro_use]
extern crate std;

/// The driver the tests of every protocol share: it feeds a parser its input
/// whole and cut at every position, and writes an emitter into rooms of
/// several sizes.
#[cfg(test)]
#[path = "../../../codec/tests/drive/mod.rs"]
mod drive;

pub mod decoder;
pub mod qpack;
