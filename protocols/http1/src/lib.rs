#![no_std]

//! HTTP/1.1 on the wire: the messages, with their parsers and
//! encoders, and no I/O.

// The translator to Lean (Aeneas) copies the rest of a function after every
// short-circuit join, and turns `?` and the `Option` helpers into axioms
// (crm/ideas/aeneas-rust-guide.md). The code here spells those out, and
// these lints would undo it.
#![allow(
    clippy::collapsible_if,
    clippy::manual_map,
    clippy::question_mark,
    clippy::manual_unwrap_or_default,
    clippy::manual_unwrap_or,
    clippy::manual_range_contains
)]

extern crate alloc;

#[cfg(test)]
#[macro_use]
extern crate std;

pub mod http1;
