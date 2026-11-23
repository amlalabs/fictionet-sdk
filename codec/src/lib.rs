//! Byte state machines, fixed layouts, emitters and packet views.
#![no_std]
// The lints whose fix Aeneas cannot translate (CONTRIBUTING.md, "Lints").
#![allow(
    clippy::question_mark,
    reason = "`?` on an Option translates to the Try axioms of Aeneas's library"
)]
#![allow(
    clippy::option_if_let_else,
    reason = "Option::map_or and map_or_else are axioms in Aeneas's library"
)]
#![allow(
    clippy::manual_unwrap_or_default,
    reason = "Option::unwrap_or_default is an axiom in Aeneas's library"
)]
#![allow(
    clippy::manual_map,
    reason = "a map over a borrowed item ends in Option::copied or Option::clone, axioms in \
              Aeneas's library"
)]
#![allow(
    clippy::checked_conversions,
    clippy::cast_possible_truncation,
    clippy::cast_possible_wrap,
    clippy::cast_sign_loss,
    reason = "the checked conversion, TryFrom between integers, is an axiom in Aeneas's library"
)]
#![allow(
    clippy::redundant_closure,
    clippy::redundant_closure_for_method_calls,
    reason = "Aeneas cannot translate a function item passed where a closure goes"
)]
#![allow(
    clippy::needless_bitwise_bool,
    reason = "with `&&` or `||` before an early return, Aeneas copies the rest of the \
              function once per operand; `&` and `|` keep one copy"
)]

pub mod ascii;
pub mod base64;
pub mod ber;
pub mod checksum;
pub mod emit;
pub mod error;
pub mod leb128;
pub mod machine;
pub mod parse;
pub mod utf8;
pub mod view;

pub use emit::Emit;
pub use error::{Cut, Flaw};
pub use machine::{Down, FromIter, Holds, One, Room, SM, Source, Up, Wake};
pub use parse::{Fed, Parse};
