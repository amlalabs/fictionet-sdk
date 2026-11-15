//! Parsers and encoders as plain state machines.
//!
//! Every codec has one of two shapes, and there is no other codec
//! interface:
//!
//! - A [`Parse`] is fed the bytes there are. It says how many it used,
//!   what it found, and whether that completes a value. The input may be
//!   cut at any byte. Its error is an enum of its own.
//! - An [`Emit`] holds what is left to write and fills the room it is
//!   given. The room may be of any size.
//!
//! A machine is a struct. It allocates nothing, panics on no input, and
//! keeps any scratch in a field whose size is fixed when it is made.
//!
//! [`parse`] and [`emit`] hold the small machines that codecs are built
//! from: a number, fixed bytes, a payload, a line, one part after another,
//! one of two, and a list. [`held`] holds the scratch a parser keeps cut
//! bytes in and the handle its outputs point at them with. [`layout!`]
//! declares a fixed layout as a struct and writes its parser and its
//! emitter. A text protocol, or one whose shape depends on what it
//! has read, is a machine written by hand from the same parts.
//!
//! [`checksum`], [`base64`], [`ber`], [`leb128`] and [`ascii`] hold what
//! many protocols share.
//!
//! [`view`] shows what a codec read or wrote as a tree of named fields
//! over the bytes, for a packet view. Every parser here can feed one, and
//! every layout shows its values.

#![no_std]

pub mod ascii;
pub mod base64;
pub mod ber;
pub mod checksum;
pub mod emit;
pub mod error;
pub mod held;
pub mod layout;
pub mod leb128;
pub mod parse;
pub mod view;

pub use emit::Emit;
pub use error::{Cut, Flaw};
pub use held::{Scratch, Text};
pub use layout::Layout;
pub use parse::{Fed, Parse};
