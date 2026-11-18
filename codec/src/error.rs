//! The errors the building blocks give.
//!
//! Every parser has an error type of its own, an enum that names each way
//! its input can be wrong. Whoever feeds a parser matches on the error to
//! decide what to answer. No error here is a string.

use core::fmt;

/// The input ended inside a value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Cut;

impl fmt::Display for Cut {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("the input ended inside a value")
    }
}

impl core::error::Error for Cut {}

/// Why bytes do not have the shape a [`layout!`](crate::layout!) declares,
/// or why a value cannot be written in that shape. The rules a layout
/// declares on its values have errors of their own, which the layout
/// names.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Flaw {
    /// The input, or the length that covers a value, ended inside the
    /// value.
    Cut,
    /// A message is too long for its positions to be counted.
    Long,
    /// A length ended before a field it covers began.
    Short,
    /// A length covers more bytes than its fields take.
    Spare,
    /// A tag names no choice.
    Tag,
    /// A list item takes no bytes, so the list would never end.
    Empty,
    /// A span is outside the bytes it is counted in.
    Span,
    /// A value does not fit its field: bytes too long for their length, a
    /// number too wide for its bits, or a list that does not hold the count
    /// of items it says.
    Size,
}

impl fmt::Display for Flaw {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Cut => "the input ended inside a value",
            Self::Long => "a message is too long to count",
            Self::Short => "a length ended before a field it covers",
            Self::Spare => "a length covers more bytes than its fields take",
            Self::Tag => "a tag names no choice",
            Self::Empty => "a list item takes no bytes",
            Self::Span => "a span is outside its bytes",
            Self::Size => "a value does not fit its field",
        })
    }
}

impl core::error::Error for Flaw {}

impl From<Cut> for Flaw {
    fn from(_: Cut) -> Self {
        Self::Cut
    }
}
