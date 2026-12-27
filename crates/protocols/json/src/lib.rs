//! Bounded I-JSON and JWS unpadded base64url codecs.
#![no_std]
// Aeneas has no definitions for TryFrom integer conversions or RangeInclusive::contains.
#![allow(
    clippy::cast_possible_truncation,
    clippy::cast_sign_loss,
    clippy::cast_possible_wrap
)]
#![allow(clippy::manual_range_contains)]
// Replacing explicit Option failure with ? introduces Try axioms.
#![allow(clippy::question_mark)]
// Short-circuit joins can cause exponential duplication in Charon.
#![allow(clippy::needless_bitwise_bool)]

pub mod base64;
mod encode;
mod lex;
#[cfg(fictionet_model)]
pub use lex::scan_string_reference_body;
mod parse;

const NO_NODE: usize = usize::MAX;

/// Limits on an I-JSON document, inclusive.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Limits {
    /// Maximum size of the complete source or canonical output in bytes.
    pub input_bytes_max: usize,
    /// Maximum count of simultaneously open objects and arrays.
    pub depth_max: usize,
    /// Maximum number of members in each individual object.
    pub object_members_max: usize,
    /// Maximum decoded UTF-8 byte length of every string and object name.
    pub string_bytes_max: usize,
}

/// A reason a JSON operation was refused.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Error {
    /// The wire input is outside the JSON grammar.
    Syntax,
    /// A string contains disallowed Unicode or invalid encoding.
    InvalidUnicode,
    /// The numeric magnitude falls outside the configured protocol profile.
    NumberRange,
    /// The input or canonical output exceeds the configured input size.
    InputLimit,
    /// A string exceeds its configured decoded length limit.
    StringLimit,
    /// The nesting depth exceeds the configured limit.
    DepthLimit,
    /// A single object exceeds its member limit.
    MemberLimit,
    /// The fixed value capacity has been exhausted.
    ValueLimit,
    /// Two names in the same object decode to the same Unicode scalars.
    DuplicateName,
    /// A valid token prefix uses spelling or ordering outside the canonical form.
    NonCanonical,
    /// The output buffer is too short.
    OutputTooSmall,
}

#[derive(Clone, Copy)]
pub(crate) enum Spelling {
    Canonical,
    Alternate,
}

/// How a JSON number compares with an integer.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Order {
    /// The number is smaller than the integer.
    Less,
    /// The number equals the integer.
    Equal,
    /// The number is larger than the integer.
    Greater,
}

/// An owned half-open byte range into a document's source.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Span {
    /// Inclusive starting byte offset.
    pub start: usize,
    /// Exclusive ending byte offset.
    pub end: usize,
}

/// The syntactic kind of a JSON value.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Kind {
    /// A JSON object.
    Object,
    /// A JSON array.
    Array,
    /// A string including its source quotation marks.
    String,
    /// A JSON number with its original spelling.
    Number,
    /// The literal `null`.
    Null,
    /// The literal `false`.
    False,
    /// The literal `true`.
    True,
}

/// One indexed value. Object children are ordered by their decoded names.
#[derive(Clone, Copy, Debug)]
pub struct Node {
    kind: Kind,
    span: Span,
    name: Span,
    parent: usize,
    first: usize,
    last: usize,
    next: usize,
    members: usize,
}

impl Node {
    const EMPTY: Self = Self {
        kind: Kind::Null,
        span: Span { start: 0, end: 0 },
        name: Span { start: 0, end: 0 },
        parent: NO_NODE,
        first: NO_NODE,
        last: NO_NODE,
        next: NO_NODE,
        members: 0,
    };

    /// Returns the value kind.
    #[must_use]
    pub const fn kind(&self) -> Kind {
        self.kind
    }

    /// Returns the source span of the value.
    #[must_use]
    pub const fn span(&self) -> Span {
        self.span
    }

    /// Returns the source span of the quoted member name, if this is an object value.
    #[must_use]
    pub const fn name(&self) -> Option<Span> {
        if self.name.start == self.name.end {
            None
        } else {
            Some(self.name)
        }
    }

    /// Returns the first direct child index for a nonempty array or object.
    #[must_use]
    pub const fn first_child(&self) -> Option<usize> {
        if self.first == NO_NODE {
            None
        } else {
            Some(self.first)
        }
    }

    /// Returns the next direct child of this value's parent, if present.
    #[must_use]
    pub const fn next_sibling(&self) -> Option<usize> {
        if self.next == NO_NODE {
            None
        } else {
            Some(self.next)
        }
    }
}

/// A JSON value backed by the original input and at most `VALUES` owned nodes.
///
/// Node zero is the root. Every array element and object member value occupies
/// one node. Names are ranges stored in the associated value node.
pub struct Document<'input, const VALUES: usize> {
    input: &'input [u8],
    index: parse::Index<VALUES>,
    limits: Limits,
}

impl<'input, const VALUES: usize> Document<'input, VALUES> {
    /// Returns the original input, including any insignificant whitespace.
    #[must_use]
    pub const fn source(&self) -> &'input [u8] {
        self.input
    }

    /// Returns the count of populated nodes.
    #[must_use]
    pub const fn value_count(&self) -> usize {
        self.index.len
    }

    /// Returns the value at an occupied index.
    #[must_use]
    pub const fn node(&self, index: usize) -> Option<Node> {
        if index >= self.index.len {
            None
        } else {
            Some(self.index.nodes[index])
        }
    }

    /// Re-encodes this document in canonical form into a caller-owned buffer.
    ///
    /// # Errors
    ///
    /// Returns an error if the result exceeds the configured size or the available
    /// output buffer. The output may contain a partial result on error.
    pub fn encode(&self, output: &mut [u8]) -> Result<usize, Error> {
        encode::document(self.input, &self.index, self.limits.input_bytes_max, output)
    }
}

/// Parses a complete bounded I-JSON value.
///
/// # Errors
///
/// Returns an error for invalid syntax, out-of-profile strings or numbers,
/// duplicate names, or exhausted capacity.
pub fn decode<const VALUES: usize>(
    input: &[u8],
    limits: Limits,
) -> Result<Document<'_, VALUES>, Error> {
    decode_with(input, limits, Spelling::Alternate)
}

/// Parses a complete value and checks that its wire spelling is canonical.
///
/// # Errors
///
/// Returns an error for the same conditions as [`decode`], or for noncanonical
/// whitespace, number and string spelling, or object name order.
pub fn decode_canonical<const VALUES: usize>(
    input: &[u8],
    limits: Limits,
) -> Result<Document<'_, VALUES>, Error> {
    decode_with(input, limits, Spelling::Canonical)
}

/// Orders the JSON number that starts at `start` against a nonnegative
/// integer. The comparison is exact for every fraction and exponent.
///
/// # Errors
///
/// Returns an error when no number in the profile starts at `start`.
pub fn compare_number(source: &[u8], start: usize, integer: u64) -> Result<Order, Error> {
    let number = lex::scan_number(source, start)?;
    Ok(lex::compare_integer(&number, source, integer))
}

/// Decodes the string character that starts at `at` in a string's interior.
///
/// A character is one UTF-8 sequence or one escape, a surrogate pair
/// counting as one. Returns the position after it and its Unicode scalar
/// value.
///
/// # Errors
///
/// Returns an error when no string character in the profile starts at `at`.
pub fn string_scalar(source: &[u8], at: usize) -> Result<(usize, u32), Error> {
    lex::decode_scalar(source, at)
}

fn decode_with<const VALUES: usize>(
    input: &[u8],
    limits: Limits,
    spelling: Spelling,
) -> Result<Document<'_, VALUES>, Error> {
    let index = parse::decode(input, limits, spelling)?;
    Ok(Document {
        input,
        index,
        limits,
    })
}
