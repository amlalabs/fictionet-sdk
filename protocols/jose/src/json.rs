use fictionet_proto_json::Order;

use crate::{Error, JsonLimits};

/// A value in a parsed document. The handle is valid until the document is
/// reparsed, and its source bytes must remain unchanged.
pub type Value = usize;

/// The JSON kinds that JOSE distinguishes.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub enum Kind {
    /// A JSON string, with escapes interpreted as Unicode scalar values.
    String,
    /// A JSON number, retaining the original decimal spelling.
    Number,
    /// A JSON array.
    Array,
    /// An object, boolean or null.
    Other,
}

/// The JSON operations required by the JOSE profile.
///
/// An implementation validates a complete UTF-8 JSON object and rejects
/// duplicate member names after string unescaping, including extension
/// members. Member and string comparisons name ASCII fields in this profile.
pub trait JsonObject {
    /// Finds a top-level member by its unescaped name.
    fn member(&self, source: &[u8], name: &[u8]) -> Option<Value>;

    /// Classifies a valid handle.
    fn kind(&self, value: Value) -> Kind;

    /// Returns the byte range of a valid handle within the source.
    fn span(&self, value: Value) -> Span;

    /// Checks whether every child of the array is a JSON string.
    fn strings(&self, value: Value) -> bool;

    /// Compares a JSON string's unescaped bytes to the given ASCII bytes.
    fn string_eq(&self, source: &[u8], value: Value, expected: &[u8]) -> bool;

    /// Copies an unescaped ASCII JSON string and returns the number of bytes.
    ///
    /// # Errors
    ///
    /// Returns an error for a value of another kind or insufficient space.
    fn copy_string(&self, source: &[u8], value: Value, output: &mut [u8]) -> Result<usize, Error>;

    /// Checks whether some child of the array is a JSON string whose
    /// unescaped bytes equal the given ASCII bytes.
    fn has_string(&self, source: &[u8], value: Value, expected: &[u8]) -> bool;

    /// Copies the UTF-8 octets of a JSON string after escape processing and
    /// returns their number.
    ///
    /// # Errors
    ///
    /// Returns an error for a value of another kind or insufficient space.
    fn copy_text(&self, source: &[u8], value: Value, output: &mut [u8]) -> Result<usize, Error>;

    /// The handle of the array element at `index`, if the array has one.
    fn element(&self, value: Value, index: usize) -> Option<Value>;

    /// Orders a JSON number against a nonnegative integer, exactly.
    ///
    /// # Errors
    ///
    /// Returns an error for a value of another kind.
    fn number_order(&self, source: &[u8], value: Value, integer: u64) -> Result<Order, Error>;
}

/// A JSON parser that returns JOSE's view of one complete object.
pub trait ParseObject {
    /// The parsed object.
    type Object: JsonObject;

    /// Parses a complete UTF-8 JSON object within the limits.
    ///
    /// # Errors
    ///
    /// Returns an error for invalid JSON, a value other than an object, or
    /// input beyond the limits.
    fn object(input: &[u8], limits: JsonLimits) -> Result<Self::Object, Error>;
}

/// Half-open byte range in a decoded JSON source.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub struct Span {
    /// Offset of the first octet.
    pub start: usize,
    /// Offset immediately past the last octet.
    pub end: usize,
}

pub fn member_eq<J: JsonObject>(doc: &J, source: &[u8], key: &[u8], expected: &[u8]) -> bool {
    let Some(value) = doc.member(source, key) else {
        return false;
    };
    doc.string_eq(source, value, expected)
}
