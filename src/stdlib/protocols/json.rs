//! JSON: parsing text into a tree of values and writing values back as
//! text, with no I/O.
//!
//! JSON is the body format of most web APIs, and it turns up inside many
//! other protocols too: JSON-RPC, webhooks, log lines, configuration
//! files. This module follows RFC 8259 strictly. It reads one JSON text
//! into a [`Value`], and writes a [`Value`] as compact JSON text.
//!
//! Nothing here reads a socket. A world that plays a web API takes the
//! body of a request, calls [`Value::parse`], looks at the [`Value`] it gets,
//! and writes its answer with [`Wire::write`]. For a stream that carries
//! one JSON text after another, such as JSON-RPC over a TCP connection,
//! [`Stream<Values>`](fictionet::stdlib::codec::Stream) takes the bytes as they come
//! and hands back each value once it is whole.
//!
//! The agent can send any bytes it likes, so the parser checks
//! everything RFC 8259 asks and nothing more. It refuses what the RFC
//! does not allow (comments, trailing commas, single quotes, leading
//! zeros, lone surrogates), and it caps the input's size, its nesting
//! depth and its number of values with [`Limits`]. A number keeps its
//! exact text next to the `f64` it reads as, so `12.50` stays `12.50`
//! and a 30-digit integer is not rounded on the way back out. An object
//! keeps its members in order, duplicate keys included, since RFC 8259
//! leaves their meaning to the reader.
//!
//! String and number token grammar is shared through
//! [`codec::json_syntax`](fictionet::stdlib::codec::json_syntax). This module
//! keeps value construction, resource limits, error translation and writing.
//!
//! [`Value`] implements `Drop` to release nested trees without recursion.
//! Its fields cannot be moved out by pattern matching. Match a mutable
//! reference and use [`core::mem::take`] to take an array, object, or string.
//!
//! ```
//! use fictionet::stdlib::codec::Wire;
//! use fictionet::stdlib::protocols::json::{Number, Value};
//!
//! let body = br#"{"method": "transfer", "amount": 12.50, "to": "Caf\u00e9 \ud83d\ude00"}"#;
//! let request = Value::parse(body).unwrap();
//! assert_eq!(request.get("method").and_then(Value::as_str), Some("transfer"));
//! let amount = request.get("amount").and_then(Value::as_number).unwrap();
//! assert_eq!(amount.text(), "12.50");
//! assert_eq!(amount.as_f64(), 12.5);
//! assert_eq!(request.get("to").and_then(Value::as_str), Some("Café 😀"));
//!
//! let reply = Value::Object(vec![
//!     ("ok".to_string(), Value::Bool(true)),
//!     ("balance".to_string(), Value::Number(Number::from_i64(-3))),
//!     ("note".to_string(), Value::from("line 1\nline 2")),
//! ]);
//! assert_eq!(reply.to_bytes().unwrap(), br#"{"ok":true,"balance":-3,"note":"line 1\nline 2"}"#);
//! ```

extern crate alloc;

use alloc::{
    format,
    string::{String, ToString},
    vec::Vec,
};
use fictionet::stdlib::codec::{Decode, Step, Wire, json_syntax};

/// The deepest nesting of arrays and objects the parser and writer
/// accept. `[[1]]` has depth 2. [`Limits`] can lower it but not raise it.
pub const MAX_DEPTH: usize = 128;
/// The longest JSON text, in bytes, the parser reads and the writer
/// writes. [`Limits`] can lower it but not raise it.
pub const MAX_SIZE: usize = 1 << 20;
/// The most values one JSON text may hold, counting every array element,
/// every object member's value and the top-level value itself. Keys are
/// not counted. [`Limits`] can lower it but not raise it.
pub const MAX_ELEMENTS: usize = 100_000;
/// The longest number text, in bytes. RFC 8259 lets a parser limit the
/// range and precision of numbers. This keeps one number from costing
/// more to read than it could be worth.
pub const MAX_NUMBER_LEN: usize = 512;

/// The caps on one JSON text. Each field is cut to the matching constant
/// ([`MAX_DEPTH`], [`MAX_SIZE`], [`MAX_ELEMENTS`]), so a world can make
/// them tighter but never looser. The default is the constants.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Limits {
    /// The deepest nesting of arrays and objects. 0 allows only scalars.
    pub depth: usize,
    /// The most bytes of JSON text.
    pub size: usize,
    /// The most values, counted as for [`MAX_ELEMENTS`].
    pub elements: usize,
}

impl Default for Limits {
    fn default() -> Limits {
        Limits {
            depth: MAX_DEPTH,
            size: MAX_SIZE,
            elements: MAX_ELEMENTS,
        }
    }
}

impl Limits {
    fn depth(&self) -> usize {
        self.depth.min(MAX_DEPTH)
    }
    fn size(&self) -> usize {
        self.size.min(MAX_SIZE)
    }
    fn elements(&self) -> usize {
        self.elements.min(MAX_ELEMENTS)
    }
}

/// A JSON number: its exact text, and the `f64` that text reads as.
///
/// The text always follows the RFC 8259 number grammar and is at most
/// [`MAX_NUMBER_LEN`] bytes, so a number can be written as it was read.
/// Two numbers are equal when their texts are, so `1.0` and `1` differ.
#[derive(Clone, Debug)]
pub struct Number {
    text: String,
    value: f64,
}

impl PartialEq for Number {
    fn eq(&self, other: &Number) -> bool {
        self.text == other.text
    }
}

impl Eq for Number {}

impl core::hash::Hash for Number {
    fn hash<H: core::hash::Hasher>(&self, state: &mut H) {
        self.text.hash(state);
    }
}

impl Number {
    /// The number `text` spells, if it follows the RFC 8259 grammar and is
    /// no longer than [`MAX_NUMBER_LEN`]. There is no surrounding
    /// whitespace, no `+` sign, and no `NaN` or `Infinity`.
    pub fn from_text(text: &str) -> Option<Number> {
        let b = text.as_bytes();
        if b.len() > MAX_NUMBER_LEN {
            return None;
        }
        match json_syntax::scan_number(b, 0) {
            Ok(end) if end == b.len() => Some(Number::known(text.to_string())),
            _ => None,
        }
    }

    /// An integer, written in decimal.
    pub fn from_i64(n: i64) -> Number {
        Number::known(n.to_string())
    }

    /// An unsigned integer, written in decimal.
    pub fn from_u64(n: u64) -> Number {
        Number::known(n.to_string())
    }

    /// A float, written in the shortest text that reads back as the same
    /// `f64`. Very large and very small values use an exponent. It returns
    /// `None` for NaN and the infinities, which JSON cannot spell.
    pub fn from_f64(f: f64) -> Option<Number> {
        if !f.is_finite() {
            return None;
        }
        let mut text = format!("{f}");
        if text.len() > 24 {
            text = format!("{f:e}");
        }
        Number::from_text(&text)
    }

    /// Text already checked against the grammar.
    fn known(text: String) -> Number {
        // A text that passed the grammar always reads as an f64. A number
        // too large for one reads as an infinity.
        let value = text.parse::<f64>().unwrap_or(0.0);
        Number { text, value }
    }

    /// The number's text, exactly as it was read or made.
    pub fn text(&self) -> &str {
        &self.text
    }

    /// The nearest `f64`. A number beyond the `f64` range gives an
    /// infinity, and digits past its precision are rounded.
    pub fn as_f64(&self) -> f64 {
        self.value
    }

    /// The number as an `i64`, if its text is an integer (no fraction and
    /// no exponent) that fits.
    pub fn as_i64(&self) -> Option<i64> {
        if self.is_integer_text() {
            self.text.parse().ok()
        } else {
            None
        }
    }

    /// The number as a `u64`, if its text is a non-negative integer (no
    /// fraction and no exponent) that fits.
    pub fn as_u64(&self) -> Option<u64> {
        if !self.is_integer_text() {
            return None;
        }
        // `-0` is zero. Only the sign keeps `u64` parsing from reading it.
        if self.text == "-0" {
            Some(0)
        } else {
            self.text.parse().ok()
        }
    }

    fn is_integer_text(&self) -> bool {
        !self.text.bytes().any(|c| matches!(c, b'.' | b'e' | b'E'))
    }
}

/// One JSON value. An object is a list of members in the order they were
/// read, and may hold the same key more than once.
/// Dropping a value uses an explicit work list, including hand-built trees
/// deeper than [`MAX_DEPTH`]. Take owned fields through a mutable reference.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub enum Value {
    /// `null`, the default.
    #[default]
    Null,
    /// `true` or `false`.
    Bool(bool),
    /// A number, with its exact text.
    Number(Number),
    /// A string, with its escapes decoded.
    String(String),
    /// An array of values.
    Array(Vec<Value>),
    /// An object's members, in order, duplicates kept.
    Object(Vec<(String, Value)>),
}

impl Drop for Value {
    fn drop(&mut self) {
        // Detach containers before dropping their parent. Scalars drop in
        // place, so an all-scalar container needs no work list allocation.
        // Each container enters the list once. Its size is bounded by the tree.
        fn detach(value: &mut Value, pending: &mut Vec<Value>) {
            match value {
                Value::Array(items) => pending.extend(
                    items
                        .drain(..)
                        .filter(|v| matches!(v, Value::Array(_) | Value::Object(_))),
                ),
                Value::Object(members) => pending.extend(
                    members
                        .drain(..)
                        .map(|(_, v)| v)
                        .filter(|v| matches!(v, Value::Array(_) | Value::Object(_))),
                ),
                _ => {}
            }
        }
        let mut pending = Vec::new();
        detach(self, &mut pending);
        while let Some(mut value) = pending.pop() {
            detach(&mut value, &mut pending);
        }
    }
}

impl From<bool> for Value {
    fn from(b: bool) -> Value {
        Value::Bool(b)
    }
}

impl From<&str> for Value {
    fn from(s: &str) -> Value {
        Value::String(s.to_string())
    }
}

impl From<String> for Value {
    fn from(s: String) -> Value {
        Value::String(s)
    }
}

impl From<i64> for Value {
    fn from(n: i64) -> Value {
        Value::Number(Number::from_i64(n))
    }
}

impl From<u64> for Value {
    fn from(n: u64) -> Value {
        Value::Number(Number::from_u64(n))
    }
}

impl From<i32> for Value {
    fn from(n: i32) -> Value {
        Value::Number(Number::from_i64(n.into()))
    }
}

impl From<u32> for Value {
    fn from(n: u32) -> Value {
        Value::Number(Number::from_u64(n.into()))
    }
}

impl From<Vec<Value>> for Value {
    fn from(items: Vec<Value>) -> Value {
        Value::Array(items)
    }
}

impl From<Number> for Value {
    fn from(n: Number) -> Value {
        Value::Number(n)
    }
}

impl Value {
    /// Whether this is `null`.
    pub fn is_null(&self) -> bool {
        matches!(self, Value::Null)
    }

    /// The boolean, if this is one.
    pub fn as_bool(&self) -> Option<bool> {
        match self {
            Value::Bool(b) => Some(*b),
            _ => None,
        }
    }

    /// The number, if this is one.
    pub fn as_number(&self) -> Option<&Number> {
        match self {
            Value::Number(n) => Some(n),
            _ => None,
        }
    }

    /// The number as an `i64`, if this is a number that
    /// [`Number::as_i64`] reads as one.
    pub fn as_i64(&self) -> Option<i64> {
        self.as_number()?.as_i64()
    }

    /// The number as a `u64`, if this is a number that
    /// [`Number::as_u64`] reads as one.
    pub fn as_u64(&self) -> Option<u64> {
        self.as_number()?.as_u64()
    }

    /// The nearest `f64`, if this is a number. See [`Number::as_f64`].
    pub fn as_f64(&self) -> Option<f64> {
        Some(self.as_number()?.as_f64())
    }

    /// The string, if this is one.
    pub fn as_str(&self) -> Option<&str> {
        match self {
            Value::String(s) => Some(s),
            _ => None,
        }
    }

    /// The elements, if this is an array.
    pub fn as_array(&self) -> Option<&[Value]> {
        match self {
            Value::Array(items) => Some(items),
            _ => None,
        }
    }

    /// The members, in order, if this is an object.
    pub fn as_object(&self) -> Option<&[(String, Value)]> {
        match self {
            Value::Object(members) => Some(members),
            _ => None,
        }
    }

    /// The value of the first member named `key`, if this is an object
    /// that has one. Use [`Value::as_object`] to see every duplicate.
    pub fn get(&self, key: &str) -> Option<&Value> {
        self.as_object()?
            .iter()
            .find(|(k, _)| k == key)
            .map(|(_, v)| v)
    }

    /// Checks whether compact JSON for this value fits `limits`.
    /// Refuses excessive depth, size, or value count. Limits are clamped
    /// to this module's caps. The value is unchanged.
    pub fn validate(&self, limits: &Limits) -> Result<(), Error> {
        self.render(limits).map(|_| ())
    }

    fn render(&self, limits: &Limits) -> Result<String, Error> {
        let mut w = Writer {
            out: String::new(),
            size: limits.size(),
            depth: limits.depth(),
            elements: limits.elements(),
            count: 0,
        };
        w.value(self, 0)?;
        Ok(w.out)
    }
}

/// What was wrong with a JSON text, or with a value the writer was asked
/// to write.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ErrorKind {
    /// The text ended in the middle of a value, or held no value at all.
    UnexpectedEnd,
    /// A byte that cannot come where it did.
    UnexpectedByte(u8),
    /// More than whitespace after the one value a JSON text holds.
    TrailingBytes,
    /// Bytes in a string that are not UTF-8.
    InvalidUtf8,
    /// A number that breaks the grammar, such as `01`, `1.` or `-`.
    BadNumber,
    /// A number text longer than [`MAX_NUMBER_LEN`].
    NumberTooLong,
    /// A backslash followed by something other than a known escape, or a
    /// `\u` not followed by four hex digits.
    BadEscape,
    /// A `\u` escape for half of a surrogate pair without the other half.
    LoneSurrogate,
    /// A control character (below U+0020) in a string, unescaped.
    ControlCharacter,
    /// Arrays and objects nested deeper than the limit.
    TooDeep,
    /// More bytes than the size limit.
    TooLarge,
    /// More values than the element limit.
    TooManyElements,
}

/// A JSON error and the byte offset where it was found.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Error {
    /// What went wrong.
    pub kind: ErrorKind,
    /// The offset into the input (or, for [`Values`], into the whole
    /// stream) of the byte that was wrong.
    pub offset: usize,
}

impl Error {
    fn at(kind: ErrorKind, offset: usize) -> Error {
        Error { kind, offset }
    }
}

impl core::fmt::Display for ErrorKind {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            ErrorKind::UnexpectedEnd => write!(f, "the text ended in the middle of a value"),
            ErrorKind::UnexpectedByte(b) => write!(f, "unexpected byte 0x{b:02x}"),
            ErrorKind::TrailingBytes => write!(f, "bytes after the value"),
            ErrorKind::InvalidUtf8 => write!(f, "a string that is not UTF-8"),
            ErrorKind::BadNumber => write!(f, "a number that breaks the grammar"),
            ErrorKind::NumberTooLong => write!(f, "a number longer than {MAX_NUMBER_LEN} bytes"),
            ErrorKind::BadEscape => write!(f, "an unknown escape"),
            ErrorKind::LoneSurrogate => write!(f, "half of a surrogate pair"),
            ErrorKind::ControlCharacter => write!(f, "an unescaped control character in a string"),
            ErrorKind::TooDeep => write!(f, "nested deeper than the limit"),
            ErrorKind::TooLarge => write!(f, "larger than the size limit"),
            ErrorKind::TooManyElements => write!(f, "more values than the limit"),
        }
    }
}

impl core::fmt::Display for Error {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "{} at byte {}", self.kind, self.offset)
    }
}

impl core::error::Error for Error {}

fn parse(input: &[u8]) -> Result<Value, Error> {
    parse_with(input, &Limits::default())
}

/// Reads one JSON text: optional whitespace, one value, optional
/// whitespace, and nothing else. A byte order mark is refused, as RFC
/// 8259 lets a parser do. Any value may be the top-level one.
pub fn parse_with(input: &[u8], limits: &Limits) -> Result<Value, Error> {
    let size = limits.size();
    if input.len() > size {
        return Err(Error::at(ErrorKind::TooLarge, size));
    }
    let mut p = Parser {
        b: input,
        i: 0,
        depth: limits.depth(),
        elements: limits.elements(),
        count: 0,
    };
    p.ws();
    let v = p.value(0)?;
    p.ws();
    if p.i < input.len() {
        return Err(Error::at(ErrorKind::TrailingBytes, p.i));
    }
    Ok(v)
}

fn is_ws(c: u8) -> bool {
    matches!(c, b' ' | b'\t' | b'\n' | b'\r')
}

fn syntax_error(error: json_syntax::Error) -> Error {
    use json_syntax::Error as Syntax;
    let kind = match error {
        Syntax::UnexpectedEnd(_) => ErrorKind::UnexpectedEnd,
        Syntax::UnexpectedByte { byte, .. } => ErrorKind::UnexpectedByte(byte),
        Syntax::InvalidUtf8(_) => ErrorKind::InvalidUtf8,
        Syntax::BadNumber(_) => ErrorKind::BadNumber,
        Syntax::BadEscape(_) => ErrorKind::BadEscape,
        Syntax::LoneSurrogate(_) => ErrorKind::LoneSurrogate,
        Syntax::ControlCharacter(_) => ErrorKind::ControlCharacter,
    };
    Error::at(kind, error.offset())
}

struct Parser<'a> {
    b: &'a [u8],
    i: usize,
    depth: usize,
    elements: usize,
    count: usize,
}

impl Parser<'_> {
    fn ws(&mut self) {
        while self.b.get(self.i).is_some_and(|&c| is_ws(c)) {
            self.i += 1;
        }
    }

    fn err<T>(&self, kind: ErrorKind) -> Result<T, Error> {
        Err(Error::at(kind, self.i))
    }

    /// An error for the byte at `i`: the end, or an unexpected byte.
    fn unexpected<T>(&self) -> Result<T, Error> {
        match self.b.get(self.i) {
            None => self.err(ErrorKind::UnexpectedEnd),
            Some(&c) => self.err(ErrorKind::UnexpectedByte(c)),
        }
    }

    /// One value, at nesting `depth` (the number of arrays and objects
    /// around it). Recursion stops at the depth limit, at most
    /// [`MAX_DEPTH`] levels.
    fn value(&mut self, depth: usize) -> Result<Value, Error> {
        self.count += 1;
        if self.count > self.elements {
            return self.err(ErrorKind::TooManyElements);
        }
        match self.b.get(self.i) {
            Some(b'{') | Some(b'[') if depth >= self.depth => self.err(ErrorKind::TooDeep),
            Some(b'{') => self.object(depth + 1),
            Some(b'[') => self.array(depth + 1),
            Some(b'"') => Ok(Value::String(self.string()?)),
            Some(b't') => self.literal(b"true", Value::Bool(true)),
            Some(b'f') => self.literal(b"false", Value::Bool(false)),
            Some(b'n') => self.literal(b"null", Value::Null),
            Some(b'-' | b'0'..=b'9') => self.number(),
            _ => self.unexpected(),
        }
    }

    fn literal(&mut self, word: &[u8], v: Value) -> Result<Value, Error> {
        for &want in word {
            match self.b.get(self.i) {
                Some(&c) if c == want => self.i += 1,
                _ => return self.unexpected(),
            }
        }
        Ok(v)
    }

    fn number(&mut self) -> Result<Value, Error> {
        let start = self.i;
        let end = json_syntax::scan_number(self.b, start).map_err(syntax_error)?;
        if end - start > MAX_NUMBER_LEN {
            return Err(Error::at(ErrorKind::NumberTooLong, start));
        }
        let Ok(text) = core::str::from_utf8(&self.b[start..end]) else {
            return Err(Error::at(ErrorKind::BadNumber, start));
        };
        self.i = end;
        Ok(Value::Number(Number::known(text.to_string())))
    }

    fn array(&mut self, depth: usize) -> Result<Value, Error> {
        self.i += 1;
        self.ws();
        let mut items = Vec::new();
        if self.b.get(self.i) == Some(&b']') {
            self.i += 1;
            return Ok(Value::Array(items));
        }
        loop {
            items.push(self.value(depth)?);
            self.ws();
            match self.b.get(self.i) {
                Some(b',') => {
                    self.i += 1;
                    self.ws();
                }
                Some(b']') => {
                    self.i += 1;
                    return Ok(Value::Array(items));
                }
                _ => return self.unexpected(),
            }
        }
    }

    fn object(&mut self, depth: usize) -> Result<Value, Error> {
        self.i += 1;
        self.ws();
        let mut members = Vec::new();
        if self.b.get(self.i) == Some(&b'}') {
            self.i += 1;
            return Ok(Value::Object(members));
        }
        loop {
            if self.b.get(self.i) != Some(&b'"') {
                return self.unexpected();
            }
            let key = self.string()?;
            self.ws();
            if self.b.get(self.i) != Some(&b':') {
                return self.unexpected();
            }
            self.i += 1;
            self.ws();
            let v = self.value(depth)?;
            members.push((key, v));
            self.ws();
            match self.b.get(self.i) {
                Some(b',') => {
                    self.i += 1;
                    self.ws();
                }
                Some(b'}') => {
                    self.i += 1;
                    return Ok(Value::Object(members));
                }
                _ => return self.unexpected(),
            }
        }
    }

    /// A string, starting at its opening quote.
    fn string(&mut self) -> Result<String, Error> {
        let (text, end) = json_syntax::read_string(self.b, self.i).map_err(syntax_error)?;
        self.i = end;
        Ok(text)
    }
}

struct Writer {
    out: String,
    size: usize,
    depth: usize,
    elements: usize,
    count: usize,
}

impl Writer {
    fn push(&mut self, s: &str) -> Result<(), Error> {
        if s.len() > self.size.saturating_sub(self.out.len()) {
            return Err(Error::at(ErrorKind::TooLarge, self.size));
        }
        self.out.push_str(s);
        Ok(())
    }

    fn fits(&self) -> Result<(), Error> {
        if self.out.len() > self.size {
            return Err(Error::at(ErrorKind::TooLarge, self.size));
        }
        Ok(())
    }

    fn err<T>(&self, kind: ErrorKind) -> Result<T, Error> {
        Err(Error::at(kind, self.out.len()))
    }

    /// Mirrors [`Parser::value`]: the same depth and element counts, so
    /// what it writes the parser reads. Recursion stops at the depth limit.
    fn value(&mut self, v: &Value, depth: usize) -> Result<(), Error> {
        self.count += 1;
        if self.count > self.elements {
            return self.err(ErrorKind::TooManyElements);
        }
        match v {
            Value::Null => self.push("null"),
            Value::Bool(true) => self.push("true"),
            Value::Bool(false) => self.push("false"),
            Value::Number(n) => self.push(&n.text),
            Value::String(s) => self.string(s),
            Value::Array(_) | Value::Object(_) if depth >= self.depth => {
                self.err(ErrorKind::TooDeep)
            }
            Value::Array(items) => {
                self.push("[")?;
                for (k, item) in items.iter().enumerate() {
                    if k > 0 {
                        self.push(",")?;
                    }
                    self.value(item, depth + 1)?;
                }
                self.push("]")
            }
            Value::Object(members) => {
                self.push("{")?;
                for (k, (key, item)) in members.iter().enumerate() {
                    if k > 0 {
                        self.push(",")?;
                    }
                    self.string(key)?;
                    self.push(":")?;
                    self.value(item, depth + 1)?;
                }
                self.push("}")
            }
        }
    }

    /// A string, quoted, escaping only `"`, `\` and control characters.
    /// It checks the size as it goes, so a long string stops early.
    fn string(&mut self, s: &str) -> Result<(), Error> {
        self.push("\"")?;
        for c in s.chars() {
            match c {
                '"' => self.out.push_str("\\\""),
                '\\' => self.out.push_str("\\\\"),
                '\n' => self.out.push_str("\\n"),
                '\r' => self.out.push_str("\\r"),
                '\t' => self.out.push_str("\\t"),
                '\u{8}' => self.out.push_str("\\b"),
                '\u{c}' => self.out.push_str("\\f"),
                c if (c as u32) < 0x20 => {
                    let hex = format!("\\u{:04x}", c as u32);
                    self.out.push_str(&hex);
                }
                c => self.out.push(c),
            }
            self.fits()?;
        }
        self.push("\"")
    }
}

impl Wire for Value {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads one JSON text within the default limits. Refuses malformed
    /// syntax, a byte order mark, trailing values, and excessive size,
    /// nesting, number length, or value count. Whitespace may surround it.
    fn parse(input: &[u8]) -> Result<Self, Error> {
        parse(input)
    }

    /// Appends compact JSON with members in order and number text intact.
    /// Refuses values beyond the default size, depth, or count limits.
    /// Strings use only required escapes. On error, `out` is unchanged.
    /// The error offset is the size limit for [`ErrorKind::TooLarge`], or
    /// the bytes measured before another failure. Use [`Value::validate`]
    /// for tighter limits.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        out.extend_from_slice(self.render(&Limits::default())?.as_bytes());
        Ok(())
    }
    fn to_bytes(&self) -> Result<Vec<u8>, Self::WriteError> {
        self.render(&Limits::default()).map(String::into_bytes)
    }
}

/// Reads consecutive JSON values without holding input bytes.
///
/// Whitespace is skipped. Scalars end at a delimiter or EOF. Partial
/// values return [`Step::Need`], including at EOF. Syntax and limit errors
/// end the stream. Error offsets count from the start of the stream.
/// Capacity is the clamped size limit plus one delimiter or overflow byte.
/// Drive it with [`Stream<Values>`](fictionet::stdlib::codec::Stream).
/// Values need no separating whitespace. This does not frame JSON Lines;
/// use a line decoder and parse each line for that format.
///
/// ```
/// use fictionet::stdlib::{codec::{Stream, finish, pump}, protocols::json::{Value, Values}};
///
/// let mut stream = Stream::new(Values::new());
/// let mut values = Vec::new();
/// pump(&mut stream, b"true ", |value| values.push(value))?;
/// pump(&mut stream, b"null", |value| values.push(value))?;
/// finish(&mut stream, |value| values.push(value))?;
/// assert_eq!(values, vec![Value::Bool(true), Value::Null]);
/// # Ok::<(), fictionet::stdlib::codec::Fail<fictionet::stdlib::protocols::json::Error>>(())
/// ```
#[derive(Clone, Debug, Default)]
pub struct Values {
    limits: Limits,
    pos: usize,
    scan: Scan,
    consumed: usize,
}

impl Values {
    /// Reads values within the default [`Limits`].
    pub fn new() -> Self {
        Self::default()
    }

    /// Reads values within `limits`, clamped to the module's named caps.
    pub fn with_limits(limits: Limits) -> Self {
        Self {
            limits,
            ..Self::default()
        }
    }

    fn error(&self, kind: ErrorKind, offset: usize) -> Error {
        Error::at(kind, self.consumed.saturating_add(offset))
    }

    fn value(&mut self, input: &[u8], end: usize, eof: bool) -> Result<Step<Value>, Error> {
        let bytes = input.get(..end).unwrap_or_default();
        let mut result = parse_with(bytes, &self.limits);
        if let Err(e) = result
            && self.scan == Scan::Scalar
            && e.kind == ErrorKind::UnexpectedEnd
            && let Some(with_next) = input.get(..=end)
            && let Err(e) = parse_with(with_next, &self.limits)
        {
            // A delimiter interrupted the scalar. Name the byte that interrupted it.
            result = Err(e);
        }
        let value = match result {
            Ok(value) => value,
            Err(e) => {
                if eof
                    && self.scan == Scan::Scalar
                    && matches!(e.kind, ErrorKind::UnexpectedEnd | ErrorKind::BadNumber)
                    && scalar_prefix(bytes)
                {
                    return Ok(Step::Need);
                }
                return Err(self.error(e.kind, e.offset));
            }
        };
        self.pos = 0;
        self.scan = Scan::Idle;
        self.consumed = self.consumed.saturating_add(end);
        Ok(Step::Item(value, end))
    }
}

// A scalar prefix that could become valid with more input.
fn scalar_prefix(bytes: &[u8]) -> bool {
    if [b"true".as_slice(), b"false", b"null"]
        .iter()
        .any(|word| word.starts_with(bytes))
    {
        return true;
    }
    if bytes.len() >= MAX_NUMBER_LEN {
        return false;
    }
    let mut number = bytes.to_vec();
    number.push(b'0');
    matches!(parse(&number), Ok(Value::Number(_)))
}

impl Decode for Values {
    type Item = Value;
    type Error = Error;
    const NAME: &'static str = "JSON";

    fn capacity(&self) -> usize {
        self.limits.size().saturating_add(1)
    }

    fn decode(&mut self, input: &[u8], eof: bool) -> Result<Step<Value>, Error> {
        if self.scan == Scan::Idle {
            let whitespace = input.iter().take_while(|b| is_ws(**b)).count();
            if whitespace > 0 {
                self.consumed = self.consumed.saturating_add(whitespace);
                return Ok(Step::Skip(whitespace));
            }
        }
        while let Some(&c) = input.get(self.pos) {
            let mut end = None;
            match &mut self.scan {
                Scan::Idle => {
                    self.scan = match c {
                        b'{' | b'[' => Scan::Container {
                            depth: 1,
                            in_string: false,
                            escape: false,
                        },
                        b'"' => Scan::Str { escape: false },
                        c if is_scalar_byte(c) => Scan::Scalar,
                        _ => return self.value(input, 1, false),
                    };
                    if matches!(self.scan, Scan::Container { .. }) && self.limits.depth() == 0 {
                        return Err(self.error(ErrorKind::TooDeep, 0));
                    }
                }
                Scan::Container {
                    depth,
                    in_string,
                    escape,
                } => {
                    if *in_string {
                        if *escape {
                            *escape = false;
                        } else if c == b'\\' {
                            *escape = true;
                        } else if c == b'"' {
                            *in_string = false;
                        }
                    } else {
                        match c {
                            b'"' => *in_string = true,
                            b'{' | b'[' => {
                                *depth = depth.saturating_add(1);
                                if *depth > self.limits.depth() {
                                    // Report an earlier syntax error first.
                                    let prefix = input.get(..=self.pos).unwrap_or_default();
                                    let e = parse_with(prefix, &self.limits)
                                        .err()
                                        .unwrap_or(Error::at(ErrorKind::TooDeep, self.pos));
                                    return Err(self.error(e.kind, e.offset));
                                }
                            }
                            b'}' | b']' => {
                                *depth = depth.saturating_sub(1);
                                if *depth == 0 {
                                    end = Some(self.pos.saturating_add(1));
                                }
                            }
                            _ => {}
                        }
                    }
                }
                Scan::Str { escape } => {
                    if *escape {
                        *escape = false;
                    } else if c == b'\\' {
                        *escape = true;
                    } else if c == b'"' {
                        end = Some(self.pos.saturating_add(1));
                    }
                }
                Scan::Scalar => {
                    if !is_scalar_byte(c) {
                        return self.value(input, self.pos, false);
                    }
                }
            }
            // Container depth takes precedence. A scalar
            // at the size limit may already have ended before this byte.
            if self.pos >= self.limits.size() {
                return Err(self.error(ErrorKind::TooLarge, self.limits.size()));
            }
            self.pos = self.pos.saturating_add(1);
            if let Some(end) = end {
                return self.value(input, end, false);
            }
        }
        if eof && self.scan == Scan::Scalar {
            return self.value(input, self.pos, true);
        }
        if eof
            && matches!(self.scan, Scan::Container { .. } | Scan::Str { .. })
            && let Err(error) = parse_with(input, &self.limits)
            && error.kind != ErrorKind::UnexpectedEnd
        {
            return Err(self.error(error.kind, error.offset));
        }
        Ok(Step::Need)
    }
}

#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
enum Scan {
    /// Between values.
    #[default]
    Idle,
    /// Inside an array or object.
    Container {
        depth: usize,
        in_string: bool,
        escape: bool,
    },
    /// Inside a top-level string.
    Str { escape: bool },
    /// Inside a top-level number or literal.
    Scalar,
}

fn is_scalar_byte(c: u8) -> bool {
    c.is_ascii_alphanumeric() || matches!(c, b'+' | b'-' | b'.')
}

