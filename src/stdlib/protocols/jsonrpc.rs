//! JSON-RPC 2.0 envelopes for requests, notifications, and responses.
//!
//! `Message`, `Batch`, and `Body` read and write complete values through
//! `Wire`, and `Messages` decodes single-message lines. This module supplies no
//! request-tracking session, MCP session, server layer, or HTTP transport.
//!
//! This follows the [JSON-RPC specification](https://www.jsonrpc.org/specification).
//! Envelopes keep an ordered [`Value`], including extension members and exact
//! number text. Edit that value to rewrite a tool result without rebuilding
//! the surrounding object. Conversion and writing check the envelope again.
//! Whitespace and string escape spelling are not retained; member order is.
//! Duplicate protocol members are refused. Duplicate extension members and
//! duplicates inside params, results, and error data are kept.
//!
//! For MCP stdio, [`Messages`] applies JSON parsing to [`Lines`]. Every line
//! yields a message or a recoverable [`Error`]. Blank lines are errors.
//! An MCP server may skip them by checking `error.kind == ErrorKind::BlankLine`.
//! An overlong line yields one error, then skips through LF. A final line
//! without LF is refused even if its JSON is complete. LF and CRLF work.
//! Batches belong to the body API, not this single-message stdio framing.
//!
//! ```
//! use fictionet::stdlib::codec::{Stream, try_pump};
//! use fictionet::stdlib::protocols::{json::Value, jsonrpc::{ErrorKind, Message, Messages}};
//!
//! let mut stdin = Stream::new(Messages::new());
//! let mut stdout = Vec::new();
//! let chunk = b"{\"jsonrpc\":\"2.0\",\"method\":\"ping\",\"id\":1}\n";
//! try_pump(&mut stdin, chunk, |item| {
//!     let reply = match item {
//!         Ok(Message::Request(req)) => Some(req.success(Value::Object(vec![]))?),
//!         Ok(Message::Notification(_)) | Ok(Message::Response(_)) => None,
//!         Err(error) if error.kind == ErrorKind::BlankLine => None,
//!         Err(error) if !error.is_response() => Some(error.response()),
//!         Err(_) => None,
//!     };
//!     if let Some(reply) = reply {
//!         if let Err(error) = Message::Response(reply).write_line(&mut stdout) {
//!             eprintln!("reply refused: {error}");
//!         }
//!     }
//!     Ok::<(), Box<dyn core::error::Error>>(())
//! }).map_err(|error| error.to_string())?;
//! assert!(stdout.ends_with(b"\n"));
//! # Ok::<(), Box<dyn core::error::Error>>(())
//! ```
//!
//! For server HTTP bodies, feed each POST's chunks into
//! `Stream::new(Collect::<json::Value>::new(json::MAX_SIZE))`, then call
//! `finish` at that body's end. Pass the value to [`Incoming::from_value`]
//! to retain each invalid batch entry. Convert a `CollectError::Parse` JSON
//! error with [`Error::from`] to build its reply. [`parse_incoming`]
//! provides the same entry handling for bytes already collected.
//! Clients and strict callers can use `Collect::<Body>` to refuse a whole
//! batch on any invalid entry. The MCP layer chooses which revisions permit
//! batches. HTTP routing, session headers, and method dispatch belong there.
//!
//! ```
//! use fictionet::stdlib::codec::{Collect, CollectError, Fail, Stream, Wire, finish, pump};
//! use fictionet::stdlib::protocols::{json, jsonrpc::{Batch, Body, Error, Incoming, Message}};
//!
//! let mut post = Stream::new(Collect::<json::Value>::new(json::MAX_SIZE));
//! let mut values = Vec::new();
//! pump(&mut post, br#"[{"jsonrpc":"2.0","method":"ping","id":"a"},{"foo":"boo"}]"#,
//!     |value| values.push(value))?;
//! let incoming = match finish(&mut post, |value| values.push(value)) {
//!     Ok(()) => Incoming::from_value(values.pop().ok_or("missing body")?),
//!     Err(Fail::Protocol(CollectError::Parse(error))) => Err(Error::from(error)),
//!     Err(error) => return Err(error.into()),
//! };
//! let (batch, entries) = match incoming {
//!     Ok(Incoming::Batch(entries)) => (true, entries),
//!     Ok(Incoming::Message(entry)) => (false, vec![entry]),
//!     Err(error) => (false, vec![Err(error)]),
//! };
//! let mut replies = Vec::new();
//! for entry in entries {
//!     let reply = match entry {
//!         Ok(Message::Request(req)) => Some(req.success(json::Value::Null)?),
//!         Err(error) if !error.is_response() => Some(error.response()),
//!         _ => None,
//!     };
//!     if let Some(reply) = reply {
//!         replies.push(Message::Response(reply));
//!     }
//! }
//! let reply = if batch && !replies.is_empty() {
//!     Some(Body::Batch(Batch { messages: replies }))
//! } else {
//!     replies.pop().map(Body::Message)
//! };
//! if let Some(reply) = reply {
//!     let application_json = reply.to_bytes()?;
//!     // Send these bytes as the HTTP response body, or as SSE event data.
//!     assert!(Body::parse(&application_json).is_ok());
//! }
//! # Ok::<(), Box<dyn core::error::Error>>(())
//! ```
//!
//! The older HTTP+SSE transport uses the same JSON boundary. After an HTTP
//! body decoder and an SSE decoder have delivered an event, pass its joined
//! data bytes to [`Message::parse`]. Use `reply.to_bytes()` for outgoing SSE
//! data. The initial endpoint event is transport metadata, not JSON-RPC.
//! `Pipe` can carry HTTP body chunks into the SSE decoder; `Demux` can own
//! independent body streams. Neither stack needs another JSON byte scanner.
//!
//! ```
//! use fictionet::stdlib::codec::Wire;
//! use fictionet::stdlib::protocols::{json::Value, jsonrpc::Message};
//!
//! // Joined data from a message event in either HTTP+SSE transport.
//! let event_data = br#"{"id":1e400,"result":"old","jsonrpc":"2.0","x":-0}"#;
//! let mut message = Message::parse(event_data)?;
//! if let Value::Object(members) = message.value_mut() {
//!     if let Some((_, result)) = members.iter_mut().find(|(key, _)| key == "result") {
//!         *result = Value::from("replacement");
//!     }
//! }
//! let outgoing_event_data = message.to_bytes()?;
//! assert_eq!(outgoing_event_data,
//!     br#"{"id":1e400,"result":"replacement","jsonrpc":"2.0","x":-0}"#);
//! # Ok::<(), Box<dyn core::error::Error>>(())
//! ```

use core::{convert::Infallible, fmt};
use fictionet::stdlib::codec::{Decode, Ending, LineError, Lines, Map, Step, Wire};
use fictionet::stdlib::protocols::json::{self, Limits, Number, Value};

/// Invalid JSON text.
pub const PARSE_ERROR: i64 = -32700;
/// A value that is not a valid JSON-RPC envelope.
pub const INVALID_REQUEST: i64 = -32600;
/// No method with the requested name is available.
pub const METHOD_NOT_FOUND: i64 = -32601;
/// Method arguments failed application validation.
pub const INVALID_PARAMS: i64 = -32602;
/// An internal JSON-RPC failure.
pub const INTERNAL_ERROR: i64 = -32603;
/// The lowest implementation-defined server error code, inclusive.
pub const SERVER_ERROR_MIN: i64 = -32099;
/// The highest implementation-defined server error code, inclusive.
pub const SERVER_ERROR_MAX: i64 = -32000;
/// Maximum and default line content length: 1 MiB, excluding CRLF or LF.
pub const MAX_LINE: usize = json::MAX_SIZE;

/// Whether `code` is in the implementation-defined server error range.
pub fn is_server_error(code: i64) -> bool {
    (SERVER_ERROR_MIN..=SERVER_ERROR_MAX).contains(&code)
}

/// A request identifier. Number spelling is part of equality.
/// Null and fractional numbers are accepted despite the spec's advice.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Id {
    /// A string identifier.
    String(String),
    /// A number identifier with its exact text.
    Number(Number),
    /// An explicit null identifier; this is not a notification.
    Null,
}

impl Id {
    /// Reads an identifier. Refuses other types and values beyond the default
    /// JSON limits.
    pub fn from_value(mut value: Value) -> Result<Self, Error> {
        bounded(&value)?;
        match &mut value {
            Value::String(s) => Ok(Self::String(core::mem::take(s))),
            Value::Number(n) => Ok(Self::Number(n.clone())),
            Value::Null => Ok(Self::Null),
            _ => Err(problem(ErrorKind::Id)),
        }
    }

    fn read(value: &Value) -> Option<Self> {
        match value {
            Value::String(s) => Some(Self::String(s.clone())),
            Value::Number(n) => Some(Self::Number(n.clone())),
            Value::Null => Some(Self::Null),
            _ => None,
        }
    }

    /// Converts this identifier, refusing strings beyond the JSON limits.
    pub fn to_value(&self) -> Result<Value, Error> {
        if let Self::String(s) = self
            && s.len() > json::MAX_SIZE
        {
            return Err(problem(ErrorKind::Limit(json::Error {
                kind: json::ErrorKind::TooLarge,
                offset: json::MAX_SIZE,
            })));
        }
        let value = match self {
            Self::String(s) => Value::String(s.clone()),
            Self::Number(n) => Value::Number(n.clone()),
            Self::Null => Value::Null,
        };
        bounded(&value)?;
        Ok(value)
    }
}

/// Positional or named parameters. Object order and duplicates are kept.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Params {
    /// Positional parameters.
    Array(Vec<Value>),
    /// Named parameters in their original order.
    Object(Vec<(String, Value)>),
}

impl Params {
    /// Reads parameters, refusing scalars and values beyond JSON limits.
    pub fn from_value(mut value: Value) -> Result<Self, Error> {
        bounded(&value)?;
        match &mut value {
            Value::Array(values) => Ok(Self::Array(core::mem::take(values))),
            Value::Object(members) => Ok(Self::Object(core::mem::take(members))),
            _ => Err(problem(ErrorKind::Params)),
        }
    }

    /// Moves parameters into JSON without changing order or number text.
    /// Refuses values beyond the default JSON limits.
    pub fn to_value(self) -> Result<Value, Error> {
        let value = self.into_value();
        bounded(&value)?;
        Ok(value)
    }

    fn into_value(self) -> Value {
        match self {
            Self::Array(values) => Value::Array(values),
            Self::Object(members) => Value::Object(members),
        }
    }
}

/// Why a JSON-RPC value or framed line was refused, or a write failed.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum ErrorKind {
    /// Invalid JSON syntax, including the parser's byte offset.
    Json(json::Error),
    /// A constructed value exceeds the default JSON limits.
    Limit(json::Error),
    /// A line framing failure, including named length and EOF failures.
    Line(LineError),
    /// A line contains only JSON whitespace or no content.
    BlankLine,
    /// An envelope must be an object.
    Object,
    /// A required member is absent.
    Missing(&'static str),
    /// The version is not the string `2.0`.
    Version,
    /// A protocol member occurs more than once.
    Duplicate(&'static str),
    /// The id is not a string, number, or null.
    Id,
    /// The method is not a string.
    Method,
    /// Params is neither an array nor an object.
    Params,
    /// A request also carries response members, or a response carries params.
    MixedEnvelope,
    /// A response has both result and error, or neither.
    ResultOrError,
    /// The error member is not an object.
    ErrorObject,
    /// An error code is not a number with an exact integer value.
    ErrorCode,
    /// An error message is not a string.
    ErrorMessage,
    /// The envelope has another message kind than the requested type.
    MessageKind,
    /// A batch must be an array.
    Batch,
    /// A batch contains no entries.
    EmptyBatch,
    /// The write destination could not grow, including length overflow.
    Allocation,
}

/// A refusal with a readable id and optional zero-based batch position.
/// Missing, malformed, and duplicate ids become [`Id::Null`]. An otherwise
/// readable id is retained even when another envelope member is invalid.
/// A refused write leaves the destination unchanged.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Error {
    /// The failed rule.
    pub kind: ErrorKind,
    /// Recovered id. [`Self::response`] uses null if this id makes it too large.
    pub id: Id,
    /// The first invalid entry for strict batch conversion.
    pub batch_index: Option<usize>,
    response: bool,
}

impl Error {
    /// The standard response code. JSON syntax, blank lines, and unfinished
    /// lines map to parse error. Envelope, parameter shape, and resource
    /// limits, including [`LineError::TooLong`], map to invalid request
    /// (-32600). A failed write allocation maps to internal error.
    /// Application argument checking uses [`INVALID_PARAMS`] separately.
    /// Never automatically answer a response.
    pub fn rpc_code(&self) -> i64 {
        match &self.kind {
            ErrorKind::Json(e) if is_limit(e) => INVALID_REQUEST,
            ErrorKind::Allocation => INTERNAL_ERROR,
            ErrorKind::Json(_)
            | ErrorKind::BlankLine
            | ErrorKind::Line(LineError::Unterminated | LineError::BareLf) => PARSE_ERROR,
            _ => INVALID_REQUEST,
        }
    }

    /// Whether the refused value was an object with no `method` member and
    /// at least one `result` or `error` member. This includes incomplete
    /// responses. A malformed `method` still marks a call. False means a call
    /// or unknown shape, including empty objects and invalid JSON.
    /// Servers should not answer errors for which this returns true.
    pub fn is_response(&self) -> bool {
        self.response
    }

    /// Builds a response that fits the default JSON and line limits.
    /// Keeps the recovered id if the complete reply fits; otherwise uses null.
    /// The error itself retains the original id. Allocation can still fail
    /// when writing. Callers must check [`Self::is_response`] before replying.
    pub fn response(&self) -> Response {
        let code = self.rpc_code();
        let message = match code {
            PARSE_ERROR => "Parse error",
            INTERNAL_ERROR => "Internal error",
            _ => "Invalid Request",
        };
        let reply = Response::error(self.id.clone(), code, message);
        if checked(&reply.value, Kind::Response).is_ok() {
            reply
        } else {
            Response::error(Id::Null, code, message)
        }
    }
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if let Some(index) = self.batch_index {
            write!(f, "batch entry {index}: ")?;
        }
        match &self.kind {
            ErrorKind::Json(_) => f.write_str("malformed JSON"),
            ErrorKind::Limit(_) => f.write_str("JSON over a limit"),
            ErrorKind::Line(_) => f.write_str("JSON-RPC line framing failed"),
            ErrorKind::BlankLine => f.write_str("blank JSON-RPC line"),
            ErrorKind::Object => f.write_str("JSON-RPC envelope is not an object"),
            ErrorKind::Missing(key) => write!(f, "missing {key}"),
            ErrorKind::Version => f.write_str("jsonrpc must be the string 2.0"),
            ErrorKind::Duplicate(key) => write!(f, "duplicate {key}"),
            ErrorKind::Id => f.write_str("id must be a string, number, or null"),
            ErrorKind::Method => f.write_str("method must be a string"),
            ErrorKind::Params => f.write_str("params must be an array or object"),
            ErrorKind::MixedEnvelope => f.write_str("mixed request and response members"),
            ErrorKind::ResultOrError => {
                f.write_str("response needs exactly one of result and error")
            }
            ErrorKind::ErrorObject => f.write_str("error must be an object"),
            ErrorKind::ErrorCode => f.write_str("error code must be an integer number"),
            ErrorKind::ErrorMessage => f.write_str("error message must be a string"),
            ErrorKind::MessageKind => f.write_str("unexpected JSON-RPC message kind"),
            ErrorKind::Batch => f.write_str("batch must be an array"),
            ErrorKind::EmptyBatch => f.write_str("empty JSON-RPC batch"),
            ErrorKind::Allocation => f.write_str("JSON-RPC output allocation failed"),
        }
    }
}
impl core::error::Error for Error {
    fn source(&self) -> Option<&(dyn core::error::Error + 'static)> {
        match &self.kind {
            ErrorKind::Json(e) | ErrorKind::Limit(e) => Some(e),
            ErrorKind::Line(e) => Some(e),
            _ => None,
        }
    }
}

impl From<json::Error> for Error {
    /// Wraps a JSON parser error with a null id and no batch position.
    /// Syntax errors map to [`PARSE_ERROR`]; JSON limits map to
    /// [`INVALID_REQUEST`]. The input has no known response shape.
    fn from(error: json::Error) -> Self {
        problem(ErrorKind::Json(error))
    }
}

fn problem(kind: ErrorKind) -> Error {
    Error {
        kind,
        id: Id::Null,
        batch_index: None,
        response: false,
    }
}
fn is_limit(e: &json::Error) -> bool {
    matches!(
        e.kind,
        json::ErrorKind::TooLarge
            | json::ErrorKind::TooDeep
            | json::ErrorKind::TooManyElements
            | json::ErrorKind::NumberTooLong
    )
}
fn bounded(value: &Value) -> Result<Vec<u8>, Error> {
    value.to_bytes().map_err(|e| problem(ErrorKind::Limit(e)))
}
fn bounded_envelope(value: &Value) -> Result<Vec<u8>, Error> {
    bounded(value).map_err(|mut error| {
        error.response = response_shape(value);
        error
    })
}
fn envelope_problem(kind: ErrorKind, value: &Value) -> Error {
    Error {
        kind,
        id: recover_id(value),
        batch_index: None,
        response: response_shape(value),
    }
}
fn response_shape(value: &Value) -> bool {
    value.as_object().is_some()
        && value.get("method").is_none()
        && (value.get("result").is_some() || value.get("error").is_some())
}
fn recover_id(value: &Value) -> Id {
    let Some(members) = value.as_object() else {
        return Id::Null;
    };
    let mut ids = members.iter().filter(|(key, _)| key == "id");
    let id = ids.next().and_then(|(_, value)| Id::read(value));
    if ids.next().is_some() {
        Id::Null
    } else {
        id.unwrap_or(Id::Null)
    }
}
fn unique(value: &Value, keys: &[&'static str]) -> Result<(), ErrorKind> {
    let members = value.as_object().ok_or(ErrorKind::Object)?;
    // The key set has a fixed protocol size, so this is linear in members.
    for &key in keys {
        if members.iter().filter(|(k, _)| k == key).take(2).count() > 1 {
            return Err(ErrorKind::Duplicate(key));
        }
    }
    Ok(())
}
fn required<'a>(value: &'a Value, key: &'static str) -> Result<&'a Value, ErrorKind> {
    value.get(key).ok_or(ErrorKind::Missing(key))
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Kind {
    Request,
    Notification,
    Response,
}

fn envelope(value: &Value) -> Result<Kind, ErrorKind> {
    unique(
        value,
        &["jsonrpc", "method", "params", "id", "result", "error"],
    )?;
    if required(value, "jsonrpc")?.as_str() != Some("2.0") {
        return Err(ErrorKind::Version);
    }
    if let Some(id) = value.get("id")
        && !matches!(id, Value::String(_) | Value::Number(_) | Value::Null)
    {
        return Err(ErrorKind::Id);
    }
    if let Some(method) = value.get("method") {
        if method.as_str().is_none() {
            return Err(ErrorKind::Method);
        }
        if value.get("result").is_some() || value.get("error").is_some() {
            return Err(ErrorKind::MixedEnvelope);
        }
        if let Some(params) = value.get("params")
            && !matches!(params, Value::Array(_) | Value::Object(_))
        {
            return Err(ErrorKind::Params);
        }
        Ok(if value.get("id").is_some() {
            Kind::Request
        } else {
            Kind::Notification
        })
    } else {
        if value.get("params").is_some() {
            return Err(ErrorKind::MixedEnvelope);
        }
        if value.get("result").is_some() == value.get("error").is_some() {
            return Err(ErrorKind::ResultOrError);
        }
        required(value, "id")?;
        if let Some(error) = value.get("error") {
            error_object(error)?;
        }
        Ok(Kind::Response)
    }
}

fn error_object(value: &Value) -> Result<(), ErrorKind> {
    if value.as_object().is_none() {
        return Err(ErrorKind::ErrorObject);
    }
    unique(value, &["code", "message", "data"])?;
    let code = required(value, "code")?
        .as_number()
        .ok_or(ErrorKind::ErrorCode)?;
    if !integer(code) {
        return Err(ErrorKind::ErrorCode);
    }
    if required(value, "message")?.as_str().is_none() {
        return Err(ErrorKind::ErrorMessage);
    }
    Ok(())
}

// Check the exact decimal value, never the rounded f64. Exponents may be
// enormous; saturation beyond the bounded mantissa length preserves the test.
fn integer(number: &Number) -> bool {
    let text = number.text();
    let (mantissa, exponent) = text.split_once(['e', 'E']).unwrap_or((text, "0"));
    let digits = mantissa.bytes().filter(u8::is_ascii_digit);
    if digits.clone().all(|b| b == b'0') {
        return true;
    }
    let fraction = mantissa.split_once('.').map_or(0, |(_, s)| s.len());
    let zeros = mantissa
        .bytes()
        .filter(u8::is_ascii_digit)
        .rev()
        .take_while(|b| *b == b'0')
        .count();
    let negative = exponent.starts_with('-');
    let magnitude = exponent
        .bytes()
        .filter(u8::is_ascii_digit)
        .fold(0_i64, |n, b| {
            n.saturating_mul(10).saturating_add(i64::from(b - b'0'))
        });
    let exponent = if negative { -magnitude } else { magnitude };
    exponent.saturating_add(i64::try_from(zeros).unwrap_or(i64::MAX))
        >= i64::try_from(fraction).unwrap_or(i64::MAX)
}

fn checked(value: &Value, kind: Kind) -> Result<Vec<u8>, Error> {
    let bytes = bounded_envelope(value)?;
    check_envelope(value, kind)?;
    Ok(bytes)
}

fn check_envelope(value: &Value, kind: Kind) -> Result<(), Error> {
    let result = envelope(value).and_then(|actual| {
        if actual == kind {
            Ok(())
        } else {
            Err(ErrorKind::MessageKind)
        }
    });
    result.map_err(|kind| envelope_problem(kind, value))
}

/// A method call with an id. Use `new` or `from_value`, then edit `value`
/// in place for proxy rewrites.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Request {
    /// The complete ordered envelope, including extension members.
    /// Direct edits may invalidate it. Conversion and writing refuse
    /// invalid envelopes instead of fixing or dropping members.
    pub value: Value,
}

/// A method call without an id. Valid notifications never require a response.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Notification {
    /// The complete ordered envelope, including extension members.
    /// Direct edits may invalidate it. Conversion and writing refuse
    /// invalid envelopes instead of fixing or dropping members.
    pub value: Value,
}

/// A reply with an id and exactly one of result or error. Its ordered envelope
/// is checked on conversion and writing.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Response {
    /// The complete ordered envelope, including extension members.
    /// Direct edits may invalidate it. Conversion and writing refuse
    /// invalid envelopes instead of fixing or dropping members.
    pub value: Value,
}

fn call(method: String, params: Option<Params>, id: Option<Id>) -> Value {
    let mut fields = vec![
        ("jsonrpc".into(), Value::from("2.0")),
        ("method".into(), Value::String(method)),
    ];
    if let Some(params) = params {
        fields.push(("params".into(), params.into_value()));
    }
    if let Some(id) = id {
        fields.push(("id".into(), id_value(id)));
    }
    Value::Object(fields)
}
fn id_value(id: Id) -> Value {
    match id {
        Id::Null => Value::Null,
        Id::String(s) => Value::String(s),
        Id::Number(n) => Value::Number(n),
    }
}

impl Request {
    /// Checks this message kind and the default JSON limits.
    pub fn from_value(value: Value) -> Result<Self, Error> {
        checked(&value, Kind::Request)?;
        Ok(Self { value })
    }
    /// Checks and copies the complete value, preserving all members.
    /// Refuses invalid envelopes or values beyond default JSON limits.
    pub fn to_value(&self) -> Result<Value, Error> {
        checked(&self.value, Kind::Request)?;
        Ok(self.value.clone())
    }
    /// The method string, or `None` after an invalid direct edit.
    pub fn method(&self) -> Option<&str> {
        self.value.get("method")?.as_str()
    }
    /// The optional parameter value. Direct edits may invalidate its shape.
    pub fn params(&self) -> Option<&Value> {
        self.value.get("params")
    }

    /// Builds a request. Size and nesting are checked on conversion or writing.
    /// Names beginning with `rpc.` are accepted for protocol extensions.
    pub fn new(method: impl Into<String>, params: Option<Params>, id: Id) -> Self {
        Self {
            value: call(method.into(), params, Some(id)),
        }
    }
    /// The id after checking the envelope members. Does not traverse params
    /// or extensions. Conversion and writing check their JSON limits.
    pub fn id(&self) -> Result<Id, Error> {
        check_envelope(&self.value, Kind::Request)?;
        Ok(recover_id(&self.value))
    }
    /// Answers this request with a result and its exact id. Checks envelope
    /// members as [`Self::id`] does. The reply can exceed JSON limits, even
    /// for a valid request with a large id. Handle write errors so a refused
    /// reply does not stop dispatching later messages.
    pub fn success(&self, result: Value) -> Result<Response, Error> {
        Ok(Response::success(self.id()?, result))
    }
    /// Answers this request with an error and its exact id. Checks envelope
    /// members as [`Self::id`] does. The reply can exceed JSON limits, even
    /// for a valid request with a large id. Handle write errors so a refused
    /// reply does not stop dispatching later messages.
    pub fn error(&self, code: i64, message: impl Into<String>) -> Result<Response, Error> {
        Ok(Response::error(self.id()?, code, message))
    }
}
impl Notification {
    /// Checks this message kind and the default JSON limits.
    pub fn from_value(value: Value) -> Result<Self, Error> {
        checked(&value, Kind::Notification)?;
        Ok(Self { value })
    }
    /// Checks and copies the complete value, preserving all members.
    /// Refuses invalid envelopes or values beyond default JSON limits.
    pub fn to_value(&self) -> Result<Value, Error> {
        checked(&self.value, Kind::Notification)?;
        Ok(self.value.clone())
    }
    /// The method string, or `None` after an invalid direct edit.
    pub fn method(&self) -> Option<&str> {
        self.value.get("method")?.as_str()
    }
    /// The optional parameter value. Direct edits may invalidate its shape.
    pub fn params(&self) -> Option<&Value> {
        self.value.get("params")
    }

    /// Builds a notification. Limits are checked on conversion or writing.
    pub fn new(method: impl Into<String>, params: Option<Params>) -> Self {
        Self {
            value: call(method.into(), params, None),
        }
    }
}

/// A JSON-RPC error object. Its complete ordered value includes extensions.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct ErrorObject {
    /// The error object. Direct edits are checked on conversion and writing
    /// of a containing response, including an integer code and string message.
    pub value: Value,
}
impl ErrorObject {
    /// Builds an error without data. Limits are checked on conversion or writing.
    pub fn new(code: i64, message: impl Into<String>) -> Self {
        Self {
            value: Value::Object(vec![
                ("code".into(), Value::from(code)),
                ("message".into(), Value::String(message.into())),
            ]),
        }
    }
    /// Reads an error object with integer code, string message, and optional data.
    /// Extension members are kept. Refuses duplicate protocol members and limits.
    pub fn from_value(value: Value) -> Result<Self, Error> {
        bounded(&value)?;
        error_object(&value).map_err(problem)?;
        Ok(Self { value })
    }
    /// Checks and copies this error, retaining its code spelling and member order.
    pub fn to_value(&self) -> Result<Value, Error> {
        bounded(&self.value)?;
        error_object(&self.value).map_err(problem)?;
        Ok(self.value.clone())
    }
    /// The exact code number, or `None` if missing or not numeric after an edit.
    /// Integer-valued decimal and exponent spellings are accepted by validation.
    pub fn code(&self) -> Option<&Number> {
        self.value.get("code")?.as_number()
    }
    /// The message, or `None` after an invalid direct edit.
    pub fn message(&self) -> Option<&str> {
        self.value.get("message")?.as_str()
    }
    /// Optional error data, with null distinct from absence.
    pub fn data(&self) -> Option<&Value> {
        self.value.get("data")
    }
}

/// The mutually exclusive payload of a validated response.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Outcome {
    /// Successful method result, including null.
    Result(Value),
    /// Error object, including optional data and extension members.
    Error(ErrorObject),
}
impl Response {
    /// Checks this message kind and the default JSON limits.
    pub fn from_value(value: Value) -> Result<Self, Error> {
        checked(&value, Kind::Response)?;
        Ok(Self { value })
    }
    /// Checks and copies the complete value, preserving all members.
    /// Refuses invalid envelopes or values beyond default JSON limits.
    pub fn to_value(&self) -> Result<Value, Error> {
        checked(&self.value, Kind::Response)?;
        Ok(self.value.clone())
    }

    /// Builds a success. Limits are checked on conversion or writing.
    pub fn success(id: Id, result: Value) -> Self {
        Self {
            value: Value::Object(vec![
                ("jsonrpc".into(), Value::from("2.0")),
                ("result".into(), result),
                ("id".into(), id_value(id)),
            ]),
        }
    }
    /// Builds an error response. Use [`Id::Null`] for an unreadable id.
    /// Limits are checked on conversion or writing.
    pub fn error(id: Id, code: i64, message: impl Into<String>) -> Self {
        Self::with_error(id, ErrorObject::new(code, message))
    }
    /// Builds a response from a complete error object, including data and
    /// extensions. The object and limits are checked on conversion or writing.
    pub fn with_error(id: Id, error: ErrorObject) -> Self {
        Self {
            value: Value::Object(vec![
                ("jsonrpc".into(), Value::from("2.0")),
                ("error".into(), error.value),
                ("id".into(), id_value(id)),
            ]),
        }
    }
    /// The response id, after checking the whole envelope and its limits.
    pub fn id(&self) -> Result<Id, Error> {
        checked(&self.value, Kind::Response)?;
        Ok(recover_id(&self.value))
    }
    /// Checks the response and copies its single result or error payload.
    pub fn outcome(&self) -> Result<Outcome, Error> {
        checked(&self.value, Kind::Response)?;
        if let Some(result) = self.value.get("result") {
            return Ok(Outcome::Result(result.clone()));
        }
        match self.value.get("error") {
            Some(error) => Ok(Outcome::Error(ErrorObject {
                value: error.clone(),
            })),
            None => Err(problem(ErrorKind::ResultOrError)),
        }
    }
}

/// One request, notification, or response. It does not contain batches.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Message {
    /// A call that expects a response.
    Request(Request),
    /// A call that expects no response.
    Notification(Notification),
    /// A success or error reply.
    Response(Response),
}
impl Message {
    /// Checks and classifies an envelope, keeping every member. Refuses the
    /// default JSON limits and malformed or ambiguous envelopes.
    pub fn from_value(value: Value) -> Result<Self, Error> {
        bounded_envelope(&value)?;
        Self::from_bounded(value)
    }
    fn from_bounded(value: Value) -> Result<Self, Error> {
        let kind = envelope(&value).map_err(|kind| envelope_problem(kind, &value))?;
        Ok(match kind {
            Kind::Request => Self::Request(Request { value }),
            Kind::Notification => Self::Notification(Notification { value }),
            Kind::Response => Self::Response(Response { value }),
        })
    }
    /// Checks the variant, envelope, and limits, then copies its JSON value.
    pub fn to_value(&self) -> Result<Value, Error> {
        self.render()?;
        Ok(self.value().clone())
    }
    /// The full ordered envelope, for inspecting extensions without copying.
    pub fn value(&self) -> &Value {
        match self {
            Self::Request(r) => &r.value,
            Self::Notification(n) => &n.value,
            Self::Response(r) => &r.value,
        }
    }
    /// The full ordered envelope for edits. Invalid edits are refused on write.
    pub fn value_mut(&mut self) -> &mut Value {
        match self {
            Self::Request(r) => &mut r.value,
            Self::Notification(n) => &mut n.value,
            Self::Response(r) => &mut r.value,
        }
    }
    fn render(&self) -> Result<Vec<u8>, Error> {
        let kind = match self {
            Self::Request(_) => Kind::Request,
            Self::Notification(_) => Kind::Notification,
            Self::Response(_) => Kind::Response,
        };
        checked(self.value(), kind)
    }
    /// Parses exactly one message with caller-selected JSON limits, clamped to
    /// JSON's hard caps. Arrays, trailing values, and invalid envelopes fail.
    pub fn parse_with(input: &[u8], limits: &Limits) -> Result<Self, Error> {
        Self::from_bounded(json::parse_with(input, limits).map_err(Error::from)?)
    }
    /// Appends compact JSON followed by one LF. Refuses invalid envelopes,
    /// JSON limits, or allocation failure.
    /// Strings are escaped by JSON and numbers have checked grammar, so valid
    /// values cannot produce raw newlines. Refusal leaves `out` unchanged.
    pub fn write_line(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        let bytes = self.render()?;
        reserve(
            out,
            bytes
                .len()
                .checked_add(1)
                .ok_or(problem(ErrorKind::Allocation))?,
        )?;
        out.extend_from_slice(&bytes);
        out.push(b'\n');
        Ok(())
    }
}

/// A nonempty array of valid messages. Callers may edit the list; writing
/// refuses an empty list, invalid members, or aggregate JSON limits.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Batch {
    /// Messages in their original order.
    pub messages: Vec<Message>,
}
impl Batch {
    /// Reads a nonempty batch. Reports the first bad entry with its position.
    /// Use [`Incoming::from_value`] to process every entry of a mixed batch.
    pub fn from_value(mut value: Value) -> Result<Self, Error> {
        bounded(&value)?;
        let Value::Array(values) = &mut value else {
            return Err(problem(ErrorKind::Batch));
        };
        let messages = batch_entries(core::mem::take(values))?.collect::<Result<Vec<_>, _>>()?;
        Ok(Self { messages })
    }
    /// Checks nonemptiness, every envelope, and total JSON limits, then copies
    /// the array. Staging is capped at JSON's size and element limits.
    pub fn to_value(&self) -> Result<Value, Error> {
        // Writing to a bounded byte buffer avoids cloning an unbounded list
        // of individually valid messages before checking aggregate limits.
        let bytes = self.render_entries()?;
        json::parse_with(&bytes, &Limits::default()).map_err(|e| problem(ErrorKind::Limit(e)))
    }
    fn render_entries(&self) -> Result<Vec<u8>, Error> {
        if self.messages.is_empty() {
            return Err(problem(ErrorKind::EmptyBatch));
        }
        if self.messages.len() >= json::MAX_ELEMENTS {
            return Err(problem(ErrorKind::Limit(json::Error {
                kind: json::ErrorKind::TooManyElements,
                offset: 0,
            })));
        }
        let mut bytes = vec![b'['];
        for (index, message) in self.messages.iter().enumerate() {
            let part = message.render().map_err(|mut e| {
                e.batch_index = Some(index);
                e
            })?;
            let required = bytes
                .len()
                .checked_add(part.len())
                .and_then(|n| n.checked_add(1 + usize::from(index != 0)));
            if required.is_none_or(|n| n > json::MAX_SIZE) {
                return Err(too_large());
            }
            if index != 0 {
                bytes.push(b',');
            }
            bytes.extend_from_slice(&part);
        }
        bytes.push(b']');
        Ok(bytes)
    }
}
fn too_large() -> Error {
    problem(ErrorKind::Limit(json::Error {
        kind: json::ErrorKind::TooLarge,
        offset: json::MAX_SIZE,
    }))
}

/// One complete transport body: a message or a nonempty batch.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Body {
    /// A single envelope.
    Message(Message),
    /// A nonempty array of envelopes.
    Batch(Batch),
}
impl Body {
    /// Classifies a value. Invalid batch entries fail the whole conversion.
    pub fn from_value(value: Value) -> Result<Self, Error> {
        if matches!(value, Value::Array(_)) {
            Batch::from_value(value).map(Self::Batch)
        } else {
            Message::from_value(value).map(Self::Message)
        }
    }
    /// Checks this body and copies its ordered JSON value within default limits.
    pub fn to_value(&self) -> Result<Value, Error> {
        match self {
            Self::Message(m) => m.to_value(),
            Self::Batch(b) => b.to_value(),
        }
    }
}

/// Server-side input that retains a refusal for every invalid batch entry.
/// This is a reading result, not a wire value. Dispatch requests and reply to
/// their errors; do not answer valid notifications or incoming responses.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Incoming {
    /// A single message, or a refusal with its recovered id.
    Message(Result<Message, Error>),
    /// A nonempty batch with one result per entry, in input order.
    Batch(Vec<Result<Message, Error>>),
}
impl Incoming {
    /// Reads a body value within JSON limits. Empty arrays fail as a whole;
    /// every entry of a nonempty array gets its own result. Nested arrays
    /// are invalid entries. No valid neighboring message is discarded.
    pub fn from_value(value: Value) -> Result<Self, Error> {
        bounded_envelope(&value)?;
        Self::from_bounded(value)
    }
    fn from_bounded(mut value: Value) -> Result<Self, Error> {
        if let Value::Array(values) = &mut value {
            Ok(Self::Batch(
                batch_entries(core::mem::take(values))?.collect(),
            ))
        } else {
            Ok(Self::Message(Message::from_bounded(value)))
        }
    }
}
/// Reads server input with default limits, retaining individual batch errors.
/// Invalid JSON and empty batches return a single whole-body error.
pub fn parse_incoming(input: &[u8]) -> Result<Incoming, Error> {
    parse_incoming_with(input, &Limits::default())
}
/// Reads server input with tighter JSON limits and individual batch errors.
/// Invalid JSON, resource limits, and empty arrays fail the whole body.
pub fn parse_incoming_with(input: &[u8], limits: &Limits) -> Result<Incoming, Error> {
    Incoming::from_bounded(json::parse_with(input, limits).map_err(Error::from)?)
}

fn batch_entries(
    values: Vec<Value>,
) -> Result<impl Iterator<Item = Result<Message, Error>>, Error> {
    if values.is_empty() {
        return Err(problem(ErrorKind::EmptyBatch));
    }
    Ok(values.into_iter().enumerate().map(|(index, value)| {
        Message::from_bounded(value).map_err(|mut error| {
            error.batch_index = Some(index);
            error
        })
    }))
}

fn reserve(out: &mut Vec<u8>, additional: usize) -> Result<(), Error> {
    out.len()
        .checked_add(additional)
        .ok_or(problem(ErrorKind::Allocation))?;
    out.try_reserve(additional)
        .map_err(|_| problem(ErrorKind::Allocation))
}
fn append(out: &mut Vec<u8>, bytes: &[u8]) -> Result<(), Error> {
    reserve(out, bytes.len())?;
    out.extend_from_slice(bytes);
    Ok(())
}
impl Wire for Message {
    type ParseError = Error;
    type WriteError = Error;
    /// Reads exactly one envelope within default JSON limits. Refuses batches,
    /// invalid versions, ids, params, response shapes, and trailing values.
    fn parse(input: &[u8]) -> Result<Self, Error> {
        Self::parse_with(input, &Limits::default())
    }
    /// Appends compact JSON without a line ending. Refuses malformed or
    /// mismatched envelopes, JSON limits, and destination allocation failure.
    /// Refusal leaves `out` unchanged.
    /// JSON escaping and checked numbers prevent raw CR or LF in the output.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        let bytes = self.render()?;
        append(out, &bytes)
    }
}
impl Wire for Batch {
    type ParseError = Error;
    type WriteError = Error;
    /// Reads one nonempty array within default JSON limits. Refuses invalid
    /// entries, scalar bodies, empty batches, and trailing values.
    fn parse(input: &[u8]) -> Result<Self, Error> {
        Self::from_value(json::parse_with(input, &Limits::default()).map_err(Error::from)?)
    }
    /// Appends compact JSON. Refuses empty batches, invalid envelopes, and
    /// aggregate size, depth, or element limits, and destination allocation
    /// failure. Leaves `out` unchanged on error.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        let bytes = self.render_entries()?;
        // Accounts for the outer array's depth and aggregate element count.
        Value::parse(&bytes).map_err(|e| problem(ErrorKind::Limit(e)))?;
        append(out, &bytes)
    }
}
impl Wire for Body {
    type ParseError = Error;
    type WriteError = Error;
    /// Reads one message or nonempty batch. Refuses invalid JSON, envelopes,
    /// trailing values, and default JSON limits.
    fn parse(input: &[u8]) -> Result<Self, Error> {
        Self::from_value(Value::parse(input).map_err(Error::from)?)
    }
    /// Appends compact JSON. Refuses everything the contained message or
    /// batch writer refuses. On refusal, the destination is unchanged.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        match self {
            Self::Message(m) => m.write(out),
            Self::Batch(b) => b.write(out),
        }
    }
}

/// Newline-delimited single messages for stdio, built on [`Lines`].
/// The item is `Result<Message, Error>`; errors do not stop framing.
/// An MCP server may skip items whose public kind is [`ErrorKind::BlankLine`].
/// It retains no input or payload state and processes input in linear time.
pub struct Messages {
    lines: Map<Lines, LineParser>,
}
type LineParser =
    Box<dyn FnMut(Result<Vec<u8>, LineError>) -> Result<Message, Error> + Send + Sync>;
impl Default for Messages {
    fn default() -> Self {
        Self::new()
    }
}
impl Messages {
    /// Uses a 1 MiB line limit and default JSON limits: depth 128 and 100,000
    /// values. The driver's capacity is the line limit plus two ending bytes.
    pub fn new() -> Self {
        Self::with_limits(Limits::default())
    }
    /// Sets the JSON limits. The `size` field is also the line's content
    /// limit, clamped to [`MAX_LINE`]; the other caps are clamped by
    /// [`json::parse_with`]. A zero size accepts only empty content,
    /// reported as a blank-line error.
    pub fn with_limits(limits: Limits) -> Self {
        Self {
            lines: Lines::new(limits.size.min(MAX_LINE), Ending::LfOrCrlf).map(Box::new(
                move |line: Result<Vec<u8>, LineError>| {
                    let line = line.map_err(|error| problem(ErrorKind::Line(error)))?;
                    if line.iter().all(|b| matches!(b, b' ' | b'\t' | b'\r')) {
                        return Err(problem(ErrorKind::BlankLine));
                    }
                    Message::parse_with(&line, &limits)
                },
            )
                as LineParser),
        }
    }
}
impl Decode for Messages {
    type Item = Result<Message, Error>;
    type Error = Infallible;
    const NAME: &'static str = "JSON-RPC lines";
    /// Line content cap plus two terminator bytes; at most 1 MiB plus two.
    fn capacity(&self) -> usize {
        self.lines.capacity()
    }
    /// Reads a line, then parses JSON and checks the envelope. Blank, overlong,
    /// unfinished, malformed, and invalid lines yield recoverable error items.
    /// An overlong line is skipped through LF before another item is read.
    fn decode(&mut self, input: &[u8], eof: bool) -> Result<Step<Self::Item>, Infallible> {
        self.lines.decode(input, eof)
    }
    /// Bytes retained by the line decoder outside the input buffer: zero.
    fn held(&self) -> usize {
        self.lines.held()
    }
}

