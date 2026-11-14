//! RESP, the Redis protocol: reading and writing values and commands, in
//! both its versions, with no I/O.
//!
//! `Value`, `Resp2`, and `Command` implement `Wire`. `Values` and `Commands`
//! decode streams. There is no Redis session or server layer, command execution,
//! data store, or live transport.
//!
//! Redis, and the servers that copy it, speak RESP over TCP, usually on
//! port 6379. A client sends each command as an array of bulk strings, or
//! as one line of text typed into telnet (an inline command). The server
//! answers each command with one value. RESP2 has five types: simple
//! strings, errors, integers, bulk strings and arrays, plus null forms of
//! the last two. RESP3, which a client asks for with `HELLO 3`, adds null,
//! booleans, doubles, big numbers, bulk errors, verbatim strings, maps,
//! sets, pushes and attributes. It also lets a sender stream a string or
//! an aggregate whose size it does not know yet. This module follows the
//! RESP specification in the Redis documentation and the RESP3
//! specification in redis-specifications.
//!
//! Nothing here reads a socket. A world that plays a Redis server uses
//! [`Stream<Commands>`](fictionet::stdlib::codec::Stream) to read requests and
//! [`Resp2::mapped`] to convert replies before [`Resp2::write`] sends them.
//! After `HELLO 3`, it uses [`Value::write`]. RESP2 writes null as `$-1\r\n`;
//! RESP3 writes `_\r\n`. A client uses
//! [`Stream<Values>`](fictionet::stdlib::codec::Stream) to read replies. Which commands
//! exist and what they do is up to world code.
//!
//! Every reader checks lengths, counts and nesting against [`Limits`].
//! A partial value waits for more input. At EOF it is truncated. A
//! [`Error`] ends the stream. A server can answer it with
//! [`Error::reply`] and close the connection.
//!
//! ```
//! use std::collections::HashMap;
//! use fictionet::stdlib::codec::{Stream, Wire, pump, finish};
//! use fictionet::stdlib::protocols::resp::{Commands, Resp2, Value};
//!
//! let mut store: HashMap<Vec<u8>, Vec<u8>> = HashMap::new();
//! let mut stream = Stream::new(Commands::new());
//! let mut commands = Vec::new();
//! // A SET as an array of bulk strings, then a GET typed into telnet.
//! pump(&mut stream, b"*3\r\n$3\r\nSET\r\n$3\r\nkey\r\n$5\r\nhello\r\nGET key\r\n",
//!     |command| commands.push(command)).unwrap();
//! finish(&mut stream, |command| commands.push(command)).unwrap();
//! let mut out = Vec::new();
//! for command in commands {
//!     let reply = match (command.name().as_deref(), command.args.as_slice()) {
//!         (Some("SET"), [_, k, v]) => {
//!             store.insert(k.clone(), v.clone());
//!             Value::ok()
//!         }
//!         (Some("GET"), [_, k]) => store.get(k).map_or(Value::Null, |v| Value::Bulk(v.clone())),
//!         _ => Value::error("ERR unknown command"),
//!     };
//!     Resp2::mapped(reply).write(&mut out).unwrap();
//! }
//! assert_eq!(out, b"+OK\r\n$5\r\nhello\r\n");
//!
//! let reply = Value::parse(b"%1\r\n+role\r\n+master\r\n").unwrap();
//! assert_eq!(reply, Value::Map(vec![(Value::simple("role"), Value::simple("master"))]));
//! assert_eq!(reply.to_bytes().unwrap(), b"%1\r\n+role\r\n+master\r\n");
//! ```

extern crate alloc;

use alloc::{
    borrow::ToOwned,
    boxed::Box,
    format,
    string::{String, ToString},
    vec::Vec,
};
use fictionet::stdlib::codec::ascii::hex_value;
use fictionet::stdlib::codec::{self, Decode, Wire};

/// The TCP port Redis servers listen on.
pub const PORT: u16 = 6379;
/// The longest bulk string, bulk error or verbatim string the readers
/// accept by default, in bytes. Redis allows 512 MB, which a world rarely
/// needs, so the default is smaller.
pub const MAX_BULK_LEN: usize = 16 * 1024 * 1024;
/// The most elements one array, set or push, or entries one map or
/// attribute, may have by default. Redis before 7.0 allowed the same
/// number of arguments in a command.
pub const MAX_ELEMENTS: usize = 1024 * 1024;
/// How many aggregates may nest inside each other by default. An
/// attribute counts as one level.
pub const MAX_DEPTH: usize = 32;
/// The longest line by default: the text of a simple string, an error, a
/// number or an inline command, without its type byte and line end. Redis
/// allows inline commands of the same length.
pub const MAX_LINE_LEN: usize = 64 * 1024;
/// The most bytes one whole value or command may take by default.
/// This also bounds the unread input in a default stream.
pub const MAX_FRAME_LEN: usize = 64 * 1024 * 1024;

/// The byte each type's encoding starts with.
pub mod marker {
    /// A simple string: `+OK\r\n`.
    pub const SIMPLE: u8 = b'+';
    /// A simple error: `-ERR message\r\n`.
    pub const ERROR: u8 = b'-';
    /// An integer: `:1000\r\n`.
    pub const INTEGER: u8 = b':';
    /// A bulk string: `$5\r\nhello\r\n`.
    pub const BULK: u8 = b'$';
    /// An array: `*2\r\n` and two values.
    pub const ARRAY: u8 = b'*';
    /// RESP3 null: `_\r\n`.
    pub const NULL: u8 = b'_';
    /// RESP3 boolean: `#t\r\n` or `#f\r\n`.
    pub const BOOLEAN: u8 = b'#';
    /// RESP3 double: `,1.23\r\n`.
    pub const DOUBLE: u8 = b',';
    /// RESP3 big number: `(12345678901234567890\r\n`.
    pub const BIG_NUMBER: u8 = b'(';
    /// RESP3 bulk error: `!21\r\nSYNTAX invalid syntax\r\n`.
    pub const BULK_ERROR: u8 = b'!';
    /// RESP3 verbatim string: `=15\r\ntxt:Some string\r\n`.
    pub const VERBATIM: u8 = b'=';
    /// RESP3 map: `%1\r\n` and a key and a value.
    pub const MAP: u8 = b'%';
    /// RESP3 attribute: `|1\r\n`, a key and a value, then the value they
    /// describe.
    pub const ATTRIBUTE: u8 = b'|';
    /// RESP3 set: `~2\r\n` and two values.
    pub const SET: u8 = b'~';
    /// RESP3 push: `>2\r\n` and two values.
    pub const PUSH: u8 = b'>';
    /// One chunk of a RESP3 streamed string: `;5\r\nhello\r\n`.
    pub const CHUNK: u8 = b';';
    /// The end of a RESP3 streamed aggregate: `.\r\n`.
    pub const END: u8 = b'.';
}

/// The deepest nesting the readers take, whatever [`Limits::depth`]
/// says, since they recurse once per level.
const DEPTH_CEILING: usize = 256;

/// The most elements a reader reserves room for before they come.
const PREALLOC: usize = 4096;

/// How much the readers accept. Anything over a limit is a
/// [`Error`]. The writers keep to [`Limits::DEFAULT`], so what they
/// write is always read back under the default limits.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Limits {
    /// The longest bulk string, bulk error or verbatim string, and the
    /// longest argument of a command, in bytes.
    pub bulk: usize,
    /// The most elements of one aggregate, or entries of one map.
    pub elements: usize,
    /// How many aggregates may nest inside each other. The readers
    /// recurse once per level, so they take no more than 256 levels
    /// whatever this says.
    pub depth: usize,
    /// The longest line, without its type byte and line end.
    pub line: usize,
    /// The most bytes one whole value or command may take.
    pub frame: usize,
}

impl Limits {
    /// The limits named by this module's constants.
    pub const DEFAULT: Limits = Limits {
        bulk: MAX_BULK_LEN,
        elements: MAX_ELEMENTS,
        depth: MAX_DEPTH,
        line: MAX_LINE_LEN,
        frame: MAX_FRAME_LEN,
    };
}

impl Default for Limits {
    fn default() -> Limits {
        Limits::DEFAULT
    }
}

/// One RESP value, of either version. Strings are bytes, since RESP does
/// not say what encoding text is in.
///
/// A streamed string reads as a [`Value::Bulk`] and a streamed aggregate
/// as the plain aggregate, since the result is the same. The writers never
/// stream.
#[derive(Clone, Debug, PartialEq)]
pub enum Value {
    /// A simple string, such as `OK`. It holds no CR or LF.
    Simple(Vec<u8>),
    /// A simple error, such as `ERR unknown command`. It holds no CR or
    /// LF.
    Error(Vec<u8>),
    /// A signed 64-bit integer.
    Integer(i64),
    /// A bulk string: any bytes.
    Bulk(Vec<u8>),
    /// An array of values.
    Array(Vec<Value>),
    /// No value. [`Value::write`] emits RESP3 `_\r\n`.
    /// [`Resp2::write`] emits the RESP2 null bulk string, `$-1\r\n`.
    Null,
    /// The RESP2 null array (`*-1`), which Redis sends when, for example,
    /// BLPOP times out. The writer preserves its `*-1` form.
    NullArray,
    /// RESP3 boolean.
    Boolean(bool),
    /// RESP3 double.
    Double(f64),
    /// RESP3 big number: an optional sign and decimal digits, as text.
    BigNumber(String),
    /// RESP3 bulk error: an error that may hold any bytes.
    BulkError(Vec<u8>),
    /// RESP3 verbatim string: text with a three-byte format, such as `txt`
    /// or `mkd`.
    Verbatim {
        /// The format, such as `txt`.
        format: [u8; 3],
        /// The text.
        text: Vec<u8>,
    },
    /// RESP3 map: keys and values, in the order they came.
    Map(Vec<(Value, Value)>),
    /// RESP3 set.
    Set(Vec<Value>),
    /// RESP3 push: data the server sends without being asked, such as a
    /// Pub/Sub message.
    Push(Vec<Value>),
    /// RESP3 attribute: extra data about the value that follows it.
    Attribute {
        /// The attribute's keys and values.
        attributes: Vec<(Value, Value)>,
        /// The value they describe.
        value: Box<Value>,
    },
}

/// A reply in Redis's RESP2 form, used before a client selects `HELLO 3`.
///
/// Parsing and writing accept only RESP2 variants, including both null forms.
/// Writing refuses RESP3-only variants at any depth. Use [`Resp2::mapped`]
/// to convert a reply first. Both wire methods use [`Limits::DEFAULT`].
/// Writing never clips fields.
///
/// ```
/// use fictionet::stdlib::codec::Wire;
/// use fictionet::stdlib::protocols::resp::{Resp2, Value};
///
/// let missing = Resp2(Value::Null);
/// assert_eq!(missing.to_bytes().unwrap(), b"$-1\r\n");
/// assert_eq!(Resp2::parse(b"$-1\r\n").unwrap(), missing);
/// let reply = Resp2::mapped(Value::Boolean(true));
/// let mut bytes = Vec::new();
/// reply.write(&mut bytes).unwrap();
/// assert_eq!(bytes, b":1\r\n");
/// assert_eq!(Resp2::parse(&bytes).unwrap(), reply);
/// ```
#[derive(Clone, Debug, PartialEq)]
pub struct Resp2(
    /// The value to encode without changing its RESP2 representation.
    pub Value,
);

impl Resp2 {
    /// Converts a reply using Redis's RESP2 mapping.
    ///
    /// Booleans become integers. Doubles, big numbers, and verbatim text
    /// become bulk strings. Bulk errors become simple errors. Maps become
    /// flat arrays of keys and values. Sets and pushes become arrays.
    /// Attribute wrappers and their entries are dropped. Null forms stay
    /// distinct. Children are converted by the same rules.
    ///
    /// No field is clipped. Oversized or overly nested aggregates are
    /// left for [`Resp2::write`] to refuse. Other limits apply to the
    /// converted fields, so a bulk error containing CR or LF is refused.
    pub fn mapped(value: Value) -> Self {
        Self(map_resp2(value, 0))
    }
}

fn map_resp2(mut value: Value, depth: usize) -> Value {
    // Unwrap attributes without recursion, even when they exceed the wire depth.
    while let Value::Attribute { value: inner, .. } = value {
        value = *inner;
    }
    match value {
        Value::Boolean(b) => Value::Integer(i64::from(b)),
        Value::Double(n) => Value::Bulk(fmt_double(n).into_bytes()),
        Value::BigNumber(text) => Value::Bulk(text.into_bytes()),
        Value::BulkError(bytes) => Value::Error(bytes),
        Value::Verbatim { text, .. } => Value::Bulk(text),
        Value::Array(items) | Value::Set(items) | Value::Push(items) => {
            if depth >= MAX_DEPTH || items.len() > MAX_ELEMENTS {
                return Value::Array(items);
            }
            Value::Array(
                items
                    .into_iter()
                    .map(|item| map_resp2(item, depth + 1))
                    .collect(),
            )
        }
        Value::Map(entries) => {
            if depth >= MAX_DEPTH || entries.len() > MAX_ELEMENTS / 2 {
                return Value::Map(entries);
            }
            Value::Array(
                entries
                    .into_iter()
                    .flat_map(|(k, v)| [k, v])
                    .map(|v| map_resp2(v, depth + 1))
                    .collect(),
            )
        }
        value => value,
    }
}

/// Why bytes are not RESP, or why an exact value or command cannot be read
/// or written. After an error from [`Values`] or [`Commands`] the stream
/// holds no more values a reader can find, and a server answers with
/// [`Error::reply`] and closes the connection.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// A value started with a type marker this reader does not accept.
    UnknownType(u8),
    /// A line held a CR not followed by LF, or an LF with no CR before it.
    BadLineEnd,
    /// A line ran past [`Limits::line`] without ending.
    LineTooLong,
    /// A length or count was not a number this type allows.
    BadLength,
    /// A bulk string, or a command's argument, was longer than
    /// [`Limits::bulk`].
    BulkTooLong,
    /// An aggregate or a command had more than [`Limits::elements`]
    /// elements.
    TooManyElements,
    /// Aggregates nested deeper than [`Limits::depth`].
    TooDeep,
    /// A bulk string's data was not followed by CR LF.
    MissingCrlf,
    /// A value of the type with this marker had text that type does not
    /// allow, such as `:12a` or `#x`.
    ValueSyntax(u8),
    /// An element of a command array did not start with `$`, but with
    /// this byte.
    ExpectedBulk(u8),
    /// An inline command had a quote that does not close, or a closing
    /// quote followed by something other than a space.
    UnbalancedQuotes,
    /// An inline command's line held a NUL byte.
    InlineNul,
    /// A value or command took more than [`Limits::frame`] bytes.
    FrameTooLarge,
    /// The input ended inside a frame.
    Incomplete,
    /// Bytes follow the first complete frame.
    Trailing,
    /// The value cannot be written unchanged under [`Limits::DEFAULT`].
    Unwritable,
}

fictionet::error_display!(Error, f, {
    Error::UnknownType(c) => write!(f, "unknown type byte '{}'", c.escape_ascii()),
    Error::BadLineEnd => f.write_str("a line ends with a lone CR or LF"),
    Error::LineTooLong => f.write_str("too big inline request"),
    Error::BadLength => f.write_str("invalid length"),
    Error::BulkTooLong => f.write_str("invalid bulk length"),
    Error::TooManyElements => f.write_str("invalid multibulk length"),
    Error::TooDeep => f.write_str("values nested too deep"),
    Error::MissingCrlf => f.write_str("bulk data not followed by CRLF"),
    Error::ValueSyntax(c) => write!(f, "malformed value of type '{}'", c.escape_ascii()),
    Error::ExpectedBulk(c) => write!(f, "expected '$', got '{}'", c.escape_ascii()),
    Error::UnbalancedQuotes => f.write_str("unbalanced quotes in request"),
    Error::InlineNul => f.write_str("NUL byte in inline request"),
    Error::FrameTooLarge => f.write_str("value too large"),
    Error::Incomplete => f.write_str("incomplete RESP frame"),
    Error::Trailing => f.write_str("bytes follow the RESP frame"),
    Error::Unwritable => f.write_str("value cannot be written without changing it"),
});

impl Error {
    /// The error reply a Redis server sends before it closes the
    /// connection, such as `-ERR Protocol error: invalid bulk length`.
    pub fn reply(self) -> Value {
        Value::Error(format!("ERR Protocol error: {self}").into_bytes())
    }
}

/// Why a reader stopped: it needs at least this many bytes in all, or the
/// bytes are bad.
enum Fail {
    Need(usize),
    Bad(Error),
}

impl From<Error> for Fail {
    fn from(e: Error) -> Fail {
        Fail::Bad(e)
    }
}

type Step<T> = Result<(T, usize), Fail>;

impl Value {
    /// The simple string `OK`.
    pub fn ok() -> Value {
        Value::Simple(b"OK".to_vec())
    }

    /// A simple string.
    pub fn simple(s: impl Into<Vec<u8>>) -> Value {
        Value::Simple(s.into())
    }

    /// A simple error. By convention it starts with an upper-case word,
    /// such as `ERR` or `WRONGTYPE`.
    pub fn error(message: &str) -> Value {
        Value::Error(message.as_bytes().to_vec())
    }

    /// A bulk string.
    pub fn bulk(b: impl Into<Vec<u8>>) -> Value {
        Value::Bulk(b.into())
    }

    /// The bytes of a simple string, bulk string or verbatim string's
    /// text, or `None` for any other value.
    pub fn as_bytes(&self) -> Option<&[u8]> {
        match self {
            Value::Simple(s) | Value::Bulk(s) => Some(s),
            Value::Verbatim { text, .. } => Some(text),
            _ => None,
        }
    }

    /// Whether the value is either kind of null.
    pub fn is_null(&self) -> bool {
        matches!(self, Value::Null | Value::NullArray)
    }

    /// Whether the value is a simple or bulk error.
    pub fn is_error(&self) -> bool {
        matches!(self, Value::Error(_) | Value::BulkError(_))
    }
}

/// A command, as a client sends it: the command's name and its
/// arguments, each a byte string. `args[0]` is the name.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Command {
    /// The name, then the arguments.
    pub args: Vec<Vec<u8>>,
}

impl Command {
    /// A command from its name and arguments, such as
    /// `Command::new(["SET", "key", "value"])`.
    pub fn new<A: AsRef<[u8]>>(args: impl IntoIterator<Item = A>) -> Command {
        Command {
            args: args.into_iter().map(|a| a.as_ref().to_vec()).collect(),
        }
    }

    /// The command's name in upper case, or `None` for a command with no
    /// arguments. Bytes that are not UTF-8 become U+FFFD.
    pub fn name(&self) -> Option<String> {
        self.args
            .first()
            .map(|a| String::from_utf8_lossy(a).to_ascii_uppercase())
    }

    /// Whether the command's name is `name`, ignoring ASCII case.
    pub fn is(&self, name: &str) -> bool {
        self.args
            .first()
            .is_some_and(|a| a.eq_ignore_ascii_case(name.as_bytes()))
    }

    /// Argument `i`, where 0 is the name.
    pub fn arg(&self, i: usize) -> Option<&[u8]> {
        self.args.get(i).map(Vec::as_slice)
    }

    /// The command in a value: an array of bulk strings or simple strings.
    /// Any other value gives `None`.
    pub fn from_value(v: &Value) -> Option<Command> {
        let Value::Array(items) = v else { return None };
        let args = items.iter().map(|i| match i {
            Value::Bulk(b) | Value::Simple(b) => Some(b.clone()),
            _ => None,
        });
        Some(Command {
            args: args.collect::<Option<Vec<_>>>()?,
        })
    }

    /// The command as a value: an array of bulk strings.
    pub fn to_value(&self) -> Value {
        Value::Array(self.args.iter().map(|a| Value::Bulk(a.clone())).collect())
    }
}

/// Reads RESP reply values without retaining input bytes.
///
/// Use with [`codec::Stream`] for bounded input. Scanning resumes across
/// calls, so pushing one byte at a time takes linear time. Parse errors
/// end the stream. Partial values return [`codec::Step::Need`] at EOF,
/// which the driver reports as [`codec::Fail::Truncated`].
#[derive(Debug)]
pub struct Values {
    limits: Limits,
    need: usize,
    scan: Scan,
}

impl Default for Values {
    fn default() -> Self {
        Self::new()
    }
}

impl Values {
    /// Creates a decoder using [`Limits::DEFAULT`].
    pub fn new() -> Self {
        Self::with_limits(Limits::DEFAULT)
    }

    /// Creates a decoder with custom limits.
    /// The frame limit is clamped to [`MAX_FRAME_LEN`]. Zero refuses all
    /// nonempty input and uses one byte of input capacity.
    pub fn with_limits(mut limits: Limits) -> Self {
        limits.frame = limits.frame.min(MAX_FRAME_LEN);
        // Fixed room for nesting counters, including a streamed string
        // inside the deepest aggregate. No input bytes are stored here.
        let scan = Scan {
            open: Vec::with_capacity(depth_limit(&limits) + 1),
            ..Scan::default()
        };
        Self {
            limits,
            need: 0,
            scan,
        }
    }

    /// The effective limits, including the clamped frame limit.
    pub fn limits(&self) -> Limits {
        self.limits
    }

    fn read<T>(
        &mut self,
        input: &[u8],
        mode: Mode,
        parse: fn(&[u8], &Limits) -> Step<T>,
    ) -> Result<codec::Step<T>, Error> {
        if input.is_empty() {
            return Ok(codec::Step::Need);
        }
        let bytes = frame(input, &self.limits);
        if bytes.len() < self.need {
            return Ok(codec::Step::Need);
        }
        if let Some(need) = scan(&mut self.scan, bytes, &self.limits, mode)
            && need <= self.limits.frame
        {
            self.need = need;
            return Ok(codec::Step::Need);
        }
        match parse(bytes, &self.limits) {
            Ok((item, used)) => {
                self.need = 0;
                self.scan.pos = 0;
                self.scan.open.clear();
                self.scan.quiet = None;
                Ok(codec::Step::Item(item, used))
            }
            Err(Fail::Need(need)) => {
                self.need = need;
                Ok(codec::Step::Need)
            }
            Err(Fail::Bad(error)) => Err(error),
        }
    }
}

impl Decode for Values {
    type Item = Value;
    type Error = Error;
    const NAME: &'static str = "RESP values";

    fn capacity(&self) -> usize {
        self.limits.frame.max(1)
    }

    /// Reserved nesting counters, bounded by the 256-level depth ceiling
    /// plus one streamed string. This allocation stays fixed across `Need`.
    fn held(&self) -> usize {
        self.scan
            .open
            .capacity()
            .saturating_mul(core::mem::size_of::<Open>())
    }

    fn decode(&mut self, input: &[u8], _eof: bool) -> Result<codec::Step<Value>, Error> {
        self.read(input, Mode::Value, value_top)
    }
}

/// Reads RESP requests as a server does, including inline commands.
///
/// Use with [`codec::Stream`]. Commands with no arguments are skipped.
/// Limits, scanning, terminal parse errors, and EOF follow [`Values`].
#[derive(Debug, Default)]
pub struct Commands {
    values: Values,
}

impl Commands {
    /// Creates a decoder using [`Limits::DEFAULT`].
    pub fn new() -> Self {
        Self::default()
    }

    /// Creates a decoder with the same limit policy as [`Values::with_limits`].
    pub fn with_limits(limits: Limits) -> Self {
        Self {
            values: Values::with_limits(limits),
        }
    }

    /// The effective limits, including the clamped frame limit.
    pub fn limits(&self) -> Limits {
        self.values.limits()
    }
}

impl Decode for Commands {
    type Item = Command;
    type Error = Error;
    const NAME: &'static str = "RESP commands";

    fn capacity(&self) -> usize {
        self.values.capacity()
    }

    fn held(&self) -> usize {
        self.values.held()
    }

    fn decode(&mut self, input: &[u8], _eof: bool) -> Result<codec::Step<Command>, Error> {
        Ok(match self.values.read(input, Mode::Command, command_top)? {
            codec::Step::Item(command, used) if command.args.is_empty() => codec::Step::Skip(used),
            step => step,
        })
    }
}

// Reading.

/// How far a decoder has checked the value or command it waits for.
/// Positions count from the first unread byte.
#[derive(Debug, Default)]
struct Scan {
    /// Where the next element starts.
    pos: usize,
    /// The aggregates still open, outermost first.
    open: Vec<Open>,
    /// A line the last attempt found no end of, so the next one searches
    /// only the bytes that came since.
    quiet: Option<Quiet>,
}

/// A line with no end yet: where it starts, and how far it holds no line
/// end.
#[derive(Debug, Clone, Copy)]
struct Quiet {
    start: usize,
    to: usize,
}

#[derive(Debug, Clone, Copy)]
enum Open {
    /// This many elements are still to come.
    Left(usize),
    /// An attribute, with this many keys, values and the value they
    /// describe still to come.
    Attr(usize),
    /// A push, none of whose elements has come yet: its first must be a
    /// string.
    Push(usize),
    /// A streamed aggregate and how many elements it has had, keys and
    /// values each counting one.
    Streamed { pairs: bool, seen: usize },
    /// A streamed string and how many bytes it has had.
    Chunks(usize),
}

// The grammar emits borrowed fields. Scanning discards them; parsing owns them.
#[derive(Clone, Copy, PartialEq)]
enum Mode {
    Value,
    Resp2,
    Command,
}

enum Event<'a> {
    Scalar(Value),
    Bytes(u8, &'a [u8]),
    Start(u8, usize),
    Chunk(&'a [u8]),
    Inline(&'a [u8]),
    End,
}

impl Scan {
    /// Complete one child without closing its parent. The next event closes it.
    #[inline]
    fn ended(&mut self, pos: usize) {
        self.pos = pos;
        if let Some(slot) = self.open.last_mut() {
            *slot = match *slot {
                Open::Left(n) | Open::Push(n) => Open::Left(n.saturating_sub(1)),
                Open::Attr(n) => Open::Attr(n.saturating_sub(1)),
                Open::Streamed { pairs, seen } => Open::Streamed {
                    pairs,
                    seen: seen.saturating_add(1),
                },
                Open::Chunks(n) => Open::Chunks(n),
            };
        }
    }

    /// Whether the value about to start is at the top level, perhaps
    /// after attributes, where a push may be.
    #[inline]
    fn top(&self) -> bool {
        self.open.iter().all(|o| matches!(o, Open::Attr(1)))
    }

    /// Whether the line from `start`, which the last attempt found no end
    /// of, still has none and is not too long: then the same attempt
    /// would need one more byte again. Only the new bytes are searched.
    fn line_waits(&mut self, b: &[u8], start: usize, max: usize) -> bool {
        let Some(q) = self.quiet else { return false };
        if q.start != start || q.to > b.len() || b.len() - start > max {
            return false;
        }
        if b[q.to..].iter().any(|&c| c == b'\r' || c == b'\n') {
            self.quiet = None;
            return false;
        }
        self.quiet = Some(Quiet { to: b.len(), ..q });
        true
    }

    /// After an attempt that needs `need` bytes: if that is one more, and
    /// the line from `start` holds no CR or LF, the line is what has no
    /// end yet, since every element's first line starts one byte after
    /// it, and every later line follows a line end.
    fn note_line(&mut self, b: &[u8], start: usize, need: usize, max: usize) {
        if need == b.len().saturating_add(1)
            && start < b.len()
            && b.len() - start <= max
            && !b[start..].iter().any(|&c| c == b'\r' || c == b'\n')
        {
            self.quiet = Some(Quiet { start, to: b.len() });
        }
    }
}

/// Resume the same reader used by exact parsing, without owning its fields.
fn scan(s: &mut Scan, b: &[u8], lim: &Limits, mode: Mode) -> Option<usize> {
    if mode == Mode::Command && b.first() != Some(&marker::ARRAY) {
        return scan_inline(s, b, lim);
    }
    loop {
        let start = s.pos.saturating_add(1);
        if s.line_waits(b, start, lim.line) {
            return Some(b.len().saturating_add(1));
        }
        match read_event(s, b, lim, mode) {
            Ok(_) if s.open.is_empty() => return None,
            Ok(_) => {}
            Err(Fail::Bad(_)) => return None,
            Err(Fail::Need(n)) => {
                s.note_line(b, start, n, lim.line);
                return Some(n);
            }
        }
    }
}

/// Read one grammar event. Only complete events advance the reader.
fn read_event<'a>(s: &mut Scan, b: &'a [u8], lim: &Limits, mode: Mode) -> Result<Event<'a>, Fail> {
    let pos = s.pos;
    match s.open.last().copied() {
        Some(Open::Left(0) | Open::Attr(0)) => {
            s.open.pop();
            s.ended(pos);
            return Ok(Event::End);
        }
        Some(Open::Chunks(len)) => {
            match b.get(pos) {
                None => return Err(Fail::Need(pos.saturating_add(1))),
                Some(&marker::CHUNK) => {}
                Some(_) => return Err(Error::ValueSyntax(marker::BULK).into()),
            }
            let (l, e) = line(b, pos + 1, lim)?;
            let n = digits(l).ok_or(Error::BadLength)?;
            if n == 0 {
                s.open.pop();
                s.ended(e);
                return Ok(Event::End);
            }
            if n > lim.bulk.saturating_sub(len) {
                return Err(Error::BulkTooLong.into());
            }
            let (d, e) = data(b, e, n, lim)?;
            *s.open.last_mut().unwrap() = Open::Chunks(len + n);
            s.pos = e;
            return Ok(Event::Chunk(d));
        }
        Some(Open::Streamed { pairs, seen }) if !pairs || seen % 2 == 0 => {
            if let Some(e) = stream_end(b, pos, lim)? {
                s.open.pop();
                s.ended(e);
                return Ok(Event::End);
            }
            if (if pairs { seen / 2 } else { seen }) >= lim.elements {
                return Err(Error::TooManyElements.into());
            }
        }
        _ => {}
    }
    let Some(&t) = b.get(pos) else {
        return Err(Fail::Need(pos.saturating_add(1)));
    };
    if mode == Mode::Command {
        if pos == 0 {
            if t != marker::ARRAY {
                let (text, e) = inline_text(b, lim)?;
                s.ended(e);
                return Ok(Event::Inline(text));
            }
            let (l, e) = line(b, 1, lim)?;
            let n = redis_ll(l).ok_or(Error::TooManyElements)?;
            let n = usize::try_from(n).unwrap_or(0);
            if n > lim.elements {
                return Err(Error::TooManyElements.into());
            }
            s.open.push(Open::Left(n));
            s.pos = e;
            return Ok(Event::Start(t, n));
        }
        if t != marker::BULK {
            return Err(Error::ExpectedBulk(t).into());
        }
        let (l, e) = line(b, pos + 1, lim)?;
        let n = bulk_len(l).ok_or(Error::BulkTooLong)?;
        let (d, e) = data(b, e, n, lim)?;
        s.ended(e);
        return Ok(Event::Bytes(t, d));
    }
    if mode == Mode::Resp2
        && !matches!(
            t,
            marker::SIMPLE | marker::ERROR | marker::INTEGER | marker::BULK | marker::ARRAY
        )
    {
        return Err(Error::UnknownType(t).into());
    }
    let push_first = matches!(s.open.last(), Some(Open::Push(_)));
    if push_first && !is_string_marker(t) {
        return Err(Error::ValueSyntax(marker::PUSH).into());
    }
    let p = pos + 1;
    let (event, end) = match t {
        marker::SIMPLE | marker::ERROR | marker::BIG_NUMBER => {
            let (l, e) = line(b, p, lim)?;
            if t == marker::BIG_NUMBER && !big_ok(l) {
                return Err(Error::ValueSyntax(t).into());
            }
            (Event::Bytes(t, l), e)
        }
        marker::INTEGER => {
            let (l, e) = line(b, p, lim)?;
            (
                Event::Scalar(Value::Integer(int(l).ok_or(Error::ValueSyntax(t))?)),
                e,
            )
        }
        marker::NULL => {
            let (l, e) = line(b, p, lim)?;
            if !l.is_empty() {
                return Err(Error::ValueSyntax(t).into());
            }
            (Event::Scalar(Value::Null), e)
        }
        marker::BOOLEAN => {
            let (l, e) = line(b, p, lim)?;
            let v = match l {
                b"t" => true,
                b"f" => false,
                _ => return Err(Error::ValueSyntax(t).into()),
            };
            (Event::Scalar(Value::Boolean(v)), e)
        }
        marker::DOUBLE => {
            let (l, e) = line(b, p, lim)?;
            (
                Event::Scalar(Value::Double(double(l).ok_or(Error::ValueSyntax(t))?)),
                e,
            )
        }
        marker::BULK | marker::BULK_ERROR | marker::VERBATIM => {
            let (l, e) = line(b, p, lim)?;
            match length(l)? {
                Len::Null if t == marker::BULK => (Event::Scalar(Value::Null), e),
                Len::Streamed if t == marker::BULK && mode != Mode::Resp2 => {
                    s.open.push(Open::Chunks(0));
                    s.pos = e;
                    return Ok(Event::Start(t, 0));
                }
                Len::N(n) => {
                    let (d, e) = data(b, e, n, lim)?;
                    if t == marker::VERBATIM && (d.len() < 4 || d[3] != b':') {
                        return Err(Error::ValueSyntax(t).into());
                    }
                    (Event::Bytes(t, d), e)
                }
                _ => return Err(Error::BadLength.into()),
            }
        }
        marker::ARRAY | marker::SET | marker::PUSH | marker::MAP | marker::ATTRIBUTE => {
            let (l, e) = line(b, p, lim)?;
            let len = length(l)?;
            if mode == Mode::Resp2 && matches!(len, Len::Streamed) {
                return Err(Error::BadLength.into());
            }
            if matches!(len, Len::Null) && matches!(t, marker::ARRAY | marker::SET | marker::PUSH) {
                if t != marker::ARRAY {
                    return Err(Error::BadLength.into());
                }
                s.ended(e);
                return Ok(Event::Scalar(Value::NullArray));
            }
            if t == marker::PUSH && (!s.top() || matches!(len, Len::N(0))) {
                return Err(Error::ValueSyntax(t).into());
            }
            if s.open.len() >= depth_limit(lim) {
                return Err(Error::TooDeep.into());
            }
            let pairs = matches!(t, marker::MAP | marker::ATTRIBUTE);
            let (open, count) = match len {
                Len::N(n) if n > lim.elements => return Err(Error::TooManyElements.into()),
                Len::N(n) if t == marker::ATTRIBUTE => {
                    (Open::Attr(n.saturating_mul(2).saturating_add(1)), n)
                }
                Len::N(n) if pairs => (Open::Left(n.saturating_mul(2)), n),
                Len::N(n) if t == marker::PUSH => (Open::Push(n), n),
                Len::N(n) => (Open::Left(n), n),
                Len::Streamed if t != marker::PUSH && t != marker::ATTRIBUTE => {
                    (Open::Streamed { pairs, seen: 0 }, 0)
                }
                _ => return Err(Error::BadLength.into()),
            };
            s.open.push(open);
            s.pos = e;
            return Ok(Event::Start(t, count));
        }
        _ => return Err(Error::UnknownType(t).into()),
    };
    if push_first && matches!(event, Event::Scalar(Value::Null)) {
        return Err(Error::ValueSyntax(marker::PUSH).into());
    }
    s.ended(end);
    Ok(event)
}

/// Goes on checking an inline command, as [`inline_text`] reads it, searching
/// only the bytes that came since the last attempt for the line's end.
fn scan_inline(s: &mut Scan, b: &[u8], lim: &Limits) -> Option<usize> {
    if let Some(q) = s.quiet
        && q.start == 0
        && q.to <= b.len()
        && b.len() <= lim.line
        && !b[q.to..].iter().any(|&c| c == b'\n' || c == 0)
    {
        s.quiet = Some(Quiet {
            start: 0,
            to: b.len(),
        });
        return Some(b.len().saturating_add(1));
    }
    match inline_text(b, lim) {
        Err(Fail::Need(n)) => {
            // Needing more, a line no longer than the limit holds no LF
            // and no NUL.
            if b.len() <= lim.line {
                s.quiet = Some(Quiet {
                    start: 0,
                    to: b.len(),
                });
            }
            Some(n)
        }
        _ => None,
    }
}

/// The bytes a value or command may take: no more than
/// [`Limits::frame`]. The readers see only these, so what they
/// find does not depend on how many bytes past the limit have come, and
/// exact parsing agrees with a stream receiving chunks.
fn frame<'a>(b: &'a [u8], lim: &Limits) -> &'a [u8] {
    &b[..b.len().min(lim.frame)]
}

/// Holds a whole value or command to [`Limits::frame`]. A reader
/// that needs bytes past it has found a frame too large.
fn bounded<T>(r: Step<T>, lim: &Limits) -> Step<T> {
    match r {
        Ok((_, end)) if end > lim.frame => Err(Fail::Bad(Error::FrameTooLarge)),
        Err(Fail::Need(n)) if n > lim.frame => Err(Fail::Bad(Error::FrameTooLarge)),
        r => r,
    }
}

fn value_top(b: &[u8], lim: &Limits) -> Step<Value> {
    bounded(read_value(frame(b, lim), lim, Mode::Value), lim)
}

fn command_top(b: &[u8], lim: &Limits) -> Step<Command> {
    bounded(read_command(frame(b, lim), lim), lim)
}

/// The line starting at `pos`, ended by CR LF, and where the next one
/// starts.
fn line<'a>(b: &'a [u8], pos: usize, lim: &Limits) -> Step<&'a [u8]> {
    let rest = b.get(pos..).unwrap_or(&[]);
    let window = &rest[..rest.len().min(lim.line.saturating_add(1))];
    match window.iter().position(|&c| c == b'\r' || c == b'\n') {
        Some(i) => {
            if window[i] == b'\n' {
                return Err(Error::BadLineEnd.into());
            }
            match rest.get(i + 1) {
                None => Err(Fail::Need(pos.saturating_add(i).saturating_add(2))),
                Some(b'\n') => Ok((&rest[..i], pos + i + 2)),
                Some(_) => Err(Error::BadLineEnd.into()),
            }
        }
        None if window.len() > lim.line => Err(Error::LineTooLong.into()),
        None => Err(Fail::Need(b.len().saturating_add(1))),
    }
}

/// `n` bytes of data from `pos`, then CR LF.
fn data<'a>(b: &'a [u8], pos: usize, n: usize, lim: &Limits) -> Step<&'a [u8]> {
    if n > lim.bulk {
        return Err(Error::BulkTooLong.into());
    }
    let end = pos.checked_add(n).ok_or(Error::BulkTooLong)?;
    let fin = end.checked_add(2).ok_or(Error::BulkTooLong)?;
    if b.len() < fin {
        return Err(Fail::Need(fin));
    }
    if &b[end..fin] != b"\r\n" {
        return Err(Error::MissingCrlf.into());
    }
    Ok((&b[pos..end], fin))
}

enum Len {
    Null,
    Streamed,
    N(usize),
}

fn length(l: &[u8]) -> Result<Len, Error> {
    match l {
        b"-1" => Ok(Len::Null),
        b"?" => Ok(Len::Streamed),
        _ => digits(l).map(Len::N).ok_or(Error::BadLength),
    }
}

/// An unsigned decimal number, at least one digit.
fn digits(l: &[u8]) -> Option<usize> {
    codec::ascii::decimal(l, usize::MAX, usize::MAX as u64).map(|n| n as usize)
}

/// A number as Redis's `string2ll` reads a command's count or an
/// argument's length: `0`, or an optional `-` and digits that do not
/// start with 0, in 64 bits.
fn redis_ll(l: &[u8]) -> Option<i64> {
    if l == b"0" {
        return Some(0);
    }
    let ds = l.strip_prefix(b"-").unwrap_or(l);
    if !matches!(ds.first(), Some(b'1'..=b'9')) {
        return None;
    }
    int(l)
}

/// An argument's length in a command array, as Redis reads it.
fn bulk_len(l: &[u8]) -> Option<usize> {
    redis_ll(l).and_then(|n| usize::try_from(n).ok())
}

/// Whether a value with this marker can be a string: a simple, bulk or
/// verbatim string, as a push's first element must be.
fn is_string_marker(t: u8) -> bool {
    matches!(t, marker::SIMPLE | marker::BULK | marker::VERBATIM)
}

/// A signed decimal 64-bit integer, with an optional `+` or `-`.
fn int(l: &[u8]) -> Option<i64> {
    let (neg, ds) = match l.split_first()? {
        (b'-', r) => (true, r),
        (b'+', r) => (false, r),
        _ => (false, l),
    };
    if ds.is_empty() {
        return None;
    }
    ds.iter().try_fold(0i64, |n, &c| {
        if !c.is_ascii_digit() {
            return None;
        }
        let d = i64::from(c - b'0');
        let n = n.checked_mul(10)?;
        if neg {
            n.checked_sub(d)
        } else {
            n.checked_add(d)
        }
    })
}

/// How many ASCII digits `l` starts with.
fn leading_digits(l: &[u8]) -> usize {
    l.iter().take_while(|c| c.is_ascii_digit()).count()
}

/// A double, in the grammar the RESP3 specification gives:
/// `[+|-]digits[.digits][(e|E)[+|-]digits]`, or `inf`, `-inf` or `nan`.
/// It also reads the NaN forms the specification asks clients to read
/// from Redis before 7.2, which printed NaN as its C library did: a sign,
/// `nan` in any case, and a sequence in parentheses, as in `-nan` or
/// `nan(ind)`.
fn double(l: &[u8]) -> Option<f64> {
    match l {
        b"inf" | b"+inf" => return Some(f64::INFINITY),
        b"-inf" => return Some(f64::NEG_INFINITY),
        _ if legacy_nan(l) => return Some(f64::NAN),
        _ => {}
    }
    let mut i = usize::from(matches!(l.first(), Some(b'+' | b'-')));
    let n = leading_digits(&l[i..]);
    if n == 0 {
        return None;
    }
    i += n;
    if l.get(i) == Some(&b'.') {
        let n = leading_digits(&l[i + 1..]);
        if n == 0 {
            return None;
        }
        i += 1 + n;
    }
    if matches!(l.get(i), Some(b'e' | b'E')) {
        i += 1;
        if matches!(l.get(i), Some(b'+' | b'-')) {
            i += 1;
        }
        let n = leading_digits(l.get(i..).unwrap_or(&[]));
        if n == 0 {
            return None;
        }
        i += n;
    }
    if i != l.len() {
        return None;
    }
    core::str::from_utf8(l).ok()?.parse().ok()
}

/// Whether `l` is NaN as C's `printf` writes it: an optional sign, `nan`
/// in any case, then an optional sequence of letters, digits and
/// underscores in parentheses.
fn legacy_nan(l: &[u8]) -> bool {
    let l = match l.first() {
        Some(b'+' | b'-') => &l[1..],
        _ => l,
    };
    let Some((nan, rest)) = l.split_at_checked(3) else {
        return false;
    };
    if !nan.eq_ignore_ascii_case(b"nan") {
        return false;
    }
    match rest {
        [] => true,
        [b'(', seq @ .., b')'] => seq.iter().all(|&c| c.is_ascii_alphanumeric() || c == b'_'),
        _ => false,
    }
}

/// Whether `l` is a big number: an optional sign, then digits.
fn big_ok(l: &[u8]) -> bool {
    let ds = match l.first() {
        Some(b'+' | b'-') => &l[1..],
        _ => l,
    };
    !ds.is_empty() && ds.iter().all(u8::is_ascii_digit)
}

/// Own the fields of a complete frame. The grammar stays in `read_event`.
fn read_value(b: &[u8], lim: &Limits, mode: Mode) -> Step<Value> {
    let mut s = Scan::default();
    let event = read_event(&mut s, b, lim, mode)?;
    let value = own_value(event, &mut s, b, lim, mode)?;
    Ok((value, s.pos))
}

fn own_value(
    event: Event<'_>,
    s: &mut Scan,
    b: &[u8],
    lim: &Limits,
    mode: Mode,
) -> Result<Value, Fail> {
    Ok(match event {
        Event::Scalar(value) => value,
        Event::Bytes(t, d) => match t {
            marker::SIMPLE => Value::Simple(d.to_vec()),
            marker::ERROR => Value::Error(d.to_vec()),
            marker::BULK => Value::Bulk(d.to_vec()),
            marker::BULK_ERROR => Value::BulkError(d.to_vec()),
            marker::BIG_NUMBER => Value::BigNumber(core::str::from_utf8(d).unwrap().to_owned()),
            marker::VERBATIM => Value::Verbatim {
                format: [d[0], d[1], d[2]],
                text: d[4..].to_vec(),
            },
            _ => unreachable!(),
        },
        Event::Start(marker::BULK, _) => {
            let mut out = Vec::new();
            loop {
                match read_event(s, b, lim, mode)? {
                    Event::Chunk(d) => out.extend_from_slice(d),
                    Event::End => break,
                    _ => unreachable!(),
                }
            }
            Value::Bulk(out)
        }
        Event::Start(t, n) if matches!(t, marker::MAP | marker::ATTRIBUTE) => {
            let mut entries = Vec::with_capacity(capacity(b, s.pos, n, 6));
            loop {
                let event = read_event(s, b, lim, mode)?;
                if matches!(event, Event::End) {
                    return Ok(Value::Map(entries));
                }
                let key = own_value(event, s, b, lim, mode)?;
                if t == marker::ATTRIBUTE && entries.len() == n {
                    assert!(matches!(read_event(s, b, lim, mode)?, Event::End));
                    return Ok(Value::Attribute {
                        attributes: entries,
                        value: Box::new(key),
                    });
                }
                let event = read_event(s, b, lim, mode)?;
                let value = own_value(event, s, b, lim, mode)?;
                entries.push((key, value));
            }
        }
        Event::Start(t, n) => {
            let mut items = Vec::with_capacity(capacity(b, s.pos, n, 3));
            loop {
                let event = read_event(s, b, lim, mode)?;
                if matches!(event, Event::End) {
                    break;
                }
                items.push(own_value(event, s, b, lim, mode)?);
            }
            match t {
                marker::ARRAY => Value::Array(items),
                marker::SET => Value::Set(items),
                marker::PUSH => Value::Push(items),
                _ => unreachable!(),
            }
        }
        _ => unreachable!(),
    })
}

fn read_command(b: &[u8], lim: &Limits) -> Step<Command> {
    let mut s = Scan::default();
    let event = read_event(&mut s, b, lim, Mode::Command)?;
    let args = match event {
        Event::Inline(text) => {
            let args = split_args(text)?;
            if args.len() > lim.elements {
                return Err(Error::TooManyElements.into());
            }
            if args.iter().any(|a| a.len() > lim.bulk) {
                return Err(Error::BulkTooLong.into());
            }
            args
        }
        Event::Start(_, n) => {
            let mut args = Vec::with_capacity(capacity(b, s.pos, n, 6));
            loop {
                match read_event(&mut s, b, lim, Mode::Command)? {
                    Event::Bytes(_, d) => args.push(d.to_vec()),
                    Event::End => break,
                    _ => unreachable!(),
                }
            }
            args
        }
        _ => unreachable!(),
    };
    Ok((Command { args }, s.pos))
}

/// A capacity for `n` items of at least `min` bytes each, no more than
/// the bytes left could hold, nor [`PREALLOC`]. Nested aggregates share
/// the bytes left, so each reserves little and grows as its elements
/// come.
fn capacity(b: &[u8], pos: usize, n: usize, min: usize) -> usize {
    n.min(b.len().saturating_sub(pos) / min).min(PREALLOC)
}

/// How deep the readers let aggregates nest under `lim`.
fn depth_limit(lim: &Limits) -> usize {
    lim.depth.min(DEPTH_CEILING)
}

/// Whether a streamed aggregate ends at `pos`, and where the next value
/// starts if so.
fn stream_end(b: &[u8], pos: usize, lim: &Limits) -> Result<Option<usize>, Fail> {
    match b.get(pos) {
        None => Err(Fail::Need(pos.saturating_add(1))),
        Some(&marker::END) => {
            let (l, e) = line(b, pos + 1, lim)?;
            if !l.is_empty() {
                return Err(Error::ValueSyntax(marker::END).into());
            }
            Ok(Some(e))
        }
        Some(_) => Ok(None),
    }
}

fn inline_text<'a>(b: &'a [u8], lim: &Limits) -> Step<&'a [u8]> {
    // The text may be line bytes, then CR LF.
    let window = &b[..b.len().min(lim.line.saturating_add(2))];
    // The line ends at its LF. A NUL before it is a protocol error.
    let end = window.iter().position(|&c| c == b'\n' || c == 0);
    let Some(i) = end else {
        // Without an LF, the bytes past the longest text can only be a CR,
        // and only before a LF that can still come.
        let over = window.len().saturating_sub(lim.line);
        if over > 1 || (over == 1 && window.last() != Some(&b'\r')) {
            return Err(Error::LineTooLong.into());
        }
        return Err(Fail::Need(b.len().saturating_add(1)));
    };
    if window[i] == 0 {
        // Past the longest text only a CR and its LF may come.
        if i >= lim.line {
            return Err(Error::LineTooLong.into());
        }
        return Err(Error::InlineNul.into());
    }
    let text = b[..i].strip_suffix(b"\r").unwrap_or(&b[..i]);
    if text.len() > lim.line {
        return Err(Error::LineTooLong.into());
    }
    Ok((text, i + 1))
}

/// Whether `c` is a space as C's `isspace` says.
fn is_space(c: u8) -> bool {
    matches!(c, b' ' | b'\t' | b'\n' | b'\r' | 0x0b | 0x0c)
}

/// Splits an inline command's line into arguments, as Redis's
/// `sdssplitargs` does. The line holds no NUL: [`inline_text`] refuses
/// one.
fn split_args(text: &[u8]) -> Result<Vec<Vec<u8>>, Error> {
    let after_quote_ok = |i: usize| text.get(i + 1).is_none_or(|&c| is_space(c));
    let mut args = Vec::new();
    let mut i = 0;
    loop {
        while i < text.len() && is_space(text[i]) {
            i += 1;
        }
        if i == text.len() {
            return Ok(args);
        }
        let mut arg = Vec::new();
        let (mut double, mut single) = (false, false);
        loop {
            let c = text.get(i).copied();
            if double {
                match c {
                    None => return Err(Error::UnbalancedQuotes),
                    Some(b'\\') if text.get(i + 1) == Some(&b'x') => {
                        if let (Some(h), Some(l)) = (
                            text.get(i + 2).copied().and_then(hex_value),
                            text.get(i + 3).copied().and_then(hex_value),
                        ) {
                            arg.push(h << 4 | l);
                            i += 4;
                        } else {
                            arg.push(b'x');
                            i += 2;
                        }
                    }
                    Some(b'\\') if i + 1 < text.len() => {
                        arg.push(match text[i + 1] {
                            b'n' => b'\n',
                            b'r' => b'\r',
                            b't' => b'\t',
                            b'b' => 0x08,
                            b'a' => 0x07,
                            o => o,
                        });
                        i += 2;
                    }
                    Some(b'"') => {
                        if !after_quote_ok(i) {
                            return Err(Error::UnbalancedQuotes);
                        }
                        i += 1;
                        break;
                    }
                    Some(o) => {
                        arg.push(o);
                        i += 1;
                    }
                }
            } else if single {
                match c {
                    None => return Err(Error::UnbalancedQuotes),
                    Some(b'\\') if text.get(i + 1) == Some(&b'\'') => {
                        arg.push(b'\'');
                        i += 2;
                    }
                    Some(b'\'') => {
                        if !after_quote_ok(i) {
                            return Err(Error::UnbalancedQuotes);
                        }
                        i += 1;
                        break;
                    }
                    Some(o) => {
                        arg.push(o);
                        i += 1;
                    }
                }
            } else {
                match c {
                    None | Some(b' ' | b'\n' | b'\r' | b'\t') => break,
                    Some(b'"') => double = true,
                    Some(b'\'') => single = true,
                    Some(o) => arg.push(o),
                }
                i += 1;
            }
        }
        args.push(arg);
    }
}

fn exact<T>(parsed: Step<T>, len: usize) -> Result<T, Error> {
    match parsed {
        Ok((item, used)) if used == len => Ok(item),
        Ok(_) => Err(Error::Trailing),
        Err(Fail::Need(_)) => Err(Error::Incomplete),
        Err(Fail::Bad(error)) => Err(error),
    }
}

// A streamed aggregate spends seven bytes on its header and terminator.
// A fixed count needs more only at five digits. Other parsed fields shrink
// or keep their length, except doubles written without an exponent.
fn parsed_may_expand(value: &Value) -> bool {
    match value {
        Value::Double(_) => true,
        Value::Array(items) | Value::Set(items) | Value::Push(items) => {
            items.len() >= 10_000 || items.iter().any(parsed_may_expand)
        }
        Value::Map(entries)
        | Value::Attribute {
            attributes: entries,
            ..
        } => {
            entries.len() >= 10_000
                || entries
                    .iter()
                    .any(|(key, value)| parsed_may_expand(key) || parsed_may_expand(value))
                || matches!(value, Value::Attribute { value, .. } if parsed_may_expand(value))
        }
        _ => false,
    }
}

impl Wire for Value {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads one complete RESP2 or RESP3 value under [`Limits::DEFAULT`].
    /// Streamed strings and aggregates become their plain forms. Refuses
    /// malformed, incomplete, oversized, or trailing input and values whose
    /// strict encoding would exceed the default limits. Exponential doubles
    /// can expand when written.
    fn parse(bytes: &[u8]) -> Result<Self, Error> {
        let value = exact(value_top(bytes, &Limits::DEFAULT), bytes.len())?;
        // Scalar encodings fit the frame limit. Aggregates can expand when
        // doubles use decimal notation or streamed counts gain digits.
        if matches!(
            value,
            Value::Array(_)
                | Value::Set(_)
                | Value::Push(_)
                | Value::Map(_)
                | Value::Attribute { .. }
        ) && parsed_may_expand(&value)
        {
            value
                .write(&mut Vec::new())
                .map_err(|_| Error::FrameTooLarge)?;
        }
        Ok(value)
    }

    /// Appends a strict encoding under [`Limits::DEFAULT`].
    /// Uses RESP3 types and preserves [`Value::NullArray`] as RESP2 `*-1`.
    /// NaN is written as `nan`; its sign and payload are not wire fields.
    /// Refuses invalid fields, pushes outside the top level or without a
    /// first string, and values exceeding size, count, or nesting limits.
    /// An error leaves `out` unchanged.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        transactional(out, |out, limit| strict_value(out, self, 0, true, limit))
    }
}

impl Wire for Resp2 {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads one complete RESP2 value under [`Limits::DEFAULT`].
    /// Refuses RESP3 markers and streamed forms, including inside arrays,
    /// and malformed, incomplete, oversized, or trailing input.
    fn parse(bytes: &[u8]) -> Result<Self, Error> {
        let limits = &Limits::DEFAULT;
        exact(
            bounded(
                read_value(frame(bytes, limits), limits, Mode::Resp2),
                limits,
            ),
            bytes.len(),
        )
        .map(Self)
    }

    /// Appends one strict RESP2 value, with null written as `$-1`.
    /// Refuses Boolean, Double, BigNumber, BulkError, Verbatim, Map, Set,
    /// Push, and Attribute variants at any depth. Also refuses CR or LF
    /// in simple strings or errors and size, count, or nesting violations.
    /// An error leaves `out` unchanged.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        transactional(out, |out, limit| strict_resp2(out, &self.0, 0, limit))
    }
}

fn strict_resp2(out: &mut Vec<u8>, value: &Value, depth: usize, limit: usize) -> Result<(), Error> {
    match value {
        Value::Null => strict_bytes(out, b"$-1\r\n", limit),
        Value::Array(items) => {
            strict_header(out, marker::ARRAY, items.len(), depth, limit)?;
            for item in items {
                strict_resp2(out, item, depth + 1, limit)?;
            }
            Ok(())
        }
        Value::Simple(_)
        | Value::Error(_)
        | Value::Integer(_)
        | Value::Bulk(_)
        | Value::NullArray => strict_value(out, value, depth, false, limit),
        Value::Boolean(_)
        | Value::Double(_)
        | Value::BigNumber(_)
        | Value::BulkError(_)
        | Value::Verbatim { .. }
        | Value::Map(_)
        | Value::Set(_)
        | Value::Push(_)
        | Value::Attribute { .. } => Err(Error::Unwritable),
    }
}

impl Wire for Command {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads one complete command under [`Limits::DEFAULT`], as Redis does.
    /// An initial `*` selects an array of bulk strings. Otherwise, a line
    /// ending with LF or CRLF is split at spaces. Double quotes allow
    /// `\n`, `\r`, `\t`, `\b`, `\a`, `\xHH`, and a backslash before any
    /// other byte. Single quotes allow `\'`. A literal NUL in the line is
    /// refused; `\x00` in double quotes is an argument's NUL byte.
    /// Array counts and bulk lengths allow no `+`, leading zero, or `-0`.
    /// Blank lines and arrays with zero or negative counts have no arguments.
    /// Refuses malformed, incomplete, oversized, or trailing input and
    /// commands exceeding the default limits.
    fn parse(bytes: &[u8]) -> Result<Self, Error> {
        // Inline input is capped at MAX_LINE_LEN; its bulk encoding fits
        // MAX_FRAME_LEN. Array arguments already have their wire lengths.
        exact(command_top(bytes, &Limits::DEFAULT), bytes.len())
    }

    /// Appends an array of bulk strings under [`Limits::DEFAULT`].
    /// Refuses oversized arguments, argument counts, or total frame sizes.
    /// An error leaves `out` unchanged.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        transactional(out, |out, limit| {
            strict_header(out, marker::ARRAY, self.args.len(), 0, limit)?;
            for arg in &self.args {
                strict_bulk(out, marker::BULK, &[], arg, limit)?;
            }
            Ok(())
        })
    }
}

fn transactional(
    out: &mut Vec<u8>,
    write: impl FnOnce(&mut Vec<u8>, usize) -> Result<(), Error>,
) -> Result<(), Error> {
    let start = out.len();
    let limit = start.checked_add(MAX_FRAME_LEN).ok_or(Error::Unwritable)?;
    write(out, limit).inspect_err(|_| out.truncate(start))
}

fn strict_bytes(out: &mut Vec<u8>, bytes: &[u8], limit: usize) -> Result<(), Error> {
    if out.len().checked_add(bytes.len()).is_none_or(|n| n > limit) {
        return Err(Error::Unwritable);
    }
    out.extend_from_slice(bytes);
    Ok(())
}

fn strict_line(out: &mut Vec<u8>, marker: u8, text: &[u8], limit: usize) -> Result<(), Error> {
    if text.len() > MAX_LINE_LEN || text.iter().any(|b| matches!(b, b'\r' | b'\n')) {
        return Err(Error::Unwritable);
    }
    strict_bytes(out, &[marker], limit)?;
    strict_bytes(out, text, limit)?;
    strict_bytes(out, b"\r\n", limit)
}

fn strict_bulk(
    out: &mut Vec<u8>,
    marker: u8,
    prefix: &[u8],
    bytes: &[u8],
    limit: usize,
) -> Result<(), Error> {
    let len = prefix
        .len()
        .checked_add(bytes.len())
        .filter(|&n| n <= MAX_BULK_LEN)
        .ok_or(Error::Unwritable)?;
    strict_line(out, marker, len.to_string().as_bytes(), limit)?;
    strict_bytes(out, prefix, limit)?;
    strict_bytes(out, bytes, limit)?;
    strict_bytes(out, b"\r\n", limit)
}

fn strict_header(
    out: &mut Vec<u8>,
    marker: u8,
    count: usize,
    depth: usize,
    limit: usize,
) -> Result<(), Error> {
    if count > MAX_ELEMENTS || depth >= MAX_DEPTH {
        return Err(Error::Unwritable);
    }
    strict_line(out, marker, count.to_string().as_bytes(), limit)
}

// Recursion stops at MAX_DEPTH before inspecting deeper children.
fn strict_value(
    out: &mut Vec<u8>,
    value: &Value,
    depth: usize,
    top: bool,
    limit: usize,
) -> Result<(), Error> {
    match value {
        Value::Simple(bytes) => strict_line(out, marker::SIMPLE, bytes, limit),
        Value::Error(bytes) => strict_line(out, marker::ERROR, bytes, limit),
        Value::Integer(n) => strict_line(out, marker::INTEGER, n.to_string().as_bytes(), limit),
        Value::Bulk(bytes) => strict_bulk(out, marker::BULK, &[], bytes, limit),
        Value::Null => strict_bytes(out, b"_\r\n", limit),
        Value::NullArray => strict_bytes(out, b"*-1\r\n", limit),
        Value::Boolean(b) => strict_bytes(out, if *b { b"#t\r\n" } else { b"#f\r\n" }, limit),
        Value::Double(n) => strict_line(out, marker::DOUBLE, fmt_double(*n).as_bytes(), limit),
        Value::BigNumber(text) => {
            if text.len() > MAX_LINE_LEN || !big_ok(text.as_bytes()) {
                return Err(Error::Unwritable);
            }
            strict_line(out, marker::BIG_NUMBER, text.as_bytes(), limit)
        }
        Value::BulkError(bytes) => strict_bulk(out, marker::BULK_ERROR, &[], bytes, limit),
        Value::Verbatim { format, text } => {
            let &[a, b, c] = format;
            let prefix = [a, b, c, b':'];
            strict_bulk(out, marker::VERBATIM, &prefix, text, limit)
        }
        Value::Array(items) | Value::Set(items) | Value::Push(items) => {
            let marker = match value {
                Value::Array(_) => marker::ARRAY,
                Value::Set(_) => marker::SET,
                _ => {
                    if !top || items.first().and_then(Value::as_bytes).is_none() {
                        return Err(Error::Unwritable);
                    }
                    marker::PUSH
                }
            };
            strict_header(out, marker, items.len(), depth, limit)?;
            for item in items {
                strict_value(out, item, depth + 1, false, limit)?;
            }
            Ok(())
        }
        Value::Map(entries)
        | Value::Attribute {
            attributes: entries,
            ..
        } => {
            let marker = if matches!(value, Value::Map(_)) {
                marker::MAP
            } else {
                marker::ATTRIBUTE
            };
            strict_header(out, marker, entries.len(), depth, limit)?;
            for (key, value) in entries {
                strict_value(out, key, depth + 1, false, limit)?;
                strict_value(out, value, depth + 1, false, limit)?;
            }
            if let Value::Attribute { value, .. } = value {
                strict_value(out, value, depth + 1, top, limit)?;
            }
            Ok(())
        }
    }
}

/// A double as RESP3 writes it. Rust prints the shortest digits that read
/// back to the same number, and never an exponent.
fn fmt_double(f: f64) -> String {
    if f.is_nan() {
        "nan".to_string()
    } else if f.is_infinite() {
        if f > 0.0 { "inf" } else { "-inf" }.to_string()
    } else {
        format!("{f}")
    }
}

/// Checks shared by this module's tests and its fuzz target.
#[cfg(any(test, fuzzing))]
#[doc(hidden)]
pub mod harness {
    use super::Value;

    /// Compares every field, treating NaN values as equal.
    pub fn wire_same(a: &Value, b: &Value) -> bool {
        let all = |x: &[Value], y: &[Value]| {
            x.len() == y.len() && x.iter().zip(y).all(|(x, y)| wire_same(x, y))
        };
        let pairs = |x: &[(Value, Value)], y: &[(Value, Value)]| {
            x.len() == y.len()
                && x.iter()
                    .zip(y)
                    .all(|((a, b), (c, d))| wire_same(a, c) && wire_same(b, d))
        };
        match (a, b) {
            (Value::Double(x), Value::Double(y)) => x == y || (x.is_nan() && y.is_nan()),
            (Value::Array(x), Value::Array(y))
            | (Value::Set(x), Value::Set(y))
            | (Value::Push(x), Value::Push(y)) => all(x, y),
            (Value::Map(x), Value::Map(y)) => pairs(x, y),
            (
                Value::Attribute {
                    attributes: x,
                    value: v,
                },
                Value::Attribute {
                    attributes: y,
                    value: w,
                },
            ) => pairs(x, y) && wire_same(v, w),
            _ => a == b,
        }
    }
}

