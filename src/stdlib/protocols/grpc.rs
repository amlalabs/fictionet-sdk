//! gRPC: message framing, status codes, timeouts and the header rules a
//! server follows, with no I/O.
//!
//! `Message` implements `Wire` and supports `codec::Frames<Message>` for
//! length-prefixed payloads. Header and status helpers do not provide an RPC
//! session, server layer, HTTP/2 transport, or protobuf decoding. Compressed
//! payloads stay as bytes.
//!
//! gRPC is how many services call each other: a client names a method,
//! sends one or more messages, and gets messages back followed by a
//! status. It runs over HTTP/2, usually on TCP port 443 with TLS or 50051
//! without. Each call is one HTTP/2 stream. The request is a block of
//! headers, then messages in DATA frames. The response is a block of
//! headers, messages, then trailers that carry the status. This module
//! follows "gRPC over HTTP2" (`doc/PROTOCOL-HTTP2.md` in the gRPC
//! repository), and its status code and HTTP mapping documents.
//!
//! Nothing here reads a socket or speaks HTTP/2. A world that plays a gRPC
//! server takes a stream's headers from its HTTP/2 code and checks them
//! with [`Request::parse`]. It pushes the stream's DATA bytes into a
//! [`Stream<codec::Frames<Message>>`](fictionet::stdlib::codec::Stream) and gets [`Message`]s back. Each message body stays as
//! bytes: reading it (as protobuf, JSON or anything else) is up to world
//! code. So is the answer. The world writes [`response_headers`], each
//! reply with [`Message::to_bytes`], and ends with [`Status::to_trailers`].
//! A call that fails at once ends with [`Status::trailers_only`] instead.
//!
//! Every reader checks lengths and ranges, because the agent can send any
//! bytes it likes. The decoder never holds more than one message, and
//! refuses a message longer than its limit as soon as the length arrives.
//!
//! ```
//! use fictionet::stdlib::codec::Frames;
//! use fictionet::stdlib::codec::{Stream, Wire};
//! use fictionet::stdlib::protocols::grpc::{response_headers, Code, Message, Request, Status};
//!
//! let request = Request::parse([
//!     (":method", "POST"),
//!     (":scheme", "http"),
//!     (":path", "/helloworld.Greeter/SayHello"),
//!     ("te", "trailers"),
//!     ("content-type", "application/grpc"),
//!     ("grpc-timeout", "1S"),
//! ])
//! .unwrap();
//! assert_eq!(request.path.service(), "helloworld.Greeter");
//! assert_eq!(request.path.method(), "SayHello");
//! assert_eq!(request.timeout.unwrap().as_duration().as_secs(), 1);
//!
//! // One DATA frame: an uncompressed message of 3 bytes.
//! let data = [0, 0, 0, 0, 3, 0x0a, 0x01, b'x'];
//! let mut decoder = Stream::new(Frames::<Message>::new());
//! assert_eq!(decoder.push(&data), data.len());
//! let message = decoder.next().unwrap().unwrap();
//! assert_eq!(message.data, [0x0a, 0x01, b'x']);
//! decoder.end();
//! assert_eq!(decoder.next(), None);
//!
//! // The reply: headers, the same message back, then the status.
//! let headers = response_headers(&request.content_type);
//! assert_eq!(headers[0], (":status".to_string(), "200".to_string()));
//! let reply = Message { compressed: false, data: message.data }.to_bytes().unwrap();
//! assert_eq!(reply, data);
//! let trailers = Status::new(Code::NotFound, "no user 'x'").to_trailers().unwrap();
//! assert_eq!(trailers[0], ("grpc-status".to_string(), "5".to_string()));
//! assert_eq!(trailers[1], ("grpc-message".to_string(), "no user 'x'".to_string()));
//! ```

use fictionet::stdlib::codec::ascii::{self, hex_upper, is_tchar as is_token, trim_ows as trim};
use fictionet::stdlib::codec::base64::{self, Padding};
use fictionet::stdlib::codec::leb128;
use std::fmt;
use std::time::Duration;

use fictionet::stdlib::codec::{self, Wire};
use fictionet_buf::Audit;

/// The TCP port gRPC servers most often listen on without TLS. With TLS
/// they usually use 443.
pub const PORT: u16 = 50051;
/// The length of the prefix before each message: a compressed flag and a
/// 4-byte big-endian length.
pub const HEADER_LEN: usize = 5;
/// The longest message this module reads or writes: 16 MiB. The format
/// allows up to 4 GiB, but no decoder here holds more than this.
pub const MAX_MESSAGE: usize = 16 * 1024 * 1024;
/// The body limit [`codec::Frames<Message>`](fictionet::stdlib::codec::Frames) starts with: 4 MiB, the
/// default most gRPC servers use.
pub const DEFAULT_MAX_MESSAGE: usize = 4 * 1024 * 1024;
/// The largest request header block [`Request::parse`] accepts: 8 KiB, the
/// limit the specification suggests. It is counted as HTTP/2 counts it:
/// each header's name and value lengths, plus 32.
pub const MAX_HEADER_LIST: usize = 8 * 1024;
/// The longest status message, in bytes of UTF-8 text, before
/// percent-encoding. Writers refuse longer text. [`Status::new`] and
/// [`decode_message`] shorten it at a character boundary.
pub const MAX_STATUS_MESSAGE: usize = 1024;
/// The longest content-type subtype, the part after `application/grpc+`.
pub const MAX_SUBTYPE: usize = 64;
/// The longest `:path` a method can have.
pub const MAX_PATH: usize = 1024;
/// The largest number a `grpc-timeout` value may hold: 8 digits.
pub const MAX_TIMEOUT_VALUE: u32 = 99_999_999;
/// The HTTP status a server answers with when the content-type is not
/// gRPC.
pub const UNSUPPORTED_MEDIA_TYPE: u16 = 415;
/// The HTTP status this module answers with when the method is not POST.
/// The specification names none. The HTTP handler in gRPC's Go server
/// uses this one.
pub const METHOD_NOT_ALLOWED: u16 = 405;

// ---------------------------------------------------------------------
// Messages and the decoder.
// ---------------------------------------------------------------------

/// One length-prefixed message from a call's DATA frames.
#[derive(Audit, Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct Message {
    /// Whether the body is compressed with the call's `grpc-encoding`.
    pub compressed: bool,
    /// The body, as sent. This module never decompresses it.
    pub data: Vec<u8>,
}

/// Why bytes are not a gRPC message stream, trailers do not give a call's
/// status, a `grpc-timeout` value cannot be read, or headers cannot be
/// written. After an error from [`codec::Frames<Message>`](fictionet::stdlib::codec::Frames) the stream holds no more
/// messages a reader can find, and a server ends the call with the status
/// [`Error::code`] gives. [`Status::from_trailers`] turns a trailer error
/// into a status, as a client must.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Error {
    /// The compressed flag was neither 0 nor 1.
    Flag(u8),
    /// The length prefix was over the limit.
    TooLarge {
        /// The length the prefix gave.
        length: u32,
        /// The limit it broke.
        limit: usize,
    },
    /// Input ended before a complete message.
    Truncated {
        /// Number of available bytes.
        unread: usize,
    },
    /// Bytes followed the first complete message.
    Trailing {
        /// The number of bytes after the message.
        remaining: usize,
    },
    /// There was no `grpc-status`.
    MissingStatus,
    /// `grpc-status` was not a decimal number without leading zeros, or
    /// came twice.
    BadStatus,
    /// `:status` was not 200. A `:status` that is not a number reads as 0.
    HttpStatus(u16),
    /// The block has a `:status`, so it is a trailers-only response, but
    /// its content-type is missing or not gRPC.
    ContentType,
    /// `grpc-status-details-bin` came with `grpc-status` 0, where the
    /// specification does not allow it, or holds a status code that is
    /// not the one `grpc-status` gives.
    BadDetails,
    /// A `grpc-timeout` number was missing, had more than 8 digits, or
    /// held something other than digits.
    TimeoutValue,
    /// A `grpc-timeout` unit was missing or not one of `HMSmun`.
    TimeoutUnit,
    /// A metadata name is not one or more of `0-9 a-z _ - .`, or is one
    /// the request writes itself (`te`, `content-type`, `grpc-timeout`,
    /// `grpc-encoding`), or one HTTP/2 forbids, such as `connection`.
    Name(String),
    /// A value gRPC does not allow, in the header named: an authority that
    /// is not one or more visible ASCII characters, an encoding that is
    /// not a token, a metadata value that is not printable ASCII or starts
    /// or ends with a space, or a `-bin` value that is not base64.
    Value(String),
    /// The headers come to more than [`MAX_HEADER_LIST`] bytes, counted
    /// as [`Request::parse`] counts them.
    HeadersTooLarge(usize),
}

impl Error {
    /// The status code a server ends the call with: `RESOURCE_EXHAUSTED`
    /// for a message over the limit, and `INTERNAL` otherwise.
    pub fn code(&self) -> Code {
        match self {
            Error::TooLarge { .. } => Code::ResourceExhausted,
            _ => Code::Internal,
        }
    }

    /// The status a server ends the call with, with this error as its
    /// message.
    pub fn to_status(&self) -> Status {
        Status::new(self.code(), &self.to_string())
    }
}

fictionet::error_display!(Error, f, {
    Error::Flag(b) => write!(f, "compressed flag {b}, not 0 or 1"),
    Error::TooLarge { length, limit } => {
        write!(f, "message of {length} bytes, over the limit of {limit}")
    }
    Error::Truncated { unread } => write!(f, "message ended after {unread} bytes"),
    Error::Trailing { remaining } => {
        write!(f, "trailing bytes after the message: {remaining}")
    }
    Error::MissingStatus => f.write_str("no grpc-status"),
    Error::BadStatus => f.write_str("malformed grpc-status"),
    Error::HttpStatus(s) => write!(f, "HTTP status {s}, not 200"),
    Error::ContentType => f.write_str("content-type is not gRPC"),
    Error::BadDetails => f.write_str("grpc-status-details-bin contradicts grpc-status"),
    Error::TimeoutValue => f.write_str("grpc-timeout value is not 1 to 8 digits"),
    Error::TimeoutUnit => f.write_str("grpc-timeout unit is not one of HMSmun"),
    Error::Name(n) => write!(f, "header name {n:?} is not allowed in gRPC metadata"),
    Error::Value(n) => write!(f, "value of header {n:?} is not allowed"),
    Error::HeadersTooLarge(n) => {
        write!(f, "request headers of {n} bytes, over {MAX_HEADER_LIST}")
    }
});

/// The status a server sends when a message stream fails.
/// Protocol failures use [`Error::to_status`]. A truncated message,
/// including a partial length prefix, a stalled decoder, or refused input
/// gives `INTERNAL`.
pub fn fail_status(fail: &codec::Fail<Error>) -> Status {
    match fail {
        codec::Fail::Protocol(error) => error.to_status(),
        codec::Fail::Truncated { .. } | codec::Fail::Stuck { .. } | codec::Fail::Refused { .. } => {
            Status::new(Code::Internal, &fail.to_string())
        }
    }
}

impl Message {
    /// Reads the message at the start of `b`, allowing up to
    /// [`MAX_MESSAGE`] bytes of body. It returns `Ok(None)` if `b` holds
    /// only part of one, and otherwise the message and how many bytes of
    /// `b` it took.
    pub fn parse_prefix(b: &[u8]) -> Result<Option<(Message, usize)>, Error> {
        parse_message(b, MAX_MESSAGE)
    }

    /// Checks the compressed flag against the call's `grpc-encoding`. A
    /// compressed message in a call with no encoding, or with `identity`,
    /// breaks the protocol, and the server ends the call with `INTERNAL`.
    /// Whether the world can decompress a named encoding is up to it. If
    /// it cannot, it usually answers `UNIMPLEMENTED`.
    /// An encoding that is empty or not a token names nothing.
    pub fn check_encoding(&self, encoding: Option<&str>) -> Result<(), Status> {
        let named =
            matches!(encoding, Some(e) if is_coding(e) && !e.eq_ignore_ascii_case("identity"));
        if self.compressed && !named {
            return Err(Status::new(
                Code::Internal,
                "compressed message without a grpc-encoding",
            ));
        }
        Ok(())
    }
}

impl Wire for Message {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads exactly one message with at most [`MAX_MESSAGE`] body bytes.
    /// Returns [`Error::Truncated`] for incomplete input and
    /// [`Error::Trailing`] for extra bytes. A flag other than
    /// 0 or 1 or a body above the limit returns [`Error::Flag`] or
    /// [`Error::TooLarge`]. Compressed
    /// bodies remain flagged bytes.
    fn parse(b: &[u8]) -> Result<Self, Self::ParseError> {
        match Message::parse_prefix(b)? {
            Some((message, used)) if used == b.len() => Ok(message),
            Some((_, used)) => Err(Error::Trailing {
                remaining: b.len().saturating_sub(used),
            }),
            None => Err(Error::Truncated { unread: b.len() }),
        }
    }

    /// Appends a header and at most [`MAX_MESSAGE`] body bytes.
    /// A longer body returns [`Error::TooLarge`] without changing `out`.
    /// Its `length` is the body length, capped at `u32::MAX`. The error's
    /// [`code`](Error::code) is [`Code::ResourceExhausted`]. A stream
    /// accepts the output when its body fits the stream's own limit.
    /// No compression is performed.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        let length = message_length(self.data.len())?;
        out.push(u8::from(self.compressed));
        out.extend_from_slice(&length.to_be_bytes());
        out.extend_from_slice(&self.data);
        Ok(())
    }
}

fictionet::prefixed! {
    /// Decodes a call's continuous HTTP/2 DATA payload bytes into messages.
    ///
    /// This decoder owns no input. [`codec::Stream::new`] holds at most
    /// [`HEADER_LEN`] plus [`limit`](fictionet::stdlib::codec::Frames::limit) unread bytes. The five-byte
    /// header suffices to refuse an oversized body. Partial messages return
    /// [`fictionet::stdlib::codec::Step::Need`], including at EOF, so the driver reports
    /// [`codec::Fail::Truncated`]. Compressed bodies remain flagged bytes.
    ///
    /// ```
    /// use fictionet::stdlib::codec::{Frames, Stream, finish, pump};
    ///
    /// let mut stream = Stream::new(Frames::<fictionet::stdlib::protocols::grpc::Message>::with_limit(16));
    /// let mut messages = Vec::new();
    /// // Two DATA payloads split the message header.
    /// pump(&mut stream, &[0, 0], |m| messages.push(m))?;
    /// pump(&mut stream, &[0, 0, 2, 7, 8], |m| messages.push(m))?;
    /// finish(&mut stream, |m| messages.push(m))?;
    /// assert_eq!(messages.len(), 1);
    /// assert_eq!(messages.first().map(|m| m.data.as_slice()), Some(&[7, 8][..]));
    /// # Ok::<(), fictionet::stdlib::codec::Fail<fictionet::stdlib::protocols::grpc::Error>>(())
    /// ```
    Message => (Message, Error, usize);
    name = "gRPC";
    default { DEFAULT_MAX_MESSAGE }
    normalize(limit) { limit.min(MAX_MESSAGE) }
    capacity(limit) { let limit = *limit;
        HEADER_LEN.saturating_add(limit) }

    /// Reads one message or waits for more bytes. A flag other than 0 or 1
    /// returns [`Error::Flag`]; a declared body above the configured
    /// limit returns [`Error::TooLarge`]. Partial input returns
    /// [`fictionet::stdlib::codec::Step::Need`], including at EOF.
    #[inline]
    fn parse_prefix(
        input: &[u8],
        limit: &Self::Limit,
    ) -> Result<Option<(Self::Item, usize)>, Self::Error> {
        let limit = *limit;
        parse_message(input, limit)
    }
}

/// The length, prefix included, of the message at the start of `b`, read
/// from its prefix alone with up to [`MAX_MESSAGE`] bytes of body. It is
/// `Ok(None)` until the prefix is whole, and refuses what
/// [`Message::parse_prefix`] refuses, without waiting for the body.
pub(crate) fn prefix_len(b: &[u8]) -> Result<Option<usize>, Error> {
    message_len(b, MAX_MESSAGE)
}

// The prefix's whole message length. A bad flag is refused at once.
fn message_len(b: &[u8], limit: usize) -> Result<Option<usize>, Error> {
    let Some(&flag) = b.first() else {
        return Ok(None);
    };
    if flag > 1 {
        return Err(Error::Flag(flag));
    }
    let Some(&[_, n0, n1, n2, n3]) = b.get(..HEADER_LEN) else {
        return Ok(None);
    };
    let length = u32::from_be_bytes([n0, n1, n2, n3]);
    let len = match usize::try_from(length) {
        Ok(n) if n <= limit => n,
        _ => return Err(Error::TooLarge { length, limit }),
    };
    HEADER_LEN
        .checked_add(len)
        .map(Some)
        .ok_or(Error::TooLarge { length, limit })
}

// Shared prefix parsing. Only a complete, bounded body is copied.
fn parse_message(b: &[u8], limit: usize) -> Result<Option<(Message, usize)>, Error> {
    let Some(end) = message_len(b, limit)? else {
        return Ok(None);
    };
    Ok(b.get(HEADER_LEN..end).map(|data| {
        (
            Message {
                compressed: b[0] == 1,
                data: data.to_vec(),
            },
            end,
        )
    }))
}

fn message_length(len: usize) -> Result<u32, Error> {
    match u32::try_from(len) {
        Ok(n) if len <= MAX_MESSAGE => Ok(n),
        Ok(n) => Err(Error::TooLarge {
            length: n,
            limit: MAX_MESSAGE,
        }),
        Err(_) => Err(Error::TooLarge {
            length: u32::MAX,
            limit: MAX_MESSAGE,
        }),
    }
}

// ---------------------------------------------------------------------
// Status codes.
// ---------------------------------------------------------------------

/// A gRPC status code, as `grpc-status` carries it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Code {
    /// 0: the call succeeded.
    Ok,
    /// 1: the call was cancelled, usually by the caller.
    Cancelled,
    /// 2: an error with no better code.
    Unknown,
    /// 3: the client sent an argument that is wrong whatever the state.
    InvalidArgument,
    /// 4: the deadline passed before the call finished.
    DeadlineExceeded,
    /// 5: something the call asked for does not exist.
    NotFound,
    /// 6: something the call tried to create already exists.
    AlreadyExists,
    /// 7: the caller may not do this.
    PermissionDenied,
    /// 8: a resource ran out, such as a quota or a size limit.
    ResourceExhausted,
    /// 9: the system is not in the state the call needs.
    FailedPrecondition,
    /// 10: the call was aborted, usually by a conflict.
    Aborted,
    /// 11: the call went past a valid range.
    OutOfRange,
    /// 12: the server does not have this method.
    Unimplemented,
    /// 13: something the server relies on broke.
    Internal,
    /// 14: the service cannot answer now. Trying again may work.
    Unavailable,
    /// 15: data was lost or corrupted beyond repair.
    DataLoss,
    /// 16: the call carries no valid credentials.
    Unauthenticated,
}

const CODES: [(Code, &str); 17] = [
    (Code::Ok, "OK"),
    (Code::Cancelled, "CANCELLED"),
    (Code::Unknown, "UNKNOWN"),
    (Code::InvalidArgument, "INVALID_ARGUMENT"),
    (Code::DeadlineExceeded, "DEADLINE_EXCEEDED"),
    (Code::NotFound, "NOT_FOUND"),
    (Code::AlreadyExists, "ALREADY_EXISTS"),
    (Code::PermissionDenied, "PERMISSION_DENIED"),
    (Code::ResourceExhausted, "RESOURCE_EXHAUSTED"),
    (Code::FailedPrecondition, "FAILED_PRECONDITION"),
    (Code::Aborted, "ABORTED"),
    (Code::OutOfRange, "OUT_OF_RANGE"),
    (Code::Unimplemented, "UNIMPLEMENTED"),
    (Code::Internal, "INTERNAL"),
    (Code::Unavailable, "UNAVAILABLE"),
    (Code::DataLoss, "DATA_LOSS"),
    (Code::Unauthenticated, "UNAUTHENTICATED"),
];

impl Code {
    /// The code's number.
    pub fn number(self) -> u32 {
        self as u32
    }

    /// The code with this number, if there is one.
    pub fn from_number(n: u32) -> Option<Code> {
        CODES.get(usize::try_from(n).ok()?).map(|&(c, _)| c)
    }

    /// The code's name in capitals, such as `NOT_FOUND`.
    pub fn name(self) -> &'static str {
        CODES[self as usize].1
    }

    /// The code with this name in capitals, if there is one.
    pub fn from_name(name: &str) -> Option<Code> {
        CODES.iter().find(|&&(_, n)| n == name).map(|&(c, _)| c)
    }

    /// The code a client reports when a response has this HTTP status and
    /// no `grpc-status`, from gRPC's HTTP to gRPC status mapping.
    pub fn from_http_status(status: u16) -> Code {
        match status {
            400 => Code::Internal,
            401 => Code::Unauthenticated,
            403 => Code::PermissionDenied,
            404 => Code::Unimplemented,
            429 | 502 | 503 | 504 => Code::Unavailable,
            _ => Code::Unknown,
        }
    }

    /// The code a call ends with when its stream is reset with this HTTP/2
    /// error code. `STREAM_CLOSED` (5) has none: there is no open call to
    /// tell. `CANCEL` (8) is `CANCELLED` when the server sends it, and
    /// cancels the call when the client does. Codes HTTP/2 does not define
    /// count as `INTERNAL_ERROR`.
    pub fn from_rst_stream(error: u32) -> Option<Code> {
        match error {
            5 => None,
            7 => Some(Code::Unavailable),
            8 => Some(Code::Cancelled),
            11 => Some(Code::ResourceExhausted),
            12 => Some(Code::PermissionDenied),
            _ => Some(Code::Internal),
        }
    }
}

impl fmt::Display for Code {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(self.name())
    }
}

/// A call's outcome: a code and a message for people.
/// [`Status::new`] clips the message to [`MAX_STATUS_MESSAGE`] bytes at a
/// character boundary. Trailer writers refuse longer struct literal values.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Status {
    /// The status code.
    pub code: Code,
    /// The message, as plain UTF-8 text. It may be empty.
    pub message: String,
}

impl Status {
    /// A status with this code and message. A message longer than
    /// [`MAX_STATUS_MESSAGE`] bytes is cut at a character boundary.
    pub fn new(code: Code, message: &str) -> Status {
        Status {
            code,
            message: clip_text(message, MAX_STATUS_MESSAGE).to_string(),
        }
    }

    /// The status of a call that succeeded, with no message.
    pub fn ok() -> Status {
        Status {
            code: Code::Ok,
            message: String::new(),
        }
    }

    /// Whether the code is `OK`.
    pub fn is_ok(&self) -> bool {
        self.code == Code::Ok
    }

    /// The trailers that end a call: `grpc-status`, then `grpc-message`
    /// if the message is not empty. Custom metadata may follow them. A
    /// message longer than [`MAX_STATUS_MESSAGE`] bytes returns an error.
    pub fn to_trailers(&self) -> Result<Vec<(String, String)>, Error> {
        let mut out = vec![("grpc-status".to_string(), self.code.number().to_string())];
        if !self.message.is_empty() {
            out.push(("grpc-message".to_string(), encode_message(&self.message)?));
        }
        Ok(out)
    }

    /// The single header block of a call that fails before any message:
    /// `:status` 200, the content-type, then the trailers. The HTTP/2
    /// HEADERS frame carrying it ends the stream.
    pub fn trailers_only(
        &self,
        content_type: &ContentType,
    ) -> Result<Vec<(String, String)>, Error> {
        let mut out = response_headers(content_type);
        out.extend(self.to_trailers()?);
        Ok(out)
    }

    /// Reads a status from trailers, or from a trailers-only header block.
    /// A block with a `:status` is read as trailers-only: the status must
    /// be 200 and the content-type gRPC. Header names match without regard
    /// to case. When `grpc-status-details-bin` holds a status code, it must
    /// match `grpc-status`; details that are not base64 of a protobuf
    /// message cannot be checked and are ignored. Other headers are
    /// ignored.
    pub fn parse_trailers<I, N, V>(headers: I) -> Result<Status, Error>
    where
        I: IntoIterator<Item = (N, V)>,
        N: AsRef<[u8]>,
        V: AsRef<[u8]>,
    {
        let t = TrailerScan::new(headers);
        if let Some(h) = t.http {
            if h != 200 {
                return Err(Error::HttpStatus(h));
            }
            if !t.grpc_type {
                return Err(Error::ContentType);
            }
        }
        t.status()
    }

    /// Reads a status the way a client must: as
    /// [`parse_trailers`](Self::parse_trailers) does, but making one up
    /// from what is there when the trailers are broken. These rules follow
    /// gRPC's HTTP mapping document and gRPC's Go client:
    ///
    /// - A trailers-only block whose content-type is missing or not gRPC
    ///   is not a gRPC response. Its `:status` maps through
    ///   [`Code::from_http_status`], whatever `grpc-status` says.
    /// - Otherwise a well-formed `grpc-status` is used, whatever the
    ///   `:status`, unless the status details contradict it, which gives
    ///   `INTERNAL`.
    /// - A malformed or repeated `grpc-status` gives `UNKNOWN`.
    /// - With no `grpc-status`, a non-200 `:status` maps through
    ///   [`Code::from_http_status`], and anything else gives `UNKNOWN`.
    pub fn from_trailers<I, N, V>(headers: I) -> Status
    where
        I: IntoIterator<Item = (N, V)>,
        N: AsRef<[u8]>,
        V: AsRef<[u8]>,
    {
        let t = TrailerScan::new(headers);
        let from_http =
            |h: u16| Status::new(Code::from_http_status(h), &format!("HTTP status {h}"));
        match (t.status(), t.http) {
            (_, Some(h)) if !t.grpc_type && h != 200 => from_http(h),
            (_, Some(_)) if !t.grpc_type => {
                Status::new(Code::Unknown, &Error::ContentType.to_string())
            }
            (Ok(s), _) => s,
            (Err(Error::MissingStatus), Some(h)) if h != 200 => from_http(h),
            (Err(e @ Error::BadDetails), _) => Status::new(Code::Internal, &e.to_string()),
            (Err(e), _) => Status::new(Code::Unknown, &e.to_string()),
        }
    }
}

/// What a header block says about a call's status, before any rule about
/// `:status` is applied.
struct TrailerScan {
    /// The `grpc-status` number as sent.
    code: Option<u32>,
    bad: bool,
    message: Option<String>,
    http: Option<u16>,
    /// Whether the first content-type was gRPC.
    grpc_type: bool,
    seen_type: bool,
    /// Whether any `grpc-status-details-bin` came.
    details: bool,
    /// The status code the details hold, if they could be read and hold
    /// one, as protobuf's int32 reads it.
    details_code: Option<i32>,
    /// Two details values held different codes.
    details_mixed: bool,
}

impl TrailerScan {
    fn new<I, N, V>(headers: I) -> TrailerScan
    where
        I: IntoIterator<Item = (N, V)>,
        N: AsRef<[u8]>,
        V: AsRef<[u8]>,
    {
        let mut t = TrailerScan {
            code: None,
            bad: false,
            message: None,
            http: None,
            grpc_type: false,
            seen_type: false,
            details: false,
            details_code: None,
            details_mixed: false,
        };
        for (name, value) in headers {
            let (name, value) = (name.as_ref(), value.as_ref());
            if name.eq_ignore_ascii_case(b"grpc-status") {
                if t.code.is_some() {
                    t.bad = true;
                }
                // The specification writes the number without leading zeros.
                let leading_zero = value.len() > 1 && value.first() == Some(&b'0');
                match parse_decimal(value) {
                    Some(n) if !leading_zero => t.code = Some(n),
                    _ => t.bad = true,
                }
            } else if name.eq_ignore_ascii_case(b"grpc-status-details-bin") {
                t.details = true;
                // Values joined with "," are read one by one.
                for piece in value.split(|&c| c == b',') {
                    if let Some(c) = details_code(trim(piece)) {
                        if t.details_code.is_some_and(|d| d != c) {
                            t.details_mixed = true;
                        }
                        t.details_code = Some(c);
                    }
                }
            } else if name.eq_ignore_ascii_case(b"content-type") {
                if !t.seen_type {
                    t.seen_type = true;
                    t.grpc_type = ContentType::parse(value).is_some();
                }
            } else if name.eq_ignore_ascii_case(b"grpc-message") {
                if t.message.is_none() {
                    t.message = Some(decode_message(value));
                }
            } else if name.eq_ignore_ascii_case(b":status") && t.http.is_none() {
                let n = parse_decimal(value).and_then(|n| u16::try_from(n).ok());
                t.http = Some(n.unwrap_or(0));
            }
        }
        t
    }

    /// The status from `grpc-status` and `grpc-message` alone.
    fn status(&self) -> Result<Status, Error> {
        if self.bad {
            return Err(Error::BadStatus);
        }
        let n = self.code.ok_or(Error::MissingStatus)?;
        // protobuf's int32 keeps the low 32 bits of the varint, as here.
        let contradicts = self.details_code.is_some_and(|d| d as u32 != n);
        if self.details && (n == 0 || contradicts || self.details_mixed) {
            return Err(Error::BadDetails);
        }
        let code = Code::from_number(n).unwrap_or(Code::Unknown);
        Ok(Status {
            code,
            message: self.message.clone().unwrap_or_default(),
        })
    }
}

impl fmt::Display for Status {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        if self.message.is_empty() {
            write!(f, "{}", self.code)
        } else {
            write!(f, "{}: {}", self.code, self.message)
        }
    }
}

impl std::error::Error for Status {}

/// The headers that start a response: `:status` 200 and the content-type.
pub fn response_headers(content_type: &ContentType) -> Vec<(String, String)> {
    vec![
        (":status".to_string(), "200".to_string()),
        ("content-type".to_string(), content_type.to_header()),
    ]
}

// ---------------------------------------------------------------------
// grpc-message.
// ---------------------------------------------------------------------

/// Percent-encodes status message text for `grpc-message`. Bytes from
/// space to `~` stay as they are, except `%`. Every other byte of the
/// UTF-8 becomes `%` and two capital hex digits. Text longer than
/// [`MAX_STATUS_MESSAGE`] bytes returns an error.
pub fn encode_message(text: &str) -> Result<String, Error> {
    if text.len() > MAX_STATUS_MESSAGE {
        return Err(Error::Value("grpc-message".into()));
    }
    let mut out = String::with_capacity(text.len());
    for &b in text.as_bytes() {
        if (0x20..=0x7e).contains(&b) && b != b'%' {
            out.push(char::from(b));
        } else {
            out.push('%');
            out.push(char::from(hex_upper(b >> 4)));
            out.push(char::from(hex_upper(b)));
        }
    }
    Ok(out)
}

/// Decodes a `grpc-message` value. It never fails, as the specification
/// requires. A `%` not followed by two hex digits stays as it is. Bytes
/// that are not UTF-8 become U+FFFD. The text is cut to
/// [`MAX_STATUS_MESSAGE`] bytes at a character boundary.
pub fn decode_message(value: &[u8]) -> String {
    // Enough bytes for the limit and one more character, so the cut below
    // lands where it would on the whole text.
    let cap = MAX_STATUS_MESSAGE + 4;
    let mut bytes = Vec::with_capacity(value.len().min(cap));
    ascii::percent_decode_into(value, false, &mut bytes, cap);
    let text = String::from_utf8_lossy(&bytes);
    clip_text(&text, MAX_STATUS_MESSAGE).to_string()
}

// ---------------------------------------------------------------------
// grpc-timeout.
// ---------------------------------------------------------------------

/// The unit of a `grpc-timeout`.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum TimeoutUnit {
    /// `H`: hours.
    Hours,
    /// `M`: minutes.
    Minutes,
    /// `S`: seconds.
    Seconds,
    /// `m`: milliseconds.
    Millis,
    /// `u`: microseconds.
    Micros,
    /// `n`: nanoseconds.
    Nanos,
}

impl TimeoutUnit {
    /// The letter that names the unit.
    pub fn letter(self) -> u8 {
        match self {
            TimeoutUnit::Hours => b'H',
            TimeoutUnit::Minutes => b'M',
            TimeoutUnit::Seconds => b'S',
            TimeoutUnit::Millis => b'm',
            TimeoutUnit::Micros => b'u',
            TimeoutUnit::Nanos => b'n',
        }
    }

    /// The unit this letter names, if any.
    pub fn from_letter(c: u8) -> Option<TimeoutUnit> {
        Some(match c {
            b'H' => TimeoutUnit::Hours,
            b'M' => TimeoutUnit::Minutes,
            b'S' => TimeoutUnit::Seconds,
            b'm' => TimeoutUnit::Millis,
            b'u' => TimeoutUnit::Micros,
            b'n' => TimeoutUnit::Nanos,
            _ => return None,
        })
    }

    /// How many nanoseconds one unit is.
    pub fn nanos(self) -> u64 {
        match self {
            TimeoutUnit::Hours => 3_600_000_000_000,
            TimeoutUnit::Minutes => 60_000_000_000,
            TimeoutUnit::Seconds => 1_000_000_000,
            TimeoutUnit::Millis => 1_000_000,
            TimeoutUnit::Micros => 1_000,
            TimeoutUnit::Nanos => 1,
        }
    }
}

/// A `grpc-timeout` value: how long the client will wait for the call,
/// counted from when the server receives it. A request without one has no
/// deadline.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Timeout {
    value: u32,
    unit: TimeoutUnit,
}

impl Timeout {
    /// A timeout of `value` units, or `None` if `value` is over
    /// [`MAX_TIMEOUT_VALUE`].
    pub fn new(value: u32, unit: TimeoutUnit) -> Option<Timeout> {
        (value <= MAX_TIMEOUT_VALUE).then_some(Timeout { value, unit })
    }

    /// The shortest timeout, in the finest unit that can hold it, that is
    /// at least `d`. A duration over 99,999,999 hours gives that many
    /// hours.
    pub fn from_duration(d: Duration) -> Timeout {
        let nanos = d.as_nanos();
        const UNITS: [TimeoutUnit; 6] = [
            TimeoutUnit::Nanos,
            TimeoutUnit::Micros,
            TimeoutUnit::Millis,
            TimeoutUnit::Seconds,
            TimeoutUnit::Minutes,
            TimeoutUnit::Hours,
        ];
        for unit in UNITS {
            let per = u128::from(unit.nanos());
            let value = nanos / per + u128::from(!nanos.is_multiple_of(per));
            if let Ok(v) = u32::try_from(value)
                && v <= MAX_TIMEOUT_VALUE
            {
                return Timeout { value: v, unit };
            }
        }
        Timeout {
            value: MAX_TIMEOUT_VALUE,
            unit: TimeoutUnit::Hours,
        }
    }

    /// Reads a `grpc-timeout` value, such as `100m`. The specification
    /// asks for a positive number, but this reads `0` too, as gRPC's Go
    /// server does: the deadline has already passed.
    pub fn parse(value: &[u8]) -> Result<Timeout, Error> {
        let Some((&letter, digits)) = value.split_last() else {
            return Err(Error::TimeoutValue);
        };
        if digits.is_empty() || digits.len() > 8 || !digits.iter().all(u8::is_ascii_digit) {
            return Err(Error::TimeoutValue);
        }
        let unit = TimeoutUnit::from_letter(letter).ok_or(Error::TimeoutUnit)?;
        let value = parse_decimal(digits).ok_or(Error::TimeoutValue)?;
        Ok(Timeout { value, unit })
    }

    /// The number of units.
    pub fn value(self) -> u32 {
        self.value
    }

    /// The unit.
    pub fn unit(self) -> TimeoutUnit {
        self.unit
    }

    /// The timeout as a duration.
    pub fn as_duration(self) -> Duration {
        let nanos = u128::from(self.value) * u128::from(self.unit.nanos());
        // At most 99,999,999 hours, well within a Duration.
        let secs = u64::try_from(nanos / 1_000_000_000).unwrap_or(u64::MAX);
        Duration::new(secs, (nanos % 1_000_000_000) as u32)
    }

    /// The header value, such as `100m`.
    pub fn to_header(self) -> String {
        format!("{}{}", self.value, char::from(self.unit.letter()))
    }
}

// ---------------------------------------------------------------------
// Content-type, path and request headers.
// ---------------------------------------------------------------------

/// A gRPC content-type: `application/grpc`, maybe with a subtype that
/// names how messages are written, such as `proto` or `json`.
#[derive(Audit, Clone, Debug, PartialEq, Eq, Hash, Default)]
pub struct ContentType {
    subtype: Option<String>,
}

impl ContentType {
    /// `application/grpc`, with no subtype. Messages are protobuf.
    pub fn plain() -> ContentType {
        ContentType { subtype: None }
    }

    /// `application/grpc+` and `subtype`. It returns `None` unless the
    /// subtype is 1 to [`MAX_SUBTYPE`] token characters. It is kept in
    /// lower case.
    pub fn with_subtype(subtype: &str) -> Option<ContentType> {
        let s = subtype.as_bytes();
        if s.is_empty() || s.len() > MAX_SUBTYPE || !s.iter().all(|&c| is_token(c)) {
            return None;
        }
        Some(ContentType {
            subtype: Some(subtype.to_ascii_lowercase()),
        })
    }

    /// The subtype, such as `proto`, if there is one.
    pub fn subtype(&self) -> Option<&str> {
        self.subtype.as_deref()
    }

    /// Reads a content-type header. It returns `None` unless the value is
    /// `application/grpc`, alone, followed by `+` and a subtype, or
    /// followed by `;` and parameters, which are ignored. Case does not
    /// matter. A server answers `None` with HTTP status 415.
    pub fn parse(value: &[u8]) -> Option<ContentType> {
        const PREFIX: &[u8] = b"application/grpc";
        let value = trim(value);
        let head = value.get(..PREFIX.len())?;
        if !head.eq_ignore_ascii_case(PREFIX) {
            return None;
        }
        let rest = &value[PREFIX.len()..];
        let (subtype, _params) = match rest.iter().position(|&c| c == b';') {
            Some(i) => (&rest[..i], &rest[i..]),
            None => (rest, &rest[rest.len()..]),
        };
        // Space may come before the parameters, but not before or inside
        // the subtype.
        match trim(subtype) {
            [] => Some(ContentType::plain()),
            _ if subtype.first() != Some(&b'+') => None,
            [b'+', s @ ..] => ContentType::with_subtype(std::str::from_utf8(s).ok()?),
            _ => None,
        }
    }

    /// The header value, such as `application/grpc+proto`.
    pub fn to_header(&self) -> String {
        match &self.subtype {
            Some(s) => format!("application/grpc+{s}"),
            None => "application/grpc".to_string(),
        }
    }
}

/// A method's `:path`: `/`, the service name, `/`, the method name.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct MethodPath {
    service: String,
    method: String,
}

impl MethodPath {
    /// The path for this service and method. It returns `None` unless
    /// both are non-empty URI path segments (RFC 3986, section 3.3:
    /// letters, digits, `-._~!$&'()*+,;=:@`, and `%` with two hex digits)
    /// and the path fits in [`MAX_PATH`] bytes.
    pub fn new(service: &str, method: &str) -> Option<MethodPath> {
        let ok = |s: &str| is_segment(s.as_bytes());
        let len = service.len().checked_add(method.len())?.checked_add(2)?;
        if !ok(service) || !ok(method) || len > MAX_PATH {
            return None;
        }
        Some(MethodPath {
            service: service.to_string(),
            method: method.to_string(),
        })
    }

    /// Reads a `:path` value. Case matters.
    pub fn parse(path: &[u8]) -> Option<MethodPath> {
        let path = std::str::from_utf8(path).ok()?;
        let (service, method) = path.strip_prefix('/')?.split_once('/')?;
        MethodPath::new(service, method)
    }

    /// The service name, such as `helloworld.Greeter`.
    pub fn service(&self) -> &str {
        &self.service
    }

    /// The method name, such as `SayHello`.
    pub fn method(&self) -> &str {
        &self.method
    }

    /// The `:path` value.
    pub fn to_path(&self) -> String {
        format!("/{}/{}", self.service, self.method)
    }
}

/// A request's `:scheme`: gRPC allows `http` and `https`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum Scheme {
    /// `http`: the call runs without TLS.
    #[default]
    Http,
    /// `https`: the call runs over TLS.
    Https,
}

impl Scheme {
    /// The header value, `http` or `https`.
    pub fn as_str(self) -> &'static str {
        match self {
            Scheme::Http => "http",
            Scheme::Https => "https",
        }
    }

    /// Reads a `:scheme` value. Case does not matter.
    pub fn parse(value: &[u8]) -> Option<Scheme> {
        if value.eq_ignore_ascii_case(b"http") {
            Some(Scheme::Http)
        } else if value.eq_ignore_ascii_case(b"https") {
            Some(Scheme::Https)
        } else {
            None
        }
    }
}

/// A call's request headers, checked.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Request {
    /// The `:scheme`. A request without one reads as `http`.
    pub scheme: Scheme,
    /// The method called.
    pub path: MethodPath,
    /// The content-type. The response uses the same one.
    pub content_type: ContentType,
    /// The `grpc-timeout`, if the client sent one.
    pub timeout: Option<Timeout>,
    /// The `grpc-encoding`: how compressed messages are compressed. It is
    /// always a token. An empty `grpc-encoding` reads as none.
    pub encoding: Option<String>,
    /// `:authority`, the virtual host, if sent.
    pub authority: Option<String>,
    /// Whether `te: trailers` was sent. Clients send it to detect proxies
    /// that drop trailers. This module does not require it.
    pub te_trailers: bool,
    /// Every other header that is not a pseudo-header, in order, with its
    /// name in lower case. Names ending in `-bin` hold base64, which this
    /// module leaves as it is.
    pub metadata: Vec<(String, Vec<u8>)>,
}

/// How a server turns down a request whose headers break the rules.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Rejection {
    /// Answer with this HTTP status and end the stream, with no gRPC
    /// status. This is for requests that may not be gRPC at all. The
    /// status should be an error, 400 to 599.
    Http(u16),
    /// Answer with [`Status::trailers_only`].
    Status(Status),
}

impl Rejection {
    /// The header block that answers the request and ends the stream. An
    /// HTTP status outside 400 to 599 returns an error. A status message
    /// above [`MAX_STATUS_MESSAGE`] also returns an error.
    pub fn to_headers(&self) -> Result<Vec<(String, String)>, Error> {
        match self {
            Rejection::Http(s) => {
                if !(400..=599).contains(s) {
                    return Err(Error::Value(":status".into()));
                }
                Ok(vec![(":status".to_string(), s.to_string())])
            }
            Rejection::Status(s) => s.trailers_only(&ContentType::plain()),
        }
    }
}

fictionet::error_display!(Rejection, f, {
    Rejection::Http(s) => write!(f, "HTTP status {s}"),
    Rejection::Status(s) => write!(f, "{s}"),
});

impl Request {
    /// A request for `path` with this content-type, scheme `http`,
    /// `te: trailers`, and no timeout, encoding, authority or metadata.
    pub fn new(path: MethodPath, content_type: ContentType) -> Request {
        Request {
            scheme: Scheme::Http,
            path,
            content_type,
            timeout: None,
            encoding: None,
            authority: None,
            te_trailers: true,
            metadata: Vec::new(),
        }
    }

    /// The value of the first metadata entry with this name, matched
    /// without regard to case.
    pub fn metadata_value(&self, name: &str) -> Option<&[u8]> {
        self.metadata
            .iter()
            .find(|(n, _)| n.eq_ignore_ascii_case(name))
            .map(|(_, v)| v.as_slice())
    }

    /// Checks a request's headers, in the order they came. Header names
    /// match without regard to case. The rules, in the order they are
    /// checked:
    ///
    /// - A header block over [`MAX_HEADER_LIST`] gets
    ///   `RESOURCE_EXHAUSTED`.
    /// - `:method`, `:scheme`, `:path`, `content-type`, `grpc-timeout` or
    ///   `grpc-encoding` twice gets `INTERNAL`.
    /// - A content-type that is missing or not gRPC gets HTTP 415.
    /// - A method other than POST gets HTTP 405.
    /// - A path that is not `/service/method` gets `UNIMPLEMENTED`.
    /// - A `:scheme` other than `http` or `https` gets `INTERNAL`.
    /// - A malformed `grpc-timeout` gets `INTERNAL`.
    /// - A `grpc-encoding` that is not a token gets `INTERNAL`.
    pub fn parse<I, N, V>(headers: I) -> Result<Request, Rejection>
    where
        I: IntoIterator<Item = (N, V)>,
        N: AsRef<[u8]>,
        V: AsRef<[u8]>,
    {
        const ONCE: [&[u8]; 6] = [
            b":method",
            b":scheme",
            b":path",
            b"content-type",
            b"grpc-timeout",
            b"grpc-encoding",
        ];
        let mut seen: [Option<Vec<u8>>; 6] = Default::default();
        let mut size: usize = 0;
        let mut authority = None;
        let mut te_trailers = false;
        let mut metadata = Vec::new();
        for (name, value) in headers {
            let (name, value) = (name.as_ref(), value.as_ref());
            size = size
                .saturating_add(name.len())
                .saturating_add(value.len())
                .saturating_add(32);
            if size > MAX_HEADER_LIST {
                let msg = format!("request headers over {MAX_HEADER_LIST} bytes");
                return Err(Rejection::Status(Status::new(
                    Code::ResourceExhausted,
                    &msg,
                )));
            }
            if let Some(i) = ONCE.iter().position(|n| name.eq_ignore_ascii_case(n)) {
                if seen[i].is_some() {
                    let msg = format!("duplicate header {}", String::from_utf8_lossy(ONCE[i]));
                    return Err(Rejection::Status(Status::new(Code::Internal, &msg)));
                }
                seen[i] = Some(value.to_vec());
            } else if name.eq_ignore_ascii_case(b":authority") {
                if authority.is_none() {
                    authority = Some(String::from_utf8_lossy(value).into_owned());
                }
            } else if name.eq_ignore_ascii_case(b"te") {
                te_trailers |= trim(value).eq_ignore_ascii_case(b"trailers");
            } else if !name.starts_with(b":") {
                let name = String::from_utf8_lossy(name).to_ascii_lowercase();
                metadata.push((name, value.to_vec()));
            }
        }
        let [method, scheme, path, content_type, timeout, encoding] = seen;
        let Some(content_type) = content_type.as_deref().and_then(ContentType::parse) else {
            return Err(Rejection::Http(UNSUPPORTED_MEDIA_TYPE));
        };
        if method.as_deref() != Some(b"POST") {
            return Err(Rejection::Http(METHOD_NOT_ALLOWED));
        }
        let path_bytes = path.unwrap_or_default();
        let Some(path) = MethodPath::parse(&path_bytes) else {
            let msg = format!("unknown method {}", String::from_utf8_lossy(&path_bytes));
            return Err(Rejection::Status(Status::new(Code::Unimplemented, &msg)));
        };
        let scheme = match scheme {
            None => Scheme::Http,
            Some(s) => match Scheme::parse(&s) {
                Some(s) => s,
                None => {
                    let msg = format!("unsupported scheme {}", String::from_utf8_lossy(&s));
                    return Err(Rejection::Status(Status::new(Code::Internal, &msg)));
                }
            },
        };
        let timeout = match timeout {
            None => None,
            Some(t) => match Timeout::parse(&t) {
                Ok(t) => Some(t),
                Err(e) => {
                    return Err(Rejection::Status(Status::new(
                        Code::Internal,
                        &e.to_string(),
                    )));
                }
            },
        };
        let encoding = match encoding.as_deref().map(trim) {
            None | Some([]) => None,
            Some(e) => match std::str::from_utf8(e) {
                Ok(e) if is_coding(e) => Some(e.to_string()),
                _ => {
                    let msg = format!("malformed grpc-encoding {}", String::from_utf8_lossy(e));
                    return Err(Rejection::Status(Status::new(Code::Internal, &msg)));
                }
            },
        };
        Ok(Request {
            scheme,
            path,
            content_type,
            timeout,
            encoding,
            authority,
            te_trailers,
            metadata,
        })
    }

    /// The request headers a client sends for this call: method, scheme,
    /// path, the authority when set, `te`, the timeout when set, the
    /// content-type, the encoding when set, then the metadata in order.
    /// [`Request::parse`] reads what this writes back as the same request,
    /// with `te_trailers` set. It writes nothing it would have to change:
    /// a header gRPC or HTTP/2 does not allow, or a block over
    /// [`MAX_HEADER_LIST`], is a [`Error`].
    pub fn to_headers(&self) -> Result<Vec<(String, String)>, Error> {
        let mut out = vec![
            (":method".to_string(), "POST".to_string()),
            (":scheme".to_string(), self.scheme.as_str().to_string()),
            (":path".to_string(), self.path.to_path()),
        ];
        if let Some(a) = &self.authority {
            if a.is_empty() || !a.bytes().all(|c| c.is_ascii_graphic()) {
                return Err(Error::Value(":authority".to_string()));
            }
            out.push((":authority".to_string(), a.clone()));
        }
        out.push(("te".to_string(), "trailers".to_string()));
        if let Some(t) = self.timeout {
            out.push(("grpc-timeout".to_string(), t.to_header()));
        }
        out.push(("content-type".to_string(), self.content_type.to_header()));
        if let Some(e) = &self.encoding {
            if !is_coding(e) {
                return Err(Error::Value("grpc-encoding".to_string()));
            }
            out.push(("grpc-encoding".to_string(), e.clone()));
        }
        for (name, value) in &self.metadata {
            let reserved =
                ["te", "content-type", "grpc-timeout", "grpc-encoding"].contains(&name.as_str());
            if !is_metadata_name(name) || reserved || is_connection_header(name) {
                return Err(Error::Name(name.clone()));
            }
            let ok = if name.ends_with("-bin") {
                value
                    .split(|&c| c == b',')
                    .all(|v| base64::is_valid(v, Padding::Optional))
            } else {
                value.iter().all(|c| (0x20..=0x7e).contains(c))
                    && value.first() != Some(&b' ')
                    && value.last() != Some(&b' ')
            };
            // Every byte checked above is ASCII.
            match std::str::from_utf8(value) {
                Ok(v) if ok => out.push((name.clone(), v.to_string())),
                _ => return Err(Error::Value(name.clone())),
            }
        }
        let size = out.iter().fold(0usize, |n, (k, v)| {
            n.saturating_add(k.len())
                .saturating_add(v.len())
                .saturating_add(32)
        });
        if size > MAX_HEADER_LIST {
            return Err(Error::HeadersTooLarge(size));
        }
        Ok(out)
    }
}

// ---------------------------------------------------------------------
// Helpers.
// ---------------------------------------------------------------------

/// The longest start of `s` that is at most `max` bytes and ends on a
/// character boundary.
fn clip_text(s: &str, max: usize) -> &str {
    if s.len() <= max {
        return s;
    }
    let mut end = max;
    while !s.is_char_boundary(end) {
        end -= 1;
    }
    &s[..end]
}

/// A decimal number of 1 to 10 digits that fits in a u32.
fn parse_decimal(b: &[u8]) -> Option<u32> {
    ascii::decimal(b, 10, u64::from(u32::MAX)).map(|n| n as u32)
}

/// Whether `e` can be a content-coding: one or more token characters.
fn is_coding(e: &str) -> bool {
    !e.is_empty() && e.bytes().all(is_token)
}

/// Whether `s` is a non-empty URI path segment: RFC 3986 `pchar`s, with
/// each `%` followed by two hex digits.
fn is_segment(s: &[u8]) -> bool {
    !s.is_empty() && ascii::is_uri_component(s, b":@")
}

/// Whether `name` is a header HTTP/2 forbids: one tied to an HTTP/1
/// connection (RFC 9113, section 8.2.2).
fn is_connection_header(name: &str) -> bool {
    [
        "connection",
        "keep-alive",
        "proxy-connection",
        "transfer-encoding",
        "upgrade",
    ]
    .iter()
    .any(|h| name.eq_ignore_ascii_case(h))
}

/// Whether `name` is a gRPC metadata name: one or more of `0-9 a-z _ - .`.
fn is_metadata_name(name: &str) -> bool {
    !name.is_empty()
        && name
            .bytes()
            .all(|c| c.is_ascii_digit() || c.is_ascii_lowercase() || b"_-.".contains(&c))
}

/// Reads a protobuf varint. `Err` means the bytes ran out inside it, or it
/// overflowed a u64.
fn varint(b: &mut impl Iterator<Item = u8>) -> Result<u64, ()> {
    leb128::decode_with(|| b.next().ok_or(()), 10, u64::MAX, ())
}

/// The status code in a `grpc-status-details-bin` value: the `code` field
/// (number 1) of a `google.rpc.Status`, the last one if it comes more than
/// once, as protobuf reads it. It is `None` when the value has no code or
/// is not base64 of a protobuf message. It reads the value once, holding
/// nothing.
fn details_code(v: &[u8]) -> Option<i32> {
    let mut b = base64::decoded(v, Padding::Optional)?.peekable();
    let mut code = None;
    loop {
        if b.peek().is_none() {
            return code;
        }
        let tag = varint(&mut b).ok()?;
        if tag >> 3 == 0 || tag >> 3 > 0x1fff_ffff {
            return None;
        }
        let skip = match tag & 7 {
            0 => {
                let n = varint(&mut b).ok()?;
                if tag >> 3 == 1 {
                    // int32 keeps the low 32 bits.
                    code = Some(n as u32 as i32);
                }
                0
            }
            1 => 8,
            2 => varint(&mut b).ok()?,
            5 => 4,
            _ => return None,
        };
        for _ in 0..skip {
            b.next()?;
        }
    }
}

/// Checks shared by this module's tests and its fuzz target.
#[cfg(any(test, fuzzing))]
#[doc(hidden)]
pub mod harness {
    /// Borrows header names and values.
    pub fn strings(h: &[(String, String)]) -> Vec<(&str, &str)> {
        h.iter().map(|(n, v)| (n.as_str(), v.as_str())).collect()
    }
}


