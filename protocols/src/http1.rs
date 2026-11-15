//! HTTP/1.0 and HTTP/1.1 messages, with no I/O.
//!
//! Messages, after RFC 9112 (HTTP/1.1) and the parts of RFC 9110 that
//! frame a body:
//!
//! - A request: the request line, the field lines, and a body framed by
//!   Content-Length or by the chunked transfer coding.
//! - A response: the status line, the field lines, and a body framed by
//!   Content-Length, by the chunked transfer coding, or by the end of the
//!   connection.
//! - A chunked body: chunks, each a size line and its bytes, the last
//!   chunk, and a trailer section of field lines.
//!
//! [`Message`] reads either kind as a state machine. It is fed the bytes
//! of a connection, cut anywhere, and gives one [`Event`] at a time: the
//! start line, each field, the end of the head with how the body is
//! framed, each piece of the body as a span of the input, each trailer
//! field, and the end of the message. After the end it is reset to read
//! the next message on the connection. A response body that runs to the
//! end of the connection ends when the reader is told the input is over.
//!
//! The reader copies no body. A line that is whole in one input is not
//! copied either. A line cut across inputs is kept in a scratch of `CAP`
//! bytes, which is the longest line the reader takes. The text of an event
//! is a handle, read with [`Message::held`] and the input of the call that
//! gave the event.
//!
//! Where a message ends is decided by rules that leave no room for two
//! readings (RFC 9112 section 6.3): lines end in CRLF and nothing else,
//! Transfer-Encoding with Content-Length is refused, Content-Length values
//! must agree, chunked is the last coding and comes once, and chunk sizes
//! are hex digits alone. Each rule has its own [`Error`].
//!
//! [`PutRequestLine`], [`PutStatusLine`], [`PutField`] and [`PutChunk`]
//! write the lines and chunks, and refuse what the reader would refuse.
//!
//! The reader can feed a packet view: it shows each event as named fields
//! on the bytes it was read from. What the writers wrote is viewed by
//! reading it back.
//!
//! ```
//! use fictionet_codec::{Fed, Parse};
//! use fictionet_protocols::http1::{Event, Framing, Message};
//!
//! let input = b"POST /log HTTP/1.1\r\nHost: plc.test\r\nContent-Length: 2\r\n\r\nok";
//! let mut reader = Message::<256>::request();
//! let mut at = 0;
//! let mut body = 0;
//! loop {
//!     let (used, fed) = reader.feed(&input[at..])?;
//!     match fed {
//!         Fed::More(Event::Request { method, target, .. }) => {
//!             assert_eq!(method.of(reader.held(), &input[at..]), Some(&b"POST"[..]));
//!             assert_eq!(target.of(reader.held(), &input[at..]), Some(&b"/log"[..]));
//!         }
//!         Fed::More(Event::Head { framing, close }) => {
//!             assert_eq!((framing, close), (Framing::Length(2), false));
//!         }
//!         Fed::More(Event::Body(span)) => body += span.len(),
//!         Fed::Last(_) => break,
//!         _ => {}
//!     }
//!     at += used;
//! }
//! assert_eq!((at, body), (input.len(), 2));
//! # Ok::<(), fictionet_protocols::http1::Error>(())
//! ```

mod emit;
mod syntax;

use core::fmt;

use fictionet_codec::Text;
use fictionet_codec::parse::{Fed, LineError, Parse, Span, Until, rest};
use fictionet_codec::view::{Name, Place, Show, Value, View};

pub use emit::{HEAD_END, LAST_CHUNK, PutChunk, PutField, PutRequestLine, PutStatusLine};
use syntax::{Codings, Options};

/// Why bytes are not an HTTP/1 message, or why a line cannot be written.
/// After an error the connection holds no more messages a reader can find.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// A line is longer than the reader's scratch.
    LineTooLong,
    /// A line does not end in CRLF.
    LineEnding,
    /// The input ended inside a message.
    Cut,
    /// A method, target, status code or reason phrase is not valid, or a
    /// response starts with an empty line.
    StartLine,
    /// The version is neither HTTP/1.0 nor HTTP/1.1.
    Version,
    /// A field name is not a token followed by a colon, a field value
    /// holds a control byte, or a line is folded.
    Field,
    /// A request has no Host field (in HTTP/1.1), more than one, or one
    /// that is not an authority.
    Host,
    /// A Content-Length is not a decimal number that fits 64 bits.
    ContentLength,
    /// Content-Length values disagree.
    ConflictingContentLength,
    /// Transfer-Encoding and Content-Length come together.
    TransferEncodingAndContentLength,
    /// A Transfer-Encoding names nothing, or a coding is not a token.
    TransferEncoding,
    /// Chunked is repeated or is not the last transfer coding.
    ChunkedNotLast,
    /// A request's Transfer-Encoding does not end in chunked, so its body
    /// has no end.
    RequestTransferEncoding,
    /// A request names a transfer coding other than chunked, which this
    /// reader does not decode (RFC 9112 section 6.1).
    UnsupportedTransferCoding,
    /// An HTTP/1.0 message has a Transfer-Encoding.
    Http10TransferEncoding,
    /// A chunk size is not hex digits, or does not fit 64 bits. For a
    /// writer: a chunk of no bytes.
    ChunkSize,
    /// A chunk extension holds a control byte.
    ChunkExtension,
    /// The bytes of a chunk are not followed by CRLF.
    ChunkEnding,
    /// A line of the trailer section is not a field line.
    Trailer,
}

impl fmt::Display for Error {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Error::LineTooLong => "a line is longer than the reader takes",
            Error::LineEnding => "a line does not end in CRLF",
            Error::Cut => "the input ended inside a message",
            Error::StartLine => "the start line is not valid",
            Error::Version => "the version is not HTTP/1.0 or HTTP/1.1",
            Error::Field => "a field line is not valid",
            Error::Host => "a request needs exactly one valid Host field",
            Error::ContentLength => "a Content-Length is not a number",
            Error::ConflictingContentLength => "Content-Length values disagree",
            Error::TransferEncodingAndContentLength => {
                "Transfer-Encoding and Content-Length come together"
            }
            Error::TransferEncoding => "a Transfer-Encoding is not valid",
            Error::ChunkedNotLast => "chunked is not the last transfer coding",
            Error::RequestTransferEncoding => {
                "a request's Transfer-Encoding does not end in chunked"
            }
            Error::UnsupportedTransferCoding => "a transfer coding other than chunked",
            Error::Http10TransferEncoding => "Transfer-Encoding in HTTP/1.0",
            Error::ChunkSize => "a chunk size is not valid",
            Error::ChunkExtension => "a chunk extension is not valid",
            Error::ChunkEnding => "chunk bytes are not followed by CRLF",
            Error::Trailer => "a trailer line is not a field",
        })
    }
}

impl core::error::Error for Error {}

/// The versions this module reads and writes. HTTP/1.0 closes the
/// connection after each message unless told to keep it.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Version {
    /// HTTP/1.0.
    Http10,
    /// HTTP/1.1.
    Http11,
}

impl Version {
    /// The version as a start line spells it.
    pub const fn as_bytes(self) -> &'static [u8] {
        match self {
            Version::Http10 => b"HTTP/1.0",
            Version::Http11 => b"HTTP/1.1",
        }
    }
}

/// What a reader of responses must know about the request a response
/// answers: a response to HEAD has no body, and neither has a successful
/// response to CONNECT.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Method {
    /// HEAD.
    Head,
    /// CONNECT.
    Connect,
    /// Any other method.
    Other,
}

/// How the body of a message is framed, as its head says.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Framing {
    /// No body follows the head.
    Empty,
    /// Exactly this many bytes follow the head.
    Length(u64),
    /// Chunks follow, up to the last chunk and the trailer section.
    Chunked,
    /// The body of a response runs to the end of the connection.
    Close,
}

/// One thing a [`Message`] found. Each text is a handle, read with
/// [`Message::held`] and the input of the call that gave the event.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Event {
    /// The request line.
    Request {
        /// The method, a token.
        method: Text,
        /// The request target, as it was sent.
        target: Text,
        /// The version.
        version: Version,
    },
    /// The status line.
    Status {
        /// The version.
        version: Version,
        /// The status code, 100 to 599.
        status: u16,
        /// The reason phrase, which may be empty.
        reason: Text,
    },
    /// A field line of the head.
    Field {
        /// The name, a token, in the case it was sent in.
        name: Text,
        /// The value, without the spaces and tabs around it.
        value: Text,
    },
    /// The head has ended.
    Head {
        /// How the body is framed.
        framing: Framing,
        /// Whether the connection carries no message after this one.
        close: bool,
    },
    /// A piece of the body: its bytes in this input.
    Body(Span),
    /// A field line of the trailer section of a chunked body.
    Trailer {
        /// The name, a token, in the case it was sent in.
        name: Text,
        /// The value, without the spaces and tabs around it.
        value: Text,
    },
    /// The message has ended. This is the last output of the message.
    End,
}

/// Which kind of message is read.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Side {
    Request,
    Response(Method),
}

/// Where in a message the reader is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum State {
    /// Before the start line.
    Start,
    /// In the field lines of the head.
    Fields,
    /// In a body with this many bytes to come.
    Length(u64),
    /// Before a chunk size line.
    ChunkSize,
    /// In a chunk with this many bytes to come.
    ChunkData(u64),
    /// After a chunk's bytes, before its CR.
    ChunkCr,
    /// After a chunk's CR, before its LF.
    ChunkLf,
    /// In the trailer section.
    Trailers,
    /// In a body that runs to the end of the input.
    ToEnd,
    /// The message is whole and its end has not been given.
    Ending,
    /// The end has been given.
    Done,
}

/// What one step of the reader came to.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Step {
    /// It needs more input.
    Wait,
    /// It took bytes or moved on, and has nothing to give yet.
    On,
    /// It found something.
    Give(Event),
    /// The message has ended.
    End,
}

/// What the lines read so far say about the message and its framing.
#[derive(Clone, Copy, Debug)]
struct Reader {
    side: Side,
    state: State,
    version: Version,
    status: u16,
    length: Option<u64>,
    /// A Transfer-Encoding field has been read.
    coded: bool,
    codings: Codings,
    options: Options,
    hosts: u8,
}

impl Reader {
    const fn new(side: Side) -> Self {
        Reader {
            side,
            state: State::Start,
            version: Version::Http11,
            status: 0,
            length: None,
            coded: false,
            codings: Codings {
                named: false,
                chunked: false,
                other: false,
            },
            options: Options {
                close: false,
                keep_alive: false,
            },
            hosts: 0,
        }
    }

    /// Whether the reader is at or inside a line. Otherwise it is in a
    /// body or at the end of the message.
    const fn in_a_line(&self) -> bool {
        matches!(
            self.state,
            State::Start | State::Fields | State::ChunkSize | State::Trailers
        )
    }

    /// One step outside a line: takes the bytes of `more` that belong to
    /// the body or end a chunk. `more` starts `used` bytes into the input.
    fn body(&mut self, more: &[u8], used: usize) -> Result<(usize, Step), Error> {
        match self.state {
            State::Ending => {
                self.state = State::Done;
                Ok((0, Step::End))
            }
            State::Length(left) | State::ChunkData(left) => {
                let take = match usize::try_from(left) {
                    Ok(left) => left.min(more.len()),
                    Err(_) => more.len(),
                };
                let left = left.saturating_sub(take as u64);
                self.state = match (self.state, left) {
                    (State::Length(_), 0) => State::Ending,
                    (State::Length(_), left) => State::Length(left),
                    (_, 0) => State::ChunkCr,
                    (_, left) => State::ChunkData(left),
                };
                Ok(match (take, left) {
                    (0, 0) => (0, Step::On),
                    (0, _) => (0, Step::Wait),
                    _ => {
                        let body = Span {
                            start: used,
                            end: used.saturating_add(take),
                        };
                        (take, Step::Give(Event::Body(body)))
                    }
                })
            }
            State::ToEnd if !more.is_empty() => {
                let body = Span {
                    start: used,
                    end: used.saturating_add(more.len()),
                };
                Ok((more.len(), Step::Give(Event::Body(body))))
            }
            State::ChunkCr | State::ChunkLf => {
                let Some(&byte) = more.first() else {
                    return Ok((0, Step::Wait));
                };
                self.state = match (self.state, byte) {
                    (State::ChunkCr, b'\r') => State::ChunkLf,
                    (State::ChunkLf, b'\n') => State::ChunkSize,
                    _ => return Err(Error::ChunkEnding),
                };
                Ok((1, Step::On))
            }
            _ => Ok((0, Step::Wait)),
        }
    }

    /// Reads one line, without its LF. `text` is the handle of the line.
    fn line(&mut self, line: &[u8], text: Text) -> Result<Option<Event>, Error> {
        let Some((b'\r', line)) = line.split_last() else {
            return Err(Error::LineEnding);
        };
        let part = |span: Span| text.part(span.start, span.end);
        match self.state {
            State::Start => self.start(line, text),
            State::Fields if line.is_empty() => self.head().map(Some),
            State::Fields => {
                let (name, value) = syntax::field_line(line)?;
                if let (Some(name), Some(value)) = (name.of(line), value.of(line)) {
                    self.field(name, value)?;
                }
                Ok(Some(Event::Field {
                    name: part(name),
                    value: part(value),
                }))
            }
            State::ChunkSize => {
                self.state = match syntax::chunk_size(line)? {
                    0 => State::Trailers,
                    size => State::ChunkData(size),
                };
                Ok(None)
            }
            State::Trailers if line.is_empty() => {
                self.state = State::Ending;
                Ok(None)
            }
            State::Trailers => {
                let (name, value) = syntax::field_line(line).map_err(|_| Error::Trailer)?;
                Ok(Some(Event::Trailer {
                    name: part(name),
                    value: part(value),
                }))
            }
            _ => Ok(None),
        }
    }

    /// Reads the start line. Empty lines before a request line are
    /// ignored (RFC 9112 section 2.2).
    fn start(&mut self, line: &[u8], text: Text) -> Result<Option<Event>, Error> {
        let part = |span: Span| text.part(span.start, span.end);
        let event = match self.side {
            Side::Request if line.is_empty() => return Ok(None),
            Side::Request => {
                let (method, target, version) = syntax::request_line(line)?;
                self.version = version;
                Event::Request {
                    method: part(method),
                    target: part(target),
                    version,
                }
            }
            Side::Response(_) if line.is_empty() => return Err(Error::StartLine),
            Side::Response(_) => {
                let (version, status, reason) = syntax::status_line(line)?;
                self.version = version;
                self.status = status;
                Event::Status {
                    version,
                    status,
                    reason: part(reason),
                }
            }
        };
        self.state = State::Fields;
        Ok(Some(event))
    }

    /// Takes in a field that frames the body, says whether the connection
    /// goes on, or names the host.
    fn field(&mut self, name: &[u8], value: &[u8]) -> Result<(), Error> {
        if name.eq_ignore_ascii_case(b"content-length") {
            if self.coded {
                return Err(Error::TransferEncodingAndContentLength);
            }
            syntax::content_length(value, &mut self.length)
        } else if name.eq_ignore_ascii_case(b"transfer-encoding") {
            if self.length.is_some() {
                return Err(Error::TransferEncodingAndContentLength);
            }
            if self.version == Version::Http10 {
                return Err(Error::Http10TransferEncoding);
            }
            self.coded = true;
            syntax::transfer_encoding(value, &mut self.codings)
        } else if name.eq_ignore_ascii_case(b"connection") {
            syntax::connection(value, &mut self.options)
        } else if self.side == Side::Request && name.eq_ignore_ascii_case(b"host") {
            self.hosts = self.hosts.saturating_add(1);
            if self.hosts > 1 || !(value.is_empty() || syntax::valid_authority(value, false)) {
                return Err(Error::Host);
            }
            Ok(())
        } else {
            Ok(())
        }
    }

    /// The head has ended: how the body is framed (RFC 9112 section 6.3).
    fn head(&mut self) -> Result<Event, Error> {
        if self.coded && !self.codings.named {
            return Err(Error::TransferEncoding);
        }
        let framing = match self.side {
            Side::Request => {
                if self.version == Version::Http11 && self.hosts != 1 {
                    return Err(Error::Host);
                }
                if !self.codings.named {
                    self.length.map_or(Framing::Empty, Framing::Length)
                } else if !self.codings.chunked {
                    return Err(Error::RequestTransferEncoding);
                } else if self.codings.other {
                    return Err(Error::UnsupportedTransferCoding);
                } else {
                    Framing::Chunked
                }
            }
            Side::Response(method) => {
                let bodiless = self.status < 200
                    || matches!(self.status, 204 | 304)
                    || method == Method::Head
                    || (method == Method::Connect && matches!(self.status, 200..=299));
                if bodiless {
                    Framing::Empty
                } else if self.codings.chunked {
                    Framing::Chunked
                } else if self.codings.named {
                    Framing::Close
                } else {
                    self.length.map_or(Framing::Close, Framing::Length)
                }
            }
        };
        self.state = match framing {
            Framing::Empty | Framing::Length(0) => State::Ending,
            Framing::Length(length) => State::Length(length),
            Framing::Chunked => State::ChunkSize,
            Framing::Close => State::ToEnd,
        };
        let close = self.options.close
            || (self.version == Version::Http10 && !self.options.keep_alive)
            || framing == Framing::Close;
        Ok(Event::Head { framing, close })
    }
}

/// Reads HTTP/1 messages of one kind, requests or responses, one message
/// at a time. A line may have up to `CAP` bytes, its CR among them.
#[derive(Clone, Copy, Debug)]
pub struct Message<const CAP: usize> {
    lines: Until<b'\n', CAP>,
    /// The line reader holds a line that has been read.
    stale: bool,
    reader: Reader,
}

impl<const CAP: usize> Message<CAP> {
    /// A reader at the start of a request.
    pub const fn request() -> Self {
        Message {
            lines: Until::new(),
            stale: false,
            reader: Reader::new(Side::Request),
        }
    }

    /// A reader at the start of a response to a request with `method`.
    pub const fn response(method: Method) -> Self {
        Message {
            lines: Until::new(),
            stale: false,
            reader: Reader::new(Side::Response(method)),
        }
    }

    /// Says which method the next response answers. Call it after a reset,
    /// before the response is fed.
    pub fn answers(&mut self, method: Method) {
        if let Side::Response(_) = self.reader.side {
            self.reader.side = Side::Response(method);
        }
    }

    /// The bytes the reader keeps: what the texts of an event are read
    /// with. They stay until the next call.
    pub fn held(&self) -> &[u8] {
        self.lines.held()
    }

    /// One step inside a line: takes bytes of `more` up to the end of the
    /// line, and reads the line if it is whole. `more` starts `used` bytes
    /// into the input.
    fn line(&mut self, more: &[u8], used: usize) -> Result<(usize, Step), Error> {
        if self.stale {
            self.lines.reset();
            self.stale = false;
        }
        let (count, fed) = self.lines.feed(more).map_err(|error| match error {
            LineError::Long => Error::LineTooLong,
            LineError::Cut => Error::Cut,
        })?;
        let Fed::Last(text) = fed else {
            return Ok((count, Step::Wait));
        };
        self.stale = true;
        let line = text.of(self.lines.held(), more).ok_or(Error::LineTooLong)?;
        Ok(match self.reader.line(line, text.shifted(used))? {
            Some(event) => (count, Step::Give(event)),
            None => (count, Step::On),
        })
    }
}

impl<const CAP: usize> Parse for Message<CAP> {
    type Out<'a> = Event;
    type Error = Error;

    fn feed(&mut self, input: &[u8]) -> Result<(usize, Fed<Event>), Error> {
        let mut used = 0usize;
        loop {
            let more = rest(input, used);
            let (count, step) = if self.reader.in_a_line() {
                self.line(more, used)?
            } else {
                self.reader.body(more, used)?
            };
            used = used.saturating_add(count);
            match step {
                Step::On => {}
                Step::Wait => return Ok((used, Fed::Nothing)),
                Step::Give(event) => return Ok((used, Fed::More(event))),
                Step::End => return Ok((used, Fed::Last(Event::End))),
            }
        }
    }

    fn end(&mut self) -> Result<Option<Event>, Error> {
        match self.reader.state {
            State::Done => Ok(None),
            State::Start if self.stale || self.lines.held().is_empty() => Ok(None),
            State::ToEnd | State::Ending => {
                self.reader.state = State::Done;
                Ok(Some(Event::End))
            }
            _ => Err(Error::Cut),
        }
    }

    fn reset(&mut self) {
        self.lines.reset();
        self.stale = false;
        self.reader = Reader::new(self.reader.side);
    }
}

/// The length of a version in a start line.
const VERSION_LEN: usize = Version::Http11.as_bytes().len();

/// The span of `len` bytes that begins `after` bytes past position `from`.
fn span_past(from: usize, after: usize, len: usize) -> Span {
    let start = from.saturating_add(after);
    Span {
        start,
        end: start.saturating_add(len),
    }
}

/// Shows a field line as a group of its name and its value.
fn show_field<V: View>(
    group: &'static str,
    (name, value): (Text, Text),
    held: &[u8],
    place: Place<'_>,
    view: &mut V,
) {
    view.open(Name::Is(group), place.at);
    let (span, text) = place.text(name, held);
    view.field(Name::Is("name"), span, text);
    let (span, text) = place.text(value, held);
    view.field(Name::Is("value"), span, text);
    view.close();
}

/// Each event is shown on the bytes it was read from: a start line or a
/// field line as a group with its parts inside, the end of the head as
/// how the body is framed, and a piece of the body as its bytes. A line
/// that was cut across inputs is in none of them whole, so each of its
/// parts is placed on all the bytes of the line that the viewer has.
impl<const CAP: usize> Show for Message<CAP> {
    fn show<V: View>(&self, found: &Event, place: Place<'_>, view: &mut V) {
        let held = self.held();
        let at = place.at;
        match *found {
            Event::Request {
                method,
                target,
                version,
            } => {
                view.open(Name::Is("request line"), at);
                let (span, text) = place.text(method, held);
                view.field(Name::Is("method"), span, text);
                let (span, text) = place.text(target, held);
                view.field(Name::Is("target"), span, text);
                // The version comes one space after the target.
                let span = if target.is_held() {
                    at
                } else {
                    span_past(span.end, 1, VERSION_LEN)
                };
                view.field(Name::Is("version"), span, Value::Text(version.as_bytes()));
                view.close();
            }
            Event::Status {
                version,
                status,
                reason,
            } => {
                view.open(Name::Is("status line"), at);
                // The line starts with the version, and the status code is
                // the three digits one space after it.
                let whole = !reason.is_held();
                let span = |after: usize, len: usize| {
                    if whole {
                        span_past(at.start, after, len)
                    } else {
                        at
                    }
                };
                view.field(
                    Name::Is("version"),
                    span(0, VERSION_LEN),
                    Value::Text(version.as_bytes()),
                );
                view.field(
                    Name::Is("status"),
                    span(VERSION_LEN.saturating_add(1), 3),
                    Value::Number(status.into()),
                );
                let (span, text) = place.text(reason, held);
                view.field(Name::Is("reason"), span, text);
                view.close();
            }
            Event::Field { name, value } => {
                show_field("field", (name, value), held, place, view);
            }
            Event::Trailer { name, value } => {
                show_field("trailer field", (name, value), held, place, view);
            }
            Event::Head { framing, close } => {
                view.open(Name::Is("end of head"), at);
                let (word, length) = match framing {
                    Framing::Empty => ("no body", None),
                    Framing::Length(length) => ("content length", Some(length)),
                    Framing::Chunked => ("chunked", None),
                    Framing::Close => ("to the end of the connection", None),
                };
                view.field(Name::Is("body"), at, Value::Word(word));
                if let Some(length) = length {
                    view.field(Name::Is("length"), at, Value::Number(length.into()));
                }
                view.field(Name::Is("close"), at, Value::Flag(close));
                view.close();
            }
            Event::Body(body) => {
                let span = place.span(body);
                view.field(Name::Is("body"), span, place.bytes(span));
            }
            Event::End => {}
        }
    }
}

#[cfg(test)]
mod tests {
    use core::fmt::Debug;
    use std::borrow::ToOwned;
    use std::string::String;
    use std::vec::Vec;

    use fictionet_codec::emit::PutBytes;

    use super::emit::tests::written;
    use super::*;
    use crate::drive::{Token, Varied, run, same_however_cut};

    fn mark(value: impl Debug) -> Token {
        Token::Mark(format!("{value:?}"))
    }

    fn text(bytes: &[u8]) -> String {
        String::from_utf8_lossy(bytes).into_owned()
    }

    // What the tests expect of a reader, written by hand in the form
    // `note` gives events in.
    fn request(method: &str, target: &str, version: Version) -> Token {
        mark(("request", method, target, version))
    }

    fn status(version: Version, status: u16, reason: &str) -> Token {
        mark(("status", version, status, reason))
    }

    fn field(name: &str, value: &str) -> Token {
        mark(("field", name, value))
    }

    fn trailer(name: &str, value: &str) -> Token {
        mark(("trailer", name, value))
    }

    fn head(framing: Framing, close: bool) -> Token {
        mark(("head", framing, close))
    }

    fn body(bytes: &[u8]) -> Token {
        Token::Data(bytes.to_vec())
    }

    fn end() -> Token {
        mark("end")
    }

    /// An event as a token: each text as the bytes its handle points at,
    /// and each piece of the body as its bytes.
    fn note<const CAP: usize>(
        reader: &Message<CAP>,
        input: &[u8],
        event: Event,
        last: bool,
        tokens: &mut Vec<Token>,
    ) {
        let read = |handle: Text| {
            text(
                handle
                    .of(reader.held(), input)
                    .expect("a handle is read with its reader and its input"),
            )
        };
        assert_eq!(last, event == Event::End, "only the end is the last output");
        tokens.push(match event {
            Event::Request {
                method,
                target,
                version,
            } => request(&read(method), &read(target), version),
            Event::Status {
                version,
                status: code,
                reason,
            } => status(version, code, &read(reason)),
            Event::Field { name, value } => field(&read(name), &read(value)),
            Event::Head { framing, close } => head(framing, close),
            Event::Body(span) => body(span.of(input).expect("a span of its input")),
            Event::Trailer { name, value } => trailer(&read(name), &read(value)),
            Event::End => end(),
        });
    }

    /// What a reader of requests finds in `bytes`, checked to be the same
    /// however the bytes are cut.
    fn requests(bytes: &[u8]) -> Result<Vec<Token>, Error> {
        same_however_cut(Message::<128>::request, bytes, note)
    }

    /// The same for a reader of responses to `method`.
    fn responses(method: Method, bytes: &[u8]) -> Result<Vec<Token>, Error> {
        same_however_cut(|| Message::<128>::response(method), bytes, note)
    }

    /// A request with one Host field and the fields and body given.
    fn get(fields: &str, rest: &str) -> Vec<u8> {
        format!("GET / HTTP/1.1\r\nHost: a.test\r\n{fields}\r\n{rest}").into_bytes()
    }

    /// The error a request with these fields is refused with.
    fn refused(fields: &str) -> Option<Error> {
        requests(&get(fields, "")).err()
    }

    /// The framing a request with these fields has.
    fn framing_of(fields: &str, rest: &str) -> Option<Framing> {
        let tokens = requests(&get(fields, rest)).ok()?;
        [Framing::Empty, Framing::Chunked]
            .into_iter()
            .chain((0..64).map(Framing::Length))
            .find(|&framing| tokens.contains(&head(framing, false)))
    }

    #[test]
    fn http1_a_long_pipeline_split_at_every_position_gives_the_same_events() {
        let mut varied = Varied(52);
        let mut stream = Vec::new();
        let mut want = Vec::new();
        use Version::{Http10, Http11};

        stream.extend(b"GET /index.html HTTP/1.1\r\nHost: plc.test\r\nAccept: */*\r\n\r\n");
        want.extend([
            request("GET", "/index.html", Http11),
            field("Host", "plc.test"),
            field("Accept", "*/*"),
            head(Framing::Empty, false),
            end(),
        ]);

        // Empty lines before a request line are ignored.
        let payload = varied.bytes(300);
        stream.extend(b"\r\n\r\nPOST /upload?kind=raw HTTP/1.1\r\nhOsT:\t [2001:db8::1]:8080 \r\n");
        stream.extend(b"Content-Length: 300\r\nX-Empty:\r\n\r\n");
        stream.extend(&payload);
        want.extend([
            request("POST", "/upload?kind=raw", Http11),
            field("hOsT", "[2001:db8::1]:8080"),
            field("Content-Length", "300"),
            field("X-Empty", ""),
            head(Framing::Length(300), false),
            body(&payload),
            end(),
        ]);

        // A chunked body with extensions and a trailer section. The bytes
        // of the chunks look like the start of another request.
        let first = b"GET /smuggled HTTP/1.1\r\n\r\n";
        let second = varied.bytes(0x123);
        stream.extend(b"PUT http://plc.test:8080/state HTTP/1.1\r\nHost: plc.test:8080\r\n");
        stream.extend(b"Transfer-Encoding: chunked\r\nTrailer: Digest\r\n\r\n");
        stream.extend(format!("{:x};name=value\r\n", first.len()).as_bytes());
        stream.extend(first);
        stream.extend(b"\r\n123 ; a ; b=\"c\"\r\n");
        stream.extend(&second);
        stream.extend(b"\r\n000\r\nDigest: sha-256=abc\r\nX-Last:  1 \r\n\r\n");
        want.extend([
            request("PUT", "http://plc.test:8080/state", Http11),
            field("Host", "plc.test:8080"),
            field("Transfer-Encoding", "chunked"),
            field("Trailer", "Digest"),
            head(Framing::Chunked, false),
            body(&[&first[..], &second[..]].concat()),
            trailer("Digest", "sha-256=abc"),
            trailer("X-Last", "1"),
            end(),
        ]);

        stream.extend(b"OPTIONS * HTTP/1.1\r\nHost:\r\nContent-Length: 0\r\n\r\n");
        want.extend([
            request("OPTIONS", "*", Http11),
            field("Host", ""),
            field("Content-Length", "0"),
            head(Framing::Length(0), false),
            end(),
        ]);

        stream.extend(b"CONNECT plc.test:443 HTTP/1.1\r\nHost: plc.test:443\r\n\r\n");
        want.extend([
            request("CONNECT", "plc.test:443", Http11),
            field("Host", "plc.test:443"),
            head(Framing::Empty, false),
            end(),
        ]);

        // HTTP/1.0 needs no Host and closes unless told to keep on.
        stream.extend(b"GET /old HTTP/1.0\r\nConnection: Keep-Alive\r\n\r\n");
        want.extend([
            request("GET", "/old", Http10),
            field("Connection", "Keep-Alive"),
            head(Framing::Empty, false),
            end(),
        ]);
        stream.extend(b"GET /last HTTP/1.0\r\n\r\n");
        want.extend([
            request("GET", "/last", Http10),
            head(Framing::Empty, true),
            end(),
        ]);

        assert!(stream.len() > 1000);
        assert_eq!(requests(&stream), Ok(want));
    }

    #[test]
    fn http1_responses_split_at_every_position_give_the_same_events() {
        let mut varied = Varied(53);
        let mut stream = Vec::new();
        let mut want = Vec::new();
        use Version::{Http10, Http11};

        // An interim response, then the final one to the same request.
        stream.extend(b"HTTP/1.1 100 Continue\r\n\r\n");
        want.extend([
            status(Http11, 100, "Continue"),
            head(Framing::Empty, false),
            end(),
        ]);
        let page = varied.bytes(77);
        stream.extend(b"HTTP/1.1 200 OK\r\nContent-Length: 77\r\nServer: plc\r\n\r\n");
        stream.extend(&page);
        want.extend([
            status(Http11, 200, "OK"),
            field("Content-Length", "77"),
            field("Server", "plc"),
            head(Framing::Length(77), false),
            body(&page),
            end(),
        ]);

        stream.extend(b"HTTP/1.1 204 \r\nContent-Length: 5\r\n\r\n");
        want.extend([
            status(Http11, 204, ""),
            field("Content-Length", "5"),
            head(Framing::Empty, false),
            end(),
        ]);

        let chunk = varied.bytes(40);
        stream.extend(b"HTTP/1.1 404 Not Found\r\nTransfer-Encoding: gzip, chunked\r\n\r\n");
        stream.extend(b"28\r\n");
        stream.extend(&chunk);
        stream.extend(b"\r\n0\r\n\r\n");
        want.extend([
            status(Http11, 404, "Not Found"),
            field("Transfer-Encoding", "gzip, chunked"),
            head(Framing::Chunked, false),
            body(&chunk),
            end(),
        ]);

        // A reason phrase may be left out with its space.
        stream.extend(b"HTTP/1.1 304\r\nETag: \"x\"\r\n\r\n");
        want.extend([
            status(Http11, 304, ""),
            field("ETag", "\"x\""),
            head(Framing::Empty, false),
            end(),
        ]);

        // Neither a length nor chunked: the body runs to the end of the
        // connection, and the end comes when the input is over.
        let tail = varied.bytes(120);
        stream.extend(b"HTTP/1.0 200 OK\r\nContent-Type: text/plain\r\n\r\n");
        stream.extend(&tail);
        want.extend([
            status(Http10, 200, "OK"),
            field("Content-Type", "text/plain"),
            head(Framing::Close, true),
            body(&tail),
            end(),
        ]);

        assert_eq!(responses(Method::Other, &stream), Ok(want));
    }

    #[test]
    fn http1_a_body_to_the_end_ends_only_when_the_input_is_over() {
        let mut reader = Message::<64>::response(Method::Other);
        let input = b"HTTP/1.1 200 OK\r\n\r\nsome";
        let mut at = 0;
        let mut pieces = 0;
        while at < input.len() {
            let (used, fed) = reader.feed(&input[at..]).expect("a response");
            assert!(!fed.is_last());
            pieces += usize::from(matches!(fed, Fed::More(Event::Body(_))));
            at += used;
        }
        assert_eq!(pieces, 1);
        assert_eq!(reader.feed(b""), Ok((0, Fed::Nothing)));
        assert_eq!(reader.end(), Ok(Some(Event::End)));
        assert_eq!(reader.end(), Ok(None));
        assert_eq!(reader.feed(b"more"), Ok((0, Fed::Nothing)));
    }

    #[test]
    fn http1_the_end_of_input_inside_a_message_is_an_error_and_between_two_is_not() {
        let message = get("Content-Length: 3\r\n", "abc");
        for cut in 0..=message.len() {
            let found = run(&mut Message::<128>::request(), &[&message[..cut]], note);
            if cut == 0 || cut == message.len() {
                assert!(found.is_ok(), "cut at {cut}");
            } else {
                assert_eq!(found, Err(Error::Cut), "cut at {cut}");
            }
        }
        // Empty lines before a request are not the start of one.
        assert_eq!(requests(b"\r\n\r\n"), Ok(vec![]));
    }

    #[test]
    fn http1_what_the_writers_write_the_reader_reads_back() {
        let mut varied = Varied(54);
        let one = varied.bytes(33);
        let two = varied.bytes(5);
        let mut wire = Vec::new();
        wire.extend(written(
            PutRequestLine::new(b"POST", b"/a/b?c", Version::Http11).expect("a line"),
        ));
        for (name, value) in [
            (&b"Host"[..], &b"plc.test"[..]),
            (b"Transfer-Encoding", b"chunked"),
            (b"X-Bytes", b"\xffa\tb"),
        ] {
            wire.extend(written(PutField::new(name, value).expect("a field")));
        }
        wire.extend(written(PutBytes::new(HEAD_END)));
        wire.extend(written(PutChunk::new(&one).expect("a chunk")));
        wire.extend(written(PutChunk::new(&two).expect("a chunk")));
        wire.extend(written(PutBytes::new(LAST_CHUNK)));
        wire.extend(written(PutField::new(b"Checked", b"yes").expect("a field")));
        wire.extend(written(PutBytes::new(HEAD_END)));
        assert_eq!(
            requests(&wire),
            Ok(vec![
                request("POST", "/a/b?c", Version::Http11),
                field("Host", "plc.test"),
                field("Transfer-Encoding", "chunked"),
                field("X-Bytes", &text(b"\xffa\tb")),
                head(Framing::Chunked, false),
                body(&[&one[..], &two[..]].concat()),
                trailer("Checked", "yes"),
                end(),
            ])
        );

        let mut wire = Vec::new();
        wire.extend(written(
            PutStatusLine::new(Version::Http10, 503, b"Try Later").expect("a line"),
        ));
        wire.extend(written(
            PutField::new(b"Content-Length", b"33").expect("a field"),
        ));
        wire.extend(written(PutBytes::new(HEAD_END)));
        wire.extend(&one);
        assert_eq!(
            responses(Method::Other, &wire),
            Ok(vec![
                status(Version::Http10, 503, "Try Later"),
                field("Content-Length", "33"),
                head(Framing::Length(33), true),
                body(&one),
                end(),
            ])
        );
    }

    #[test]
    fn http1_a_content_length_is_the_count_of_body_bytes_before_the_next_message() {
        for length in [0usize, 1, 2, 57] {
            let mut stream = get(&format!("Content-Length: {length}\r\n"), "");
            stream.extend(vec![b'x'; length]);
            let boundary = stream.len();
            stream.extend(get("", ""));
            let tokens = requests(&stream).expect("two requests");
            let first_end = tokens.iter().position(|token| *token == end());
            let bodies: Vec<&Token> = tokens
                .iter()
                .filter(|token| matches!(token, Token::Data(_)))
                .collect();
            if length == 0 {
                assert!(bodies.is_empty());
            } else {
                assert_eq!(bodies, [&body(&vec![b'x'; length])]);
            }
            assert_eq!(tokens.iter().filter(|token| **token == end()).count(), 2);
            assert!(first_end.is_some_and(|at| at < tokens.len() - 1));

            // The first message ends exactly where its body does.
            let mut reader = Message::<128>::request();
            let mut at = 0;
            loop {
                let (used, fed) = reader.feed(&stream[at..]).expect("a request");
                at += used;
                if fed.is_last() {
                    break;
                }
            }
            assert_eq!(at, boundary);
        }
    }

    #[test]
    fn http1_a_line_ends_in_crlf_and_nothing_else() {
        // A bare LF, in each kind of line.
        assert_eq!(
            requests(b"GET / HTTP/1.1\nHost: a\r\n\r\n").err(),
            Some(Error::LineEnding)
        );
        assert_eq!(
            requests(b"GET / HTTP/1.1\r\nHost: a\n\r\n").err(),
            Some(Error::LineEnding)
        );
        assert_eq!(
            requests(b"GET / HTTP/1.1\r\nHost: a\r\n\n").err(),
            Some(Error::LineEnding)
        );
        assert_eq!(
            requests(&get("Transfer-Encoding: chunked\r\n", "1\nx\r\n0\r\n\r\n")).err(),
            Some(Error::LineEnding)
        );
        assert_eq!(
            requests(&get("Transfer-Encoding: chunked\r\n", "0\r\n\n")).err(),
            Some(Error::LineEnding)
        );
        // A bare CR inside a line is not the end of it.
        assert_eq!(
            requests(b"GET / HTTP/1.1\r\nHost: a\rX: y\r\n\r\n").err(),
            Some(Error::Field)
        );
        assert_eq!(
            requests(b"GET /\r HTTP/1.1\r\n\r\n").err(),
            Some(Error::StartLine)
        );
        // An empty line before a status line is not ignored.
        assert_eq!(
            responses(Method::Other, b"\r\nHTTP/1.1 200 OK\r\n\r\n").err(),
            Some(Error::StartLine)
        );
    }

    #[test]
    fn http1_a_line_longer_than_the_scratch_is_refused_however_cut() {
        let line = |path: usize| format!("GET /{} HTTP/1.1\r", "a".repeat(path));
        let message = |path: usize| format!("{}\nHost: a\r\n\r\n", line(path)).into_bytes();
        // A line and its CR that fill the scratch are read. One byte more
        // is refused.
        assert_eq!(line(25).len(), 40);
        let found = same_however_cut(Message::<40>::request, &message(25), note);
        assert!(found.is_ok());
        let found = same_however_cut(Message::<40>::request, &message(26), note);
        assert_eq!(found.err(), Some(Error::LineTooLong));
    }

    #[test]
    fn http1_a_request_line_is_a_method_a_target_and_a_version_one_space_apart() {
        for line in [
            "GET  / HTTP/1.1",
            " GET / HTTP/1.1",
            "GET / HTTP/1.1 ",
            "GET /",
            "GET",
            "GET / HTTP/1.1 x",
            "G(T / HTTP/1.1",
            "GET /a\tb HTTP/1.1",
            "GET /a#b HTTP/1.1",
            "GET example.test HTTP/1.1",
            "GET * HTTP/1.1",
            "CONNECT / HTTP/1.1",
            "CONNECT a.test HTTP/1.1",
            "CONNECT a.test:99999 HTTP/1.1",
            "GET ftp://a.test/ HTTP/1.1",
            "GET http:///path HTTP/1.1",
            "GET http://user@a.test/ HTTP/1.1",
            "GET http://[::1/ HTTP/1.1",
            "GET http://[1::2::3]/ HTTP/1.1",
        ] {
            let bytes = format!("{line}\r\nHost: a.test\r\n\r\n");
            assert_eq!(
                requests(bytes.as_bytes()).err(),
                Some(Error::StartLine),
                "{line:?}"
            );
        }
        for line in [
            "GET / HTTP/1.1",
            "OPTIONS * HTTP/1.1",
            "CONNECT a.test:443 HTTP/1.1",
            "CONNECT [::1]:443 HTTP/1.1",
            "GET http://a.test HTTP/1.1",
            "GET HTTPS://a.test:8443/x?y HTTP/1.1",
            "GET http://[2001:db8::7]/ HTTP/1.1",
            "GET http://[::ffff:192.0.2.1]:80/ HTTP/1.1",
            "M-SEARCH /a%20b?c=d&e HTTP/1.1",
        ] {
            let bytes = format!("{line}\r\nHost: a.test\r\n\r\n");
            assert!(requests(bytes.as_bytes()).is_ok(), "{line:?}");
        }
        for version in [
            "HTTP/1.2",
            "HTTP/2.0",
            "http/1.1",
            "HTTP/1.10",
            "HTTP/01.1",
            "",
        ] {
            let bytes = format!("GET / {version}\r\nHost: a.test\r\n\r\n");
            assert_eq!(
                requests(bytes.as_bytes()).err(),
                Some(Error::Version),
                "{version:?}"
            );
        }
    }

    #[test]
    fn http1_a_status_line_has_three_digits_from_100_to_599() {
        for line in [
            "HTTP/1.1 99 Low",
            "HTTP/1.1 600 High",
            "HTTP/1.1 2000 Long",
            "HTTP/1.1 20 Short",
            "HTTP/1.1 2x0 OK",
            "HTTP/1.1  200 OK",
            "HTTP/1.1 200OK",
            "HTTP/1.1 +20 OK",
            "HTTP/1.1 200 O\0K",
        ] {
            let bytes = format!("{line}\r\n\r\n");
            assert_eq!(
                responses(Method::Other, bytes.as_bytes()).err(),
                Some(Error::StartLine),
                "{line:?}"
            );
        }
        assert_eq!(
            responses(Method::Other, b"HTTP/2 200 OK\r\n\r\n").err(),
            Some(Error::Version)
        );
        for code in [100u16, 199, 200, 599] {
            let bytes = format!("HTTP/1.1 {code} Fine Then\r\nContent-Length: 0\r\n\r\n");
            let tokens = responses(Method::Other, bytes.as_bytes()).expect("a response");
            assert_eq!(tokens[0], status(Version::Http11, code, "Fine Then"));
        }
    }

    #[test]
    fn http1_a_field_is_a_token_a_colon_and_a_value_without_controls() {
        for fields in [
            "Bad Name: x\r\n",
            "Name : x\r\n",
            ": x\r\n",
            "NoColon\r\n",
            "Na(me: x\r\n",
            "Name: a\0b\r\n",
            "Name: a\x7fb\r\n",
            // A folded line (RFC 9112 section 5.2).
            "Name: a\r\n b\r\n",
            "Name: a\r\n\tb\r\n",
        ] {
            assert_eq!(refused(fields), Some(Error::Field), "{fields:?}");
        }
        // The value loses the spaces and tabs around it and keeps the rest.
        let tokens = requests(&get("Name:\t  a \t b\t \r\nOther:x\r\n", "")).expect("a request");
        assert!(tokens.contains(&field("Name", "a \t b")));
        assert!(tokens.contains(&field("Other", "x")));
    }

    #[test]
    fn http1_a_request_has_exactly_one_host_that_is_an_authority() {
        let with = |fields: &str| {
            let bytes = format!("GET / HTTP/1.1\r\n{fields}\r\n");
            requests(bytes.as_bytes()).err()
        };
        assert_eq!(with(""), Some(Error::Host));
        assert_eq!(with("Host: a\r\nHost: a\r\n"), Some(Error::Host));
        for host in [
            "a b", "a/b", "user@a", "a:b", "a:99999", "[::1", "a,b", "[::1]x",
        ] {
            assert_eq!(
                with(&format!("Host: {host}\r\n")),
                Some(Error::Host),
                "{host}"
            );
        }
        for host in [
            "",
            "a",
            "a.test:8080",
            "A.Test:",
            "[::1]",
            "[::1]:80",
            "192.0.2.7",
            "a%41",
        ] {
            assert_eq!(with(&format!("Host: {host}\r\n")), None, "{host}");
        }
        // HTTP/1.0 may leave it out, and may not send two.
        assert!(requests(b"GET / HTTP/1.0\r\n\r\n").is_ok());
        assert_eq!(
            requests(b"GET / HTTP/1.0\r\nHost: a\r\nhost: b\r\n\r\n").err(),
            Some(Error::Host)
        );
    }

    #[test]
    fn http1_content_length_is_digits_and_every_value_agrees() {
        for value in [
            "",
            "+5",
            "-5",
            "5x",
            "0x5",
            "5.0",
            "5 5",
            "5,",
            ",5",
            "18446744073709551616",
        ] {
            let fields = format!("Content-Length: {value}\r\n");
            assert_eq!(refused(&fields), Some(Error::ContentLength), "{value:?}");
        }
        for fields in [
            "Content-Length: 5\r\nContent-Length: 6\r\n",
            "Content-Length: 5, 6\r\n",
            "Content-Length: 5\r\ncontent-length: 5, 05, 6\r\n",
        ] {
            assert_eq!(
                refused(fields),
                Some(Error::ConflictingContentLength),
                "{fields:?}"
            );
        }
        // The same number again, in a list or in another field, is one
        // length (RFC 9110 section 8.6).
        for fields in [
            "Content-Length: 5\r\n",
            "Content-Length: 5\r\nCONTENT-LENGTH: 5\r\n",
            "Content-Length: 5 , 5\r\n",
            "Content-Length: 005\r\n",
        ] {
            assert_eq!(
                framing_of(fields, "12345"),
                Some(Framing::Length(5)),
                "{fields:?}"
            );
        }
        let most = format!("Content-Length: {}\r\n", u64::MAX);
        let tokens = run(&mut Message::<128>::request(), &[&get(&most, "")], note);
        assert_eq!(tokens.err(), Some(Error::Cut));
    }

    #[test]
    fn http1_transfer_encoding_with_content_length_is_refused_in_either_order() {
        for fields in [
            "Content-Length: 5\r\nTransfer-Encoding: chunked\r\n",
            "Transfer-Encoding: chunked\r\nContent-Length: 5\r\n",
            "transfer-encoding: chunked\r\nX: y\r\ncontent-length: 0\r\n",
        ] {
            assert_eq!(
                refused(fields),
                Some(Error::TransferEncodingAndContentLength),
                "{fields:?}"
            );
            let response = format!("HTTP/1.1 200 OK\r\n{fields}\r\n");
            assert_eq!(
                responses(Method::Other, response.as_bytes()).err(),
                Some(Error::TransferEncodingAndContentLength)
            );
        }
    }

    #[test]
    fn http1_chunked_is_the_last_coding_and_comes_once() {
        for (fields, error) in [
            (
                "Transfer-Encoding: chunked, gzip\r\n",
                Error::ChunkedNotLast,
            ),
            (
                "Transfer-Encoding: chunked, chunked\r\n",
                Error::ChunkedNotLast,
            ),
            (
                "Transfer-Encoding: chunked\r\nTransfer-Encoding: chunked\r\n",
                Error::ChunkedNotLast,
            ),
            (
                "Transfer-Encoding: chunked\r\nTransfer-Encoding: gzip\r\n",
                Error::ChunkedNotLast,
            ),
            (
                "Transfer-Encoding: gzip\r\n",
                Error::RequestTransferEncoding,
            ),
            (
                "Transfer-Encoding: xchunked\r\n",
                Error::RequestTransferEncoding,
            ),
            (
                "Transfer-Encoding: gzip, chunked\r\n",
                Error::UnsupportedTransferCoding,
            ),
            ("Transfer-Encoding:\r\n", Error::TransferEncoding),
            ("Transfer-Encoding: , ,\r\n", Error::TransferEncoding),
            (
                "Transfer-Encoding: chunked;q=1\r\n",
                Error::TransferEncoding,
            ),
            (
                "Transfer-Encoding: \"chunked\"\r\n",
                Error::TransferEncoding,
            ),
            ("Transfer-Encoding: chunked x\r\n", Error::TransferEncoding),
        ] {
            assert_eq!(refused(fields), Some(error), "{fields:?}");
        }
        for fields in [
            "Transfer-Encoding: chunked\r\n",
            "Transfer-Encoding: CHUNKED\r\n",
            "transfer-encoding:\t, chunked ,\r\n",
            "Transfer-Encoding:\r\nTransfer-Encoding: Chunked\r\n",
        ] {
            assert_eq!(
                framing_of(fields, "0\r\n\r\n"),
                Some(Framing::Chunked),
                "{fields:?}"
            );
        }
        // HTTP/1.0 has no transfer codings (RFC 9112 section 6.1).
        assert_eq!(
            requests(b"POST / HTTP/1.0\r\nTransfer-Encoding: chunked\r\n\r\n0\r\n\r\n").err(),
            Some(Error::Http10TransferEncoding)
        );
        assert_eq!(
            responses(
                Method::Other,
                b"HTTP/1.0 200 OK\r\nTransfer-Encoding: chunked\r\n\r\n"
            )
            .err(),
            Some(Error::Http10TransferEncoding)
        );
    }

    #[test]
    fn http1_a_response_body_is_framed_by_its_status_its_request_and_its_fields() {
        let framing = |method: Method, head_lines: &str| {
            let bytes = format!("{head_lines}\r\n");
            let mut reader = Message::<128>::response(method);
            let mut at = 0;
            loop {
                let (used, fed) = reader.feed(&bytes.as_bytes()[at..]).expect("a head");
                at += used;
                if let Fed::More(Event::Head { framing, close }) = fed {
                    return (framing, close);
                }
            }
        };
        let sized = "Content-Length: 9\r\n";
        let chunked = "Transfer-Encoding: chunked\r\n";
        for (method, head_lines, want) in [
            (
                Method::Other,
                format!("HTTP/1.1 200 OK\r\n{sized}"),
                (Framing::Length(9), false),
            ),
            (
                Method::Other,
                format!("HTTP/1.1 200 OK\r\n{chunked}"),
                (Framing::Chunked, false),
            ),
            (
                Method::Other,
                "HTTP/1.1 200 OK\r\n".to_owned(),
                (Framing::Close, true),
            ),
            // A coding that is not chunked last: the body runs to the end.
            (
                Method::Other,
                "HTTP/1.1 200 OK\r\nTransfer-Encoding: gzip\r\n".to_owned(),
                (Framing::Close, true),
            ),
            // No body, whatever the fields say.
            (
                Method::Other,
                format!("HTTP/1.1 101 Switch\r\n{sized}"),
                (Framing::Empty, false),
            ),
            (
                Method::Other,
                format!("HTTP/1.1 199 Early\r\n{chunked}"),
                (Framing::Empty, false),
            ),
            (
                Method::Other,
                format!("HTTP/1.1 204 None\r\n{sized}"),
                (Framing::Empty, false),
            ),
            (
                Method::Other,
                format!("HTTP/1.1 304 Same\r\n{sized}"),
                (Framing::Empty, false),
            ),
            (
                Method::Head,
                format!("HTTP/1.1 200 OK\r\n{sized}"),
                (Framing::Empty, false),
            ),
            (
                Method::Head,
                format!("HTTP/1.1 404 No\r\n{chunked}"),
                (Framing::Empty, false),
            ),
            (
                Method::Connect,
                format!("HTTP/1.1 200 OK\r\n{sized}"),
                (Framing::Empty, false),
            ),
            (
                Method::Connect,
                format!("HTTP/1.1 299 OK\r\n{chunked}"),
                (Framing::Empty, false),
            ),
            // A refused CONNECT has a body like any other response.
            (
                Method::Connect,
                format!("HTTP/1.1 407 Auth\r\n{sized}"),
                (Framing::Length(9), false),
            ),
        ] {
            assert_eq!(
                framing(method, &head_lines),
                want,
                "{method:?} {head_lines:?}"
            );
        }
        // A reader told the next method reads the next response by it.
        let mut reader = Message::<64>::response(Method::Other);
        reader.answers(Method::Head);
        let (_, first) = reader.feed(b"HTTP/1.1 200 OK\r\n").expect("a status line");
        assert!(matches!(first, Fed::More(Event::Status { .. })));
        let (_, fed) = reader.feed(b"Content-Length: 4\r\n").expect("a field");
        assert!(matches!(fed, Fed::More(Event::Field { .. })));
        let head_end = reader.feed(b"\r\n");
        assert_eq!(
            head_end,
            Ok((
                2,
                Fed::More(Event::Head {
                    framing: Framing::Empty,
                    close: false
                })
            ))
        );
    }

    #[test]
    fn http1_the_connection_closes_when_a_message_says_so() {
        let close = |bytes: &str| {
            let tokens = requests(bytes.as_bytes()).expect("a request");
            let closes = tokens.contains(&head(Framing::Empty, true));
            assert_ne!(closes, tokens.contains(&head(Framing::Empty, false)));
            closes
        };
        assert!(!close("GET / HTTP/1.1\r\nHost: a\r\n\r\n"));
        assert!(close(
            "GET / HTTP/1.1\r\nHost: a\r\nConnection: close\r\n\r\n"
        ));
        assert!(close(
            "GET / HTTP/1.1\r\nHost: a\r\nConnection: x, CLOSE ,y\r\n\r\n"
        ));
        assert!(!close(
            "GET / HTTP/1.1\r\nHost: a\r\nConnection: closed\r\n\r\n"
        ));
        assert!(close("GET / HTTP/1.0\r\n\r\n"));
        assert!(!close("GET / HTTP/1.0\r\nConnection: keep-alive\r\n\r\n"));
        assert!(close(
            "GET / HTTP/1.0\r\nConnection: keep-alive, close\r\n\r\n"
        ));
        assert_eq!(
            requests(b"GET / HTTP/1.1\r\nHost: a\r\nConnection: a b\r\n\r\n").err(),
            Some(Error::Field)
        );
    }

    #[test]
    fn http1_a_chunk_size_is_hex_digits_and_its_bytes_end_in_crlf() {
        let chunked = |rest: &str| requests(&get("Transfer-Encoding: chunked\r\n", rest));
        for (rest, error) in [
            ("\r\n", Error::ChunkSize),
            ("0x5\r\nhello\r\n0\r\n\r\n", Error::ChunkSize),
            (" 5\r\nhello\r\n0\r\n\r\n", Error::ChunkSize),
            ("5 \r\nhello\r\n0\r\n\r\n", Error::ChunkSize),
            ("+5\r\nhello\r\n0\r\n\r\n", Error::ChunkSize),
            ("5g\r\nhello\r\n0\r\n\r\n", Error::ChunkSize),
            (";x\r\n", Error::ChunkSize),
            ("10000000000000000\r\n", Error::ChunkSize),
            ("5;a\0b\r\nhello\r\n0\r\n\r\n", Error::ChunkExtension),
            ("5\r\nhelloX\r\n0\r\n\r\n", Error::ChunkEnding),
            ("5\r\nhello\rX0\r\n\r\n", Error::ChunkEnding),
            ("5\r\nhello\n0\r\n\r\n", Error::ChunkEnding),
            ("0\r\nNot a field\r\n\r\n", Error::Trailer),
            ("0\r\n folded\r\n\r\n", Error::Trailer),
        ] {
            assert_eq!(chunked(rest).err(), Some(error), "{rest:?}");
        }
        for rest in [
            "5\r\nhello\r\n0\r\n\r\n",
            "05\r\nhello\r\n00\r\n\r\n",
            "5;ext\r\nhello\r\n0;last\r\n\r\n",
            "5 \t; ext=\"quoted\"\r\nhello\r\n0\r\n\r\n",
            "a\r\n0123456789\r\nA\r\n0123456789\r\n0\r\n\r\n",
        ] {
            assert!(chunked(rest).is_ok(), "{rest:?}");
        }
        // The largest size is read as a size: the body is then cut short.
        let most = run(
            &mut Message::<128>::request(),
            &[&get(
                "Transfer-Encoding: chunked\r\n",
                "ffffffffffffffff\r\nabc",
            )],
            note,
        );
        assert_eq!(most.err(), Some(Error::Cut));
    }

    /// The head `httparse` reads from `bytes`: the start line and the
    /// fields, in the form `note` gives events in.
    fn by_httparse(bytes: &[u8], is_request: bool) -> Vec<Token> {
        let mut fields = [httparse::EMPTY_HEADER; 32];
        let mut tokens = Vec::new();
        let version = |minor: Option<u8>| match minor {
            Some(0) => Version::Http10,
            _ => Version::Http11,
        };
        if is_request {
            let mut head = httparse::Request::new(&mut fields);
            assert!(head.parse(bytes).expect("a head").is_complete());
            tokens.push(request(
                head.method.expect("a method"),
                head.path.expect("a target"),
                version(head.version),
            ));
            for one in head.headers.iter() {
                tokens.push(field(one.name, &text(one.value)));
            }
        } else {
            let mut head = httparse::Response::new(&mut fields);
            assert!(head.parse(bytes).expect("a head").is_complete());
            tokens.push(status(
                version(head.version),
                head.code.expect("a status"),
                head.reason.expect("a reason"),
            ));
            for one in head.headers.iter() {
                tokens.push(field(one.name, &text(one.value)));
            }
        }
        tokens
    }

    #[test]
    fn http1_agrees_with_httparse_on_heads_and_chunk_sizes() {
        let mut varied = Varied(55);
        let names = ["Accept", "x-trace-id", "Content-Type", "ETag", "A", "b9_.~"];
        let values = [
            "*/*",
            "text/html; charset=utf-8",
            "a  b",
            "\"quoted\"",
            "",
            "1,2,3",
        ];
        for round in 0..200 {
            let is_request = round % 2 == 0;
            let mut bytes = if is_request {
                let method = ["GET", "POST", "DELETE", "X-CUSTOM"][varied.next() as usize % 4];
                let target =
                    ["/", "/a/b?c=d", "/%7Euser", "http://a.test/x"][varied.next() as usize % 4];
                let version = ["HTTP/1.0", "HTTP/1.1"][varied.next() as usize % 2];
                format!("{method} {target} {version}\r\nHost: a.test\r\n")
            } else {
                let code = 100 + varied.next() % 500;
                let reason = ["OK", "Not Found", "", "It's fine"][varied.next() as usize % 4];
                let version = ["HTTP/1.0", "HTTP/1.1"][varied.next() as usize % 2];
                format!("{version} {code} {reason}\r\n")
            };
            for _ in 0..varied.next() % 6 {
                let name = names[varied.next() as usize % names.len()];
                let value = values[varied.next() as usize % values.len()];
                let space = ["", " ", "\t ", "  "][varied.next() as usize % 4];
                bytes.push_str(&format!("{name}:{space}{value}{space}\r\n"));
            }
            bytes.push_str("\r\n");
            let ours = if is_request {
                requests(bytes.as_bytes())
            } else {
                responses(Method::Head, bytes.as_bytes())
            }
            .expect("a head");
            let theirs = by_httparse(bytes.as_bytes(), is_request);
            assert_eq!(ours[..theirs.len()], theirs[..], "{bytes:?}");
            assert!(matches!(&ours[theirs.len()], Token::Mark(mark) if mark.contains("head")));
        }

        // Chunk size lines: where both read a size, it is the same size.
        for line in [
            "0",
            "5",
            "a",
            "FF",
            "001",
            "7fffffffffffffff",
            "12;ext",
            "9;a=b;c",
        ] {
            let ours = syntax::chunk_size(line.as_bytes()).expect("a size");
            let theirs = httparse::parse_chunk_size(format!("{line}\r\n").as_bytes());
            let Ok(httparse::Status::Complete((_, theirs))) = theirs else {
                panic!("httparse reads {line:?}");
            };
            assert_eq!(ours, theirs, "{line:?}");
        }
    }

    #[test]
    fn http1_an_ipv6_address_is_read_as_the_standard_library_reads_it() {
        let mut varied = Varied(56);
        let pieces = [
            "",
            ":",
            "::",
            "0",
            "1",
            "ab",
            "ffff",
            "12345",
            "g",
            "1.2.3.4",
            "255.255.255.255",
            "256.1.1.1",
            "01.2.3.4",
            "1.2.3",
            ".",
            "::1",
            "1:2:3:4:5:6:7:8",
            "1:2:3:4:5:6:7",
        ];
        for _ in 0..200_000 {
            let mut address = String::new();
            for _ in 0..varied.next() % 9 {
                address.push_str(pieces[varied.next() as usize % pieces.len()]);
                if !varied.next().is_multiple_of(3) {
                    address.push(':');
                }
            }
            let theirs = address.parse::<std::net::Ipv6Addr>().is_ok();
            assert_eq!(syntax::ipv6(address.as_bytes()), theirs, "{address:?}");
        }
    }
}
