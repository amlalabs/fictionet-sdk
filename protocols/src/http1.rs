//! HTTP/1 syntax and framing, RFC 9110 and RFC 9112.
//! A message reader retains numbers and positions, including across inputs.

mod emit;
mod syntax;
pub use emit::{HEAD_END, LAST_CHUNK, PutChunk, PutField, PutRequestLine, PutStatusLine};

use fictionet_codec::ascii::{hex_value, is_tchar, is_uri_reg_name_char};
use fictionet_codec::parse::Span;
use fictionet_codec::view::{Name, Place, Value, View};
use fictionet_codec::{Fed, Parse};
use fictionet_core::{FromIter, Piece, SM, Source, Time};

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    LineTooLong,
    LineEnding,
    Cut,
    StartLine,
    Version,
    Field,
    Host,
    ContentLength,
    ConflictingContentLength,
    TransferEncodingAndContentLength,
    TransferEncoding,
    ChunkedNotLast,
    RequestTransferEncoding,
    UnsupportedTransferCoding,
    Http10TransferEncoding,
    ChunkSize,
    ChunkExtension,
    ChunkEnding,
    Trailer,
}
impl core::fmt::Display for Error {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            Self::LineTooLong => "HTTP line exceeds its limit",
            Self::LineEnding => "HTTP line needs CRLF",
            Self::Cut => "incomplete HTTP message",
            Self::StartLine => "invalid HTTP start line",
            Self::Version => "unsupported HTTP version",
            Self::Field => "invalid HTTP field",
            Self::Host => "request needs exactly one valid Host",
            Self::ContentLength => "invalid content length",
            Self::ConflictingContentLength => "content lengths disagree",
            Self::TransferEncodingAndContentLength => {
                "transfer encoding and content length occur together"
            }
            Self::TransferEncoding => "invalid transfer encoding",
            Self::ChunkedNotLast => "chunked is not last",
            Self::RequestTransferEncoding => "request transfer encoding is not chunked",
            Self::UnsupportedTransferCoding => "unsupported request transfer coding",
            Self::Http10TransferEncoding => "transfer encoding in HTTP/1.0",
            Self::ChunkSize => "invalid chunk size",
            Self::ChunkExtension => "invalid chunk extension",
            Self::ChunkEnding => "chunk needs CRLF",
            Self::Trailer => "invalid HTTP trailer",
        })
    }
}
impl core::error::Error for Error {}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Version {
    Http10,
    Http11,
}
impl Version {
    pub const fn as_bytes(self) -> [u8; 8] {
        let minor = match self {
            Self::Http10 => b'0',
            Self::Http11 => b'1',
        };
        [b'H', b'T', b'T', b'P', b'/', b'1', b'.', minor]
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Method {
    Head,
    Connect,
    Other,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Framing {
    Empty,
    Length(u64),
    Chunked,
    Close,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Event {
    Request {
        method: Span,
        target: Span,
        version: Version,
    },
    Status {
        version: Version,
        status: u16,
        reason: Span,
    },
    Field {
        name: Span,
        value: Span,
    },
    Head {
        framing: Framing,
        close: bool,
    },
    Body(Span),
    Trailer {
        name: Span,
        value: Span,
    },
    End,
}

/// Whether both bytes are there and are the same, with or without case.
fn same_byte(want: Option<&u8>, byte: Option<&u8>, insensitive: bool) -> bool {
    match (want, byte) {
        (Some(want), Some(byte)) => {
            if insensitive {
                byte.eq_ignore_ascii_case(want)
            } else {
                *byte == *want
            }
        }
        _ => false,
    }
}

/// The first `n` bytes, or none if there are fewer.
fn first(bytes: &[u8], n: usize) -> &[u8] {
    match bytes.get(..n) {
        Some(bytes) => bytes,
        None => &[],
    }
}

#[derive(Clone, Copy, Debug)]
struct Matches {
    bits: u16,
    len: usize,
}
impl Matches {
    const fn new() -> Self {
        Self {
            bits: u16::MAX,
            len: 0,
        }
    }

    fn is(&self, i: u32, word: &[u8]) -> bool {
        i < 16 && self.len == word.len() && self.bits & (1u16 << i) != 0
    }
}

#[derive(Clone, Copy, Debug)]
struct Address {
    result: Result<(), Error>,
    groups: u8,
    elided: bool,
    colons: u8,
    dots: u8,
    digits: u8,
    decimal: u16,
    plain: bool,
}
impl Address {
    const fn new() -> Self {
        Self {
            result: Ok(()),
            groups: 0,
            elided: false,
            colons: 0,
            dots: 0,
            digits: 0,
            decimal: 0,
            plain: false,
        }
    }
    fn octet(&self) -> bool {
        matches!(self.digits, 1..=3) && self.plain && self.decimal <= 255
    }
    fn clear(&mut self) {
        self.digits = 0;
        self.decimal = 0;
        self.plain = false;
    }

    fn end(&self) -> bool {
        let groups = if self.dots != 0 {
            if self.dots != 3 || !self.octet() {
                return false;
            }
            self.groups.saturating_add(2)
        } else if self.digits != 0 {
            self.groups.saturating_add(1)
        } else if self.colons == 2 {
            self.groups
        } else {
            return false;
        };
        if self.elided { groups < 8 } else { groups == 8 }
    }
}

#[derive(Clone, Copy, Debug)]
struct Authority {
    result: Result<(), Error>,
    count: usize,
    bracket: bool,
    closed: bool,
    port: bool,
    port_digits: bool,
    port_value: u32,
    address: Address,
}
impl Authority {
    const fn new() -> Self {
        Self {
            result: Ok(()),
            count: 0,
            bracket: false,
            closed: false,
            port: false,
            port_digits: false,
            port_value: 0,
            address: Address::new(),
        }
    }

    fn end(&self, require_port: bool) -> bool {
        self.count != 0
            && (!self.bracket || self.closed)
            && (!require_port || (self.port && self.port_digits))
    }
}

#[derive(Clone, Copy, Debug)]
struct Target {
    result: Result<(), Error>,
    state: u8,
    count: usize,
    authority: Authority,
    scheme: Matches,
    connect: bool,
    options: bool,
}
impl Target {
    const fn new(connect: bool, options: bool) -> Self {
        Self {
            result: Ok(()),
            state: 0,
            count: 0,
            authority: Authority::new(),
            scheme: Matches::new(),
            connect,
            options,
        }
    }

    fn end(&self) -> bool {
        self.count != 0
            && if self.connect {
                self.authority.end(true)
            } else {
                matches!(self.state, 1 | 2) || (self.state == 6 && self.authority.end(false))
            }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Side {
    Request,
    Response(Method),
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum State {
    Start,
    Fields,
    Length(u64),
    ChunkSize,
    ChunkData(u64),
    ChunkCr,
    ChunkLf,
    Trailers,
    ToEnd,
    Ending,
    Done,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Line {
    Method,
    Target,
    Version,
    Status,
    Reason,
    Name,
    Value,
    Size,
    Extension,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Field {
    Other,
    Length,
    Encoding,
    Connection,
    Host,
}

/// Reads one message. `CAP` is the caller's line-length limit, not storage.
#[derive(Clone, Copy, Debug)]
pub struct Message<const CAP: usize> {
    side: Side,
    state: State,
    line: Line,
    position: usize,
    line_start: usize,
    cr: bool,
    first: Span,
    second: Span,
    version: Version,
    version_read: usize,
    status: u16,
    status_digits: u8,
    matched: Matches,
    target: Target,
    field: Field,
    authority: Authority,
    member: Matches,
    number: u64,
    digits: bool,
    space: bool,
    value_started: bool,
    length: Option<u64>,
    coded: bool,
    named: bool,
    chunked: bool,
    other_coding: bool,
    close: bool,
    keep_alive: bool,
    hosts: u8,
    body_span: Option<Span>,
    out: Option<Result<Fed<Event>, Error>>,
}
impl<const CAP: usize> Message<CAP> {
    pub const fn request() -> Self {
        Self::new(Side::Request)
    }
    pub const fn response(method: Method) -> Self {
        Self::new(Side::Response(method))
    }
    const fn new(side: Side) -> Self {
        Self {
            side,
            state: State::Start,
            line: if matches!(side, Side::Request) {
                Line::Method
            } else {
                Line::Version
            },
            position: 0,
            line_start: 0,
            cr: false,
            first: Span::EMPTY,
            second: Span::EMPTY,
            version: Version::Http11,
            version_read: 0,
            status: 0,
            status_digits: 0,
            matched: Matches::new(),
            target: Target::new(false, false),
            field: Field::Other,
            authority: Authority::new(),
            member: Matches::new(),
            number: 0,
            digits: false,
            space: false,
            value_started: false,
            length: None,
            coded: false,
            named: false,
            chunked: false,
            other_coding: false,
            close: false,
            keep_alive: false,
            hosts: 0,
            body_span: None,
            out: None,
        }
    }
    pub fn answers(&mut self, method: Method) {
        if matches!(self.side, Side::Response(_))
            && self.state == State::Start
            && self.position == 0
        {
            self.side = Side::Response(method);
        }
    }
    fn give(&mut self, event: Event) {
        self.out = Some(Ok(Fed::More(event)));
    }
    fn start_line(&mut self) {
        self.line_start = self.position;
        self.first = Span {
            start: self.position,
            end: self.position,
        };
        self.second = self.first;
        self.matched = Matches::new();
        self.member = Matches::new();
        self.authority = Authority::new();
        self.field = Field::Other;
        self.number = 0;
        self.digits = false;
        self.space = false;
        self.value_started = false;
        self.version_read = 0;
        self.line = match self.state {
            State::Start if self.side == Side::Request => Line::Method,
            State::Start => Line::Version,
            State::ChunkSize => Line::Size,
            _ => Line::Name,
        };
    }
    fn version_byte(&mut self, byte: u8) -> Result<(), Error> {
        if self.version_read < 7 {
            if b"HTTP/1.".get(self.version_read).copied() != Some(byte) {
                return Err(Error::Version);
            }
        } else if self.version_read == 7 {
            self.version = match byte {
                b'0' => Version::Http10,
                b'1' => Version::Http11,
                _ => return Err(Error::Version),
            };
        } else {
            return Err(Error::Version);
        }
        self.version_read = self.version_read.saturating_add(1);
        Ok(())
    }
    fn member_end(&mut self) -> Result<(), Error> {
        match self.field {
            Field::Length => {
                if !self.digits {
                    return Err(Error::ContentLength);
                }
                if self.length.is_some_and(|value| value != self.number) {
                    return Err(Error::ConflictingContentLength);
                }
                self.length = Some(self.number);
            }
            Field::Encoding | Field::Connection if self.member.len != 0 => {
                if self.field == Field::Encoding {
                    if self.chunked {
                        return Err(Error::ChunkedNotLast);
                    }
                    self.named = true;
                    self.chunked = self.member.is(0, b"chunked");
                    self.other_coding |= !self.chunked;
                } else {
                    self.close |= self.member.is(1, b"close");
                    self.keep_alive |= self.member.is(2, b"keep-alive");
                }
            }
            _ => {}
        }
        self.member = Matches::new();
        self.number = 0;
        self.digits = false;
        self.space = false;
        Ok(())
    }
    fn value_byte(&mut self, byte: u8, at: usize) -> Result<(), Error> {
        if !syntax::field_byte(byte) {
            return Err(Error::Field);
        }
        let ows = matches!(byte, b' ' | b'\t');
        if !self.value_started && !ows {
            self.second.start = at;
            self.value_started = true;
        }
        if !ows {
            self.second.end = self.position;
        } else if !self.value_started {
            self.second.start = self.position;
            self.second.end = self.position;
        }
        match self.field {
            Field::Length if byte == b',' => self.member_end()?,
            Field::Length if ows => {
                if self.digits {
                    self.space = true;
                }
            }
            Field::Length => {
                if !byte.is_ascii_digit() || self.space {
                    return Err(Error::ContentLength);
                }
                let value = match self.number.checked_mul(10) {
                    Some(value) => value,
                    None => return Err(Error::ContentLength),
                };
                self.number = match value.checked_add(u64::from(byte.wrapping_sub(b'0'))) {
                    Some(value) => value,
                    None => return Err(Error::ContentLength),
                };
                self.digits = true;
            }
            Field::Encoding | Field::Connection if byte == b',' => self.member_end()?,
            Field::Encoding | Field::Connection if ows => {
                if self.member.len != 0 {
                    self.space = true;
                }
            }
            Field::Encoding | Field::Connection => {
                if self.space || !is_tchar(byte) {
                    return Err(if self.field == Field::Encoding {
                        Error::TransferEncoding
                    } else {
                        Error::Field
                    });
                }
                let words: &[&[u8]] = &[b"chunked", b"close", b"keep-alive"];
                self.member.step(
                    Time(0),
                    &mut FromIter(core::iter::once((words, &[byte][..], true))),
                );
            }
            Field::Host if ows => {
                if self.authority.count != 0 {
                    self.space = true;
                }
            }
            Field::Host => {
                if self.space {
                    return Err(Error::Host);
                }
                self.authority.step(Time(0), &mut Piece::new([byte]));
                self.authority.result?;
            }
            Field::Other => {}
        }
        Ok(())
    }
    fn field_name_end(&mut self, at: usize) -> Result<(), Error> {
        if self.first.start == at {
            return Err(Error::Field);
        }
        self.first.end = at;
        self.second = Span {
            start: self.position,
            end: self.position,
        };
        self.line = Line::Value;
        if self.state == State::Trailers {
            return Ok(());
        }
        self.field = if self.matched.is(0, b"content-length") {
            Field::Length
        } else if self.matched.is(1, b"transfer-encoding") {
            Field::Encoding
        } else if self.matched.is(2, b"connection") {
            Field::Connection
        } else if self.matched.is(3, b"host") && self.side == Side::Request {
            Field::Host
        } else {
            Field::Other
        };
        match self.field {
            Field::Length if self.coded => return Err(Error::TransferEncodingAndContentLength),
            Field::Encoding if self.length.is_some() => {
                return Err(Error::TransferEncodingAndContentLength);
            }
            Field::Encoding if self.version == Version::Http10 => {
                return Err(Error::Http10TransferEncoding);
            }
            Field::Encoding => self.coded = true,
            Field::Host => {
                self.hosts = self.hosts.saturating_add(1);
                if self.hosts > 1 {
                    return Err(Error::Host);
                }
            }
            _ => {}
        }
        Ok(())
    }
    fn method_bytes(&mut self, bytes: &[u8]) {
        let words: &[&[u8]] = &[b"CONNECT", b"OPTIONS"];
        self.matched.step(
            Time(0),
            &mut FromIter(core::iter::once((words, bytes, false))),
        );
    }
    fn name_bytes(&mut self, bytes: &[u8]) {
        let words: &[&[u8]] = &[
            b"content-length",
            b"transfer-encoding",
            b"connection",
            b"host",
        ];
        self.matched.step(
            Time(0),
            &mut FromIter(core::iter::once((words, bytes, true))),
        );
    }
    /// Places the value's span for field bytes that start at `at`.
    fn value_bytes(&mut self, bytes: &[u8], at: usize) {
        let lead = syntax::spaces(bytes);
        if lead < bytes.len() {
            if !self.value_started {
                self.second.start = at.saturating_add(lead);
                self.value_started = true;
            }
            self.second.end = at.saturating_add(syntax::trimmed(bytes));
        } else if !self.value_started && !bytes.is_empty() {
            self.second.start = at.saturating_add(lead);
            self.second.end = self.second.start;
        }
    }
    fn plain_method(&mut self, bytes: &[u8]) -> usize {
        let n = fictionet_codec::ascii::leading_short::<fictionet_codec::ascii::Token>(bytes);
        self.method_bytes(first(bytes, n));
        n
    }
    fn plain_name(&mut self, bytes: &[u8]) -> usize {
        let n = fictionet_codec::ascii::leading_short::<fictionet_codec::ascii::Token>(bytes);
        self.name_bytes(first(bytes, n));
        n
    }
    fn plain_target(&mut self, bytes: &[u8]) -> usize {
        if !self.target.connect && self.target.state == 1 {
            let n = syntax::target_bytes(bytes);
            self.target.count = self.target.count.saturating_add(n);
            n
        } else {
            0
        }
    }
    fn plain_reason(&mut self, bytes: &[u8], at: usize) -> usize {
        let n = syntax::field_bytes(bytes);
        if n != 0 {
            self.second.end = at.saturating_add(n);
        }
        n
    }
    fn plain_value(&mut self, bytes: &[u8], at: usize) -> usize {
        if self.field == Field::Other {
            let n = syntax::field_bytes(bytes);
            self.value_bytes(first(bytes, n), at);
            n
        } else {
            0
        }
    }
    /// Takes the leading bytes that only lengthen the part being read.
    /// Whatever byte comes after them is for `byte`.
    fn plain(&mut self, bytes: &[u8]) -> usize {
        let state = self.state;
        if self.cr
            || !matches!(
                state,
                State::Start | State::Fields | State::Trailers | State::ChunkSize
            )
        {
            return 0;
        }
        let at = self.position;
        let limit = CAP
            .saturating_sub(at.saturating_sub(self.line_start))
            .min(usize::MAX.saturating_sub(at))
            .min(usize::MAX.saturating_sub(self.target.count))
            .min(bytes.len());
        let bytes = first(bytes, limit);
        let n = match self.line {
            Line::Method => self.plain_method(bytes),
            Line::Name => self.plain_name(bytes),
            Line::Target => self.plain_target(bytes),
            Line::Reason => self.plain_reason(bytes, at),
            Line::Extension => syntax::field_bytes(bytes),
            Line::Value => self.plain_value(bytes, at),
            _ => 0,
        };
        self.position = at.saturating_add(n);
        n
    }
    fn line_byte(&mut self, byte: u8, at: usize) -> Result<(), Error> {
        match self.line {
            Line::Method if byte == b' ' => {
                if self.first.start == at {
                    return Err(Error::StartLine);
                }
                self.first.end = at;
                self.second = Span {
                    start: self.position,
                    end: self.position,
                };
                self.target = Target::new(
                    self.matched.is(0, b"CONNECT"),
                    self.matched.is(1, b"OPTIONS"),
                );
                self.line = Line::Target;
            }
            Line::Method => {
                if !is_tchar(byte) {
                    return Err(Error::StartLine);
                }
                self.method_bytes(&[byte]);
            }
            Line::Target if byte == b' ' => {
                if !self.target.end() {
                    return Err(Error::StartLine);
                }
                self.second.end = at;
                self.line = Line::Version;
            }
            Line::Target => {
                self.target.step(Time(0), &mut Piece::new([byte]));
                self.target.result?;
            }
            Line::Version if matches!(self.side, Side::Response(_)) && byte == b' ' => {
                if self.version_read != 8 {
                    return Err(Error::Version);
                }
                self.line = Line::Status;
            }
            Line::Version => self.version_byte(byte)?,
            Line::Status if self.status_digits == 3 && byte == b' ' => {
                self.line = Line::Reason;
                self.second = Span {
                    start: self.position,
                    end: self.position,
                };
            }
            Line::Status => {
                if self.status_digits >= 3 || !byte.is_ascii_digit() {
                    return Err(Error::StartLine);
                }
                self.status = self
                    .status
                    .saturating_mul(10)
                    .saturating_add(u16::from(byte.wrapping_sub(b'0')));
                self.status_digits = self.status_digits.saturating_add(1);
                self.second = Span {
                    start: self.position,
                    end: self.position,
                };
            }
            Line::Reason => {
                if !syntax::field_byte(byte) {
                    return Err(Error::StartLine);
                }
                self.second.end = self.position;
            }
            Line::Name if byte == b':' => self.field_name_end(at)?,
            Line::Name => {
                if !is_tchar(byte) {
                    return Err(Error::Field);
                }
                self.name_bytes(&[byte]);
            }
            Line::Value => self.value_byte(byte, at)?,
            Line::Size if byte == b';' => {
                if !self.digits {
                    return Err(Error::ChunkSize);
                }
                self.line = Line::Extension;
            }
            Line::Size if matches!(byte, b' ' | b'\t') => {
                if !self.digits {
                    return Err(Error::ChunkSize);
                }
                self.space = true;
            }
            Line::Size => {
                if self.space {
                    return Err(Error::ChunkSize);
                }
                let digit = match hex_value(byte) {
                    Some(digit) => digit,
                    None => return Err(Error::ChunkSize),
                };
                let value = match self.number.checked_mul(16) {
                    Some(value) => value,
                    None => return Err(Error::ChunkSize),
                };
                self.number = match value.checked_add(u64::from(digit)) {
                    Some(value) => value,
                    None => return Err(Error::ChunkSize),
                };
                self.digits = true;
            }
            Line::Extension => {
                if !syntax::field_byte(byte) {
                    return Err(Error::ChunkExtension);
                }
            }
        }
        Ok(())
    }
    fn head(&mut self) -> Result<(), Error> {
        if self.coded && !self.named {
            return Err(Error::TransferEncoding);
        }
        let framing = match self.side {
            Side::Request => {
                if self.version == Version::Http11 && self.hosts != 1 {
                    return Err(Error::Host);
                }
                if !self.named {
                    self.length.map_or(Framing::Empty, Framing::Length)
                } else if !self.chunked {
                    return Err(Error::RequestTransferEncoding);
                } else if self.other_coding {
                    return Err(Error::UnsupportedTransferCoding);
                } else {
                    Framing::Chunked
                }
            }
            Side::Response(method) => {
                if self.status < 200
                    || matches!(self.status, 204 | 304)
                    || method == Method::Head
                    || (method == Method::Connect && matches!(self.status, 200..=299))
                {
                    Framing::Empty
                } else if self.chunked {
                    Framing::Chunked
                } else if self.named {
                    Framing::Close
                } else {
                    self.length.map_or(Framing::Close, Framing::Length)
                }
            }
        };
        self.state = match framing {
            Framing::Empty | Framing::Length(0) => State::Ending,
            Framing::Length(n) => State::Length(n),
            Framing::Chunked => State::ChunkSize,
            Framing::Close => State::ToEnd,
        };
        let close = self.close
            || (self.version == Version::Http10 && !self.keep_alive)
            || framing == Framing::Close;
        self.give(Event::Head { framing, close });
        Ok(())
    }
    fn line_end(&mut self, end: usize) -> Result<(), Error> {
        let empty = end == self.line_start;
        match self.state {
            State::Start if empty && self.side == Side::Request => {}
            State::Start if self.side == Side::Request => {
                if self.line != Line::Version || self.version_read != 8 {
                    return Err(Error::StartLine);
                }
                self.state = State::Fields;
                self.give(Event::Request {
                    method: self.first,
                    target: self.second,
                    version: self.version,
                });
            }
            State::Start => {
                if !matches!(self.line, Line::Status | Line::Reason)
                    || self.status_digits != 3
                    || !matches!(self.status, 100..=599)
                {
                    return Err(Error::StartLine);
                }
                self.state = State::Fields;
                self.give(Event::Status {
                    version: self.version,
                    status: self.status,
                    reason: self.second,
                });
            }
            State::Fields if empty => self.head()?,
            State::Fields | State::Trailers if !empty => {
                if self.line != Line::Value {
                    return Err(Error::Field);
                }
                self.member_end()?;
                if self.field == Field::Host
                    && self.authority.count != 0
                    && !self.authority.end(false)
                {
                    return Err(Error::Host);
                }
                let event = if self.state == State::Fields {
                    Event::Field {
                        name: self.first,
                        value: self.second,
                    }
                } else {
                    Event::Trailer {
                        name: self.first,
                        value: self.second,
                    }
                };
                self.give(event);
            }
            State::Trailers => self.state = State::Ending,
            State::ChunkSize => {
                if !self.digits || (self.space && self.line != Line::Extension) {
                    return Err(Error::ChunkSize);
                }
                self.state = if self.number == 0 {
                    State::Trailers
                } else {
                    State::ChunkData(self.number)
                };
            }
            _ => {}
        }
        self.start_line();
        Ok(())
    }
    fn one(&mut self, byte: u8) -> Result<(), Error> {
        let at = self.position;
        self.position = match self.position.checked_add(1) {
            Some(position) => position,
            None => return Err(Error::LineTooLong),
        };
        match self.state {
            State::ChunkCr if byte == b'\r' => self.state = State::ChunkLf,
            State::ChunkLf if byte == b'\n' => {
                self.state = State::ChunkSize;
                self.start_line();
            }
            State::ChunkCr | State::ChunkLf => return Err(Error::ChunkEnding),
            _ => {
                if self.cr {
                    if byte != b'\n' {
                        return Err(Error::LineEnding);
                    }
                    self.cr = false;
                    return self.line_end(at.saturating_sub(1));
                }
                if self.position.saturating_sub(self.line_start) > CAP {
                    return Err(Error::LineTooLong);
                }
                if byte == b'\r' {
                    self.cr = true;
                } else if byte == b'\n' {
                    return Err(Error::LineEnding);
                } else {
                    self.line_byte(byte, at)?;
                }
            }
        }
        Ok(())
    }
    /// Counts up to `avail` body bytes past. Returns how many it took.
    fn body(&mut self, avail: usize) -> (usize, Result<(), Error>) {
        let start = self.position;
        let want = match self.state {
            State::Length(n) | State::ChunkData(n) => match usize::try_from(n) {
                Ok(n) => n.min(avail),
                Err(_) => avail,
            },
            State::ToEnd => avail,
            _ => 0,
        };
        let take = want.min(usize::MAX.saturating_sub(start));
        let took = match u64::try_from(take) {
            Ok(took) => took,
            Err(_) => u64::MAX,
        };
        self.position = start.saturating_add(take);
        self.state = match self.state {
            State::Length(n) if n == took => State::Ending,
            State::Length(n) => State::Length(n.saturating_sub(took)),
            State::ChunkData(n) if n == took => State::ChunkCr,
            State::ChunkData(n) => State::ChunkData(n.saturating_sub(took)),
            other => other,
        };
        if take != 0 {
            let start = self.body_span.map_or(start, |span| span.start);
            self.body_span = Some(Span {
                start,
                end: self.position,
            });
        }
        if want > take {
            return (take.saturating_add(1), Err(Error::LineTooLong));
        }
        (take, Ok(()))
    }
    fn in_body(&self) -> bool {
        matches!(
            self.state,
            State::Length(_) | State::ChunkData(_) | State::ToEnd
        )
    }
    fn fail(&mut self, result: Result<(), Error>) {
        if let Err(error) = result {
            self.state = State::Done;
            self.out = Some(Err(error));
        }
    }
}
impl<const CAP: usize> SM<u8> for Message<CAP> {
    fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        fictionet_codec::parse::pull(self, now, inputs)
    }
}
impl<const CAP: usize> Source<Result<Fed<Event>, Error>> for Message<CAP> {
    fn next(&mut self) -> Option<Result<Fed<Event>, Error>> {
        if let Some(span) = self.body_span.take() {
            return Some(Ok(Fed::More(Event::Body(span))));
        }
        match self.out.take() {
            Some(out) => Some(out),
            None => {
                if self.state == State::Ending {
                    self.state = State::Done;
                    Some(Ok(Fed::Last(Event::End)))
                } else {
                    None
                }
            }
        }
    }
}
impl<const CAP: usize> fictionet_codec::parse::Bytewise for Message<CAP> {
    fn full(&self) -> bool {
        self.out.is_some()
            || matches!(
                self.state,
                State::Ending | State::Done | State::Length(0) | State::ChunkData(0)
            )
            || (self.body_span.is_some() && !self.in_body())
    }
    fn byte(&mut self, byte: u8) {
        if self.full() {
            return;
        }
        let result = if self.in_body() {
            self.body(1).1
        } else {
            self.one(byte)
        };
        self.fail(result);
    }
    fn run(&mut self, bytes: &[u8]) -> usize {
        if self.full() {
            return 0;
        }
        if self.in_body() {
            let (taken, result) = self.body(bytes.len());
            self.fail(result);
            taken
        } else {
            self.plain(bytes)
        }
    }
}
impl<const CAP: usize> Parse for Message<CAP> {
    type Out = Event;
    type Error = Error;
    fn end(&mut self) -> Result<(), Error> {
        match self.state {
            State::Done => Ok(()),
            State::Start if self.position == self.line_start && !self.cr => Ok(()),
            State::ToEnd | State::Ending if self.out.is_none() => {
                self.state = State::Done;
                self.out = Some(Ok(Fed::Last(Event::End)));
                Ok(())
            }
            _ => Err(Error::Cut),
        }
    }
    fn reset(&mut self) {
        *self = Self::new(self.side);
    }
    fn show<V: View>(&self, found: &Event, place: Place<'_>, view: &mut V) {
        let text = |name, span, view: &mut V| {
            let span = place.span(span);
            view.field(
                Name::Is(name),
                span,
                match span.of(place.input) {
                    Some(b) => Value::Text(b),
                    None => Value::Missing,
                },
            );
        };
        match *found {
            Event::Request {
                method,
                target,
                version,
            } => {
                let start = target.end.saturating_add(1);
                view.open(
                    Name::Is("request line"),
                    Span {
                        start: place.span(method).start,
                        end: place.at.end,
                    },
                );
                text("method", method, view);
                text("target", target, view);
                text(
                    "version",
                    Span {
                        start,
                        end: start.saturating_add(version.as_bytes().len()),
                    },
                    view,
                );
                view.close();
            }
            Event::Status {
                version,
                status,
                reason,
            } => {
                let start = place.at.start.saturating_sub(place.fed);
                let version_end = start.saturating_add(version.as_bytes().len());
                let status_start = version_end.saturating_add(1);
                view.open(Name::Is("status line"), place.at);
                text(
                    "version",
                    Span {
                        start,
                        end: version_end,
                    },
                    view,
                );
                view.field(
                    Name::Is("status"),
                    place.span(Span {
                        start: status_start,
                        end: status_start.saturating_add(3),
                    }),
                    Value::Number(status.into()),
                );
                text("reason", reason, view);
                view.close();
            }
            Event::Field { name, value } | Event::Trailer { name, value } => {
                let group = if matches!(found, Event::Trailer { .. }) {
                    "trailer field"
                } else {
                    "field"
                };
                view.open(
                    Name::Is(group),
                    Span {
                        start: place.span(name).start,
                        end: place.at.end,
                    },
                );
                text("name", name, view);
                text("value", value, view);
                view.close();
            }
            Event::Head { framing, close } => {
                view.open(Name::Is("end of head"), place.at);
                view.field(Name::Is("close"), place.at, Value::Flag(close));
                let word = match framing {
                    Framing::Empty => "no body",
                    Framing::Length(_) => "content length",
                    Framing::Chunked => "chunked",
                    Framing::Close => "to the end of the connection",
                };
                view.field(Name::Is("body"), place.at, Value::Word(word));
                if let Framing::Length(n) = framing {
                    view.field(Name::Is("length"), place.at, Value::Number(n.into()));
                }
                view.close();
            }
            Event::Body(span) => {
                let span = place.span(span);
                view.field(Name::Is("body"), span, place.bytes(span));
            }
            Event::End => {}
        }
    }
}

impl SM<u8> for Address {
    fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        let mut did = false;
        while self.result.is_ok() {
            let Some(byte) = inputs.next() else {
                break;
            };
            self.result = (|| {
                match byte {
                    b':' if self.dots != 0 => return Err(Error::Host),
                    b':' if self.digits != 0 => {
                        self.groups = self.groups.saturating_add(1);
                        self.clear();
                        self.colons = 1;
                    }
                    b':' if self.colons == 1 && !self.elided => {
                        self.elided = true;
                        self.colons = 2;
                    }
                    b':' if self.colons == 0 && self.groups == 0 => self.colons = 1,
                    b'.' if self.octet() && self.dots < 3 => {
                        self.dots = self.dots.saturating_add(1);
                        self.clear();
                    }
                    _ if byte.is_ascii_hexdigit() => {
                        if self.colons == 1 && self.groups == 0 {
                            return Err(Error::Host);
                        }
                        self.plain = if self.digits == 0 {
                            byte.is_ascii_digit()
                        } else {
                            self.plain && self.decimal != 0 && byte.is_ascii_digit()
                        };
                        self.decimal = self
                            .decimal
                            .saturating_mul(10)
                            .saturating_add(u16::from(byte.wrapping_sub(b'0')));
                        self.digits = self.digits.saturating_add(1);
                        if self.digits > 4 {
                            return Err(Error::Host);
                        }
                        self.colons = 0;
                    }
                    _ => return Err(Error::Host),
                }
                Ok(())
            })();
            did = true;
        }
        if did { Some(now) } else { None }
    }
}

impl SM<u8> for Authority {
    fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        let mut did = false;
        while self.result.is_ok() {
            let Some(byte) = inputs.next() else {
                break;
            };
            self.result = (|| {
                if self.count == 0 && byte == b'[' {
                    self.bracket = true;
                } else if self.port {
                    if !byte.is_ascii_digit() {
                        return Err(Error::Host);
                    }
                    self.port_digits = true;
                    let value = match self.port_value.checked_mul(10) {
                        Some(value) => value,
                        None => return Err(Error::Host),
                    };
                    self.port_value = match value.checked_add(u32::from(byte.wrapping_sub(b'0'))) {
                        Some(value) => value,
                        None => return Err(Error::Host),
                    };
                    if self.port_value > 65535 {
                        return Err(Error::Host);
                    }
                } else if self.bracket && !self.closed {
                    if byte == b']' {
                        if !self.address.end() {
                            return Err(Error::Host);
                        }
                        self.closed = true;
                    } else {
                        self.address.step(Time(0), &mut Piece::new([byte]));
                        self.address.result?;
                    }
                } else if byte == b':' && self.count != 0 {
                    self.port = true;
                } else if self.closed
                    || !(is_uri_reg_name_char(byte) || byte == b'%')
                    || matches!(byte, b',' | b'@')
                {
                    return Err(Error::Host);
                }
                self.count = match self.count.checked_add(1) {
                    Some(count) => count,
                    None => return Err(Error::Host),
                };
                Ok(())
            })();
            did = true;
        }
        if did { Some(now) } else { None }
    }
}

impl SM<u8> for Target {
    fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        let mut did = false;
        while self.result.is_ok() {
            let Some(byte) = inputs.next() else {
                break;
            };
            self.result = (|| {
                if !byte.is_ascii_graphic() || byte == b'#' {
                    return Err(Error::StartLine);
                }
                if self.connect {
                    self.authority.step(Time(0), &mut Piece::new([byte]));
                    self.authority.result.map_err(|_| Error::StartLine)?;
                } else {
                    if self.state == 0 {
                        self.state = match byte {
                            b'/' => 1,
                            b'*' => 2,
                            _ => 3,
                        };
                    }
                    match self.state {
                        1 => {}
                        2 if !self.options || self.count != 0 => return Err(Error::StartLine),
                        2 => {}
                        3 if byte == b':' => {
                            if !self.scheme.is(0, b"http") && !self.scheme.is(1, b"https") {
                                return Err(Error::StartLine);
                            }
                            self.state = 4;
                        }
                        3 => {
                            let words: &[&[u8]] = &[b"http", b"https"];
                            self.scheme.step(
                                Time(0),
                                &mut FromIter(core::iter::once((words, &[byte][..], true))),
                            );
                        }
                        4 | 5 if byte == b'/' => self.state = self.state.saturating_add(1),
                        4 | 5 => return Err(Error::StartLine),
                        6 if matches!(byte, b'/' | b'?') => {
                            if !self.authority.end(false) {
                                return Err(Error::StartLine);
                            }
                            self.state = 1;
                        }
                        6 => {
                            self.authority.step(Time(0), &mut Piece::new([byte]));
                            self.authority.result.map_err(|_| Error::StartLine)?;
                        }
                        _ => return Err(Error::StartLine),
                    }
                }
                self.count = match self.count.checked_add(1) {
                    Some(count) => count,
                    None => return Err(Error::StartLine),
                };
                Ok(())
            })();
            did = true;
        }
        if did { Some(now) } else { None }
    }
}

impl<'a, 'b> SM<(&'a [&'b [u8]], &'a [u8], bool)> for Matches {
    fn step<I: Source<(&'a [&'b [u8]], &'a [u8], bool)>>(
        &mut self,
        now: Time,
        inputs: &mut I,
    ) -> Option<Time> {
        let mut did = false;
        while let Some((words, bytes, insensitive)) = inputs.next() {
            for (i, word) in words.iter().enumerate() {
                let bit = u32::try_from(i).ok().and_then(|i| 1u16.checked_shl(i));
                if let Some(bit) = bit
                    && self.bits & bit != 0
                {
                    let mut same = bytes.len() <= word.len().saturating_sub(self.len);
                    for (k, byte) in bytes.iter().enumerate() {
                        same = same
                            && same_byte(
                                word.get(self.len.saturating_add(k)),
                                Some(byte),
                                insensitive,
                            );
                    }
                    if !same {
                        self.bits &= !bit;
                    }
                }
            }
            self.len = self.len.saturating_add(bytes.len());
            did = true;
        }
        if did { Some(now) } else { None }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use fictionet_core::Piece;
    use std::vec::Vec;

    fn read(
        mut parser: Message<1024>,
        bytes: &[u8],
        cut: usize,
    ) -> Result<(Vec<Event>, usize), Error> {
        let (before, after) = bytes.split_at(cut);
        let mut events = Vec::new();
        let mut used = 0usize;
        for bytes in [before, after] {
            let mut source = Piece::new(bytes);
            loop {
                let progress = parser.step(Time(0), &mut source).is_some();
                let mut output = false;
                while let Some(event) = parser.next() {
                    output = true;
                    events.push(event?.found());
                }
                if !progress && !output {
                    break;
                }
            }
            used = used.saturating_add(bytes.len().saturating_sub(source.as_ref().len()));
        }
        parser.end()?;
        if let Some(event) = parser.next() {
            events.push(event?.found());
        }
        Ok((events, used))
    }
    #[test]
    fn request_fields_have_message_relative_spans_at_every_cut() -> Result<(), Error> {
        let bytes =
            b"POST /path HTTP/1.1\r\nHost: [::1]:80\r\nContent-Length: 5, 5\r\n\r\nhelloNEXT";
        for cut in 0..=bytes.len() {
            let (events, used) = read(Message::request(), bytes, cut)?;
            let body: usize = events
                .iter()
                .filter_map(|e| {
                    if let Event::Body(s) = e {
                        Some(s.len())
                    } else {
                        None
                    }
                })
                .sum();
            assert!(body == b"hello".len());
            assert!(used == bytes.len().saturating_sub(b"NEXT".len()));
            assert!(events.iter().any(|e| matches!(e, Event::Head { framing: Framing::Length(n), .. } if *n == body as u64)));
            assert!(matches!(events.last(), Some(Event::End)));
            for event in events {
                if let Event::Field { name, value } = event {
                    assert!(name.of(bytes).is_some_and(syntax::token));
                    assert!(
                        value
                            .of(bytes)
                            .is_some_and(|b| b.iter().all(|&b| syntax::field_byte(b)))
                    );
                }
            }
        }
        Ok(())
    }
    #[test]
    fn chunk_boundaries_and_trailers_are_preserved() -> Result<(), Error> {
        let bytes = b"POST / HTTP/1.1\r\nHost:\r\nTransfer-Encoding: chunked\r\n\r\n3;foo=bar\r\nabc\r\n0\r\nTrailer: yes\r\n\r\n";
        for cut in 0..=bytes.len() {
            let (events, used) = read(Message::request(), bytes, cut)?;
            assert!(used == bytes.len());
            let body: usize = events
                .iter()
                .filter_map(|e| {
                    if let Event::Body(s) = e {
                        Some(s.len())
                    } else {
                        None
                    }
                })
                .sum();
            assert!(body == b"abc".len());
            assert!(events.iter().any(|e| matches!(e, Event::Trailer { .. })));
            assert!(matches!(events.last(), Some(Event::End)));
        }
        Ok(())
    }
    #[test]
    fn responses_without_bodies_leave_following_bytes_unread() -> Result<(), Error> {
        for method in [Method::Head, Method::Connect] {
            let bytes = b"HTTP/1.1 200 OK\r\nContent-Length: 500\r\n\r\nnext";
            let (events, used) = read(Message::response(method), bytes, 0)?;
            assert!(used == bytes.len().saturating_sub(b"next".len()));
            assert!(!events.iter().any(|e| matches!(e, Event::Body(_))));
        }
        Ok(())
    }
}
