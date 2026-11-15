//! Messages: the client preface, frame header, DATA, HEADERS, PRIORITY,
//! RST_STREAM, SETTINGS and its entries, PUSH_PROMISE, PING, GOAWAY,
//! WINDOW_UPDATE, CONTINUATION, and unknown frames; RFC 9113 sections 3.4,
//! 4 and 6, with ENABLE_CONNECT_PROTOCOL from RFC 8441 section 3.
//!
//! Payloads, fragments, padding and debug data are codec spans, counted
//! from the start of the frame. SETTINGS entries are a codec list. A
//! capture reader can inspect them in the original buffers without copying.
//! The caller keeps those buffers; the parser keeps only fixed fields.
//! Each parser reads one message and then waits for reset.
//!
//! Reserved bits are ignored on input and zero on output. Unused flags
//! are retained on input and refused on output. Padding is checked for
//! zero octets, as permitted by the specification. Priority signals are
//! retained without interpreting the deprecated scheduling scheme.
//!
//! Negotiated frame limits, stream states, continuation sequencing, flow
//! control and HPACK table ownership belong to the engine. FrameHeader
//! can be read separately to enforce a negotiated limit before the payload.

use fictionet_codec::emit::{PutArray, PutBytes, room};
use fictionet_codec::layout::{Layout, List, ListOf};
use fictionet_codec::parse::{Array, Span, rest};
use fictionet_codec::view::{Moved, Name, Place, Show, Value, View};
use fictionet_codec::{Emit, Fed, Flaw, Parse, Scratch, layout};

/// The client's connection preface from RFC 9113, Section 3.4.
pub const PREFACE: &[u8; 24] = b"PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n";
/// Bytes in a frame header.
pub const HEADER_LEN: usize = 9;
/// The largest payload representable by a frame header.
pub const MAX_FRAME_SIZE: usize = 0xff_ffff;
/// The initial maximum frame payload size.
pub const DEFAULT_FRAME_SIZE: usize = 16_384;
/// The largest stream identifier and flow-control window.
pub const MAX_WINDOW: u32 = 0x7fff_ffff;

/// The core error codes in RFC 9113 section 7. Frame fields retain raw
/// numbers so extension codes remain readable.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u32)]
pub enum ErrorCode {
    NoError = 0,
    ProtocolError = 1,
    InternalError = 2,
    FlowControlError = 3,
    SettingsTimeout = 4,
    StreamClosed = 5,
    FrameSizeError = 6,
    RefusedStream = 7,
    Cancel = 8,
    CompressionError = 9,
    ConnectError = 10,
    EnhanceYourCalm = 11,
    InadequateSecurity = 12,
    Http11Required = 13,
}

impl ErrorCode {
    /// The RFC name for a wire code, or `None` for an extension code.
    pub fn name(code: u32) -> Option<&'static str> {
        const NAMES: [&str; 14] = [
            "NO_ERROR",
            "PROTOCOL_ERROR",
            "INTERNAL_ERROR",
            "FLOW_CONTROL_ERROR",
            "SETTINGS_TIMEOUT",
            "STREAM_CLOSED",
            "FRAME_SIZE_ERROR",
            "REFUSED_STREAM",
            "CANCEL",
            "COMPRESSION_ERROR",
            "CONNECT_ERROR",
            "ENHANCE_YOUR_CALM",
            "INADEQUATE_SECURITY",
            "HTTP_1_1_REQUIRED",
        ];
        NAMES.get(usize::try_from(code).ok()?).copied()
    }
}

/// Why a message cannot be read or emitted.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// Input ended inside a message.
    Cut,
    /// The client's magic bytes do not match.
    Preface,
    /// A length cannot hold the mandatory fields or exceeds its wire range.
    Length,
    /// The frame requires stream zero, or a nonzero stream, or exceeds 31 bits.
    Stream,
    /// Padding disagrees with its flag, exceeds the payload, or exceeds 255.
    Padding,
    /// A padding octet is not zero.
    PaddingOctets,
    /// The priority flag and its fields disagree.
    Priority,
    /// A sender has set unused flags.
    Flags,
    /// A setting has a value outside its defined range.
    Setting,
    /// A window increment is zero or exceeds 31 bits.
    Window,
    /// A known type was given an unknown payload.
    Kind,
    /// A codec span, list, or fixed field is malformed.
    Shape(Flaw),
}

impl From<Flaw> for Error {
    fn from(flaw: Flaw) -> Self {
        match flaw {
            Flaw::Cut => Self::Cut,
            other => Self::Shape(other),
        }
    }
}

impl From<fictionet_codec::Cut> for Error {
    fn from(_: fictionet_codec::Cut) -> Self {
        Self::Cut
    }
}

impl core::fmt::Display for Error {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match self {
            Self::Cut => f.write_str("incomplete HTTP/2 message"),
            Self::Preface => f.write_str("invalid HTTP/2 preface"),
            Self::Length => f.write_str("invalid HTTP/2 length"),
            Self::Stream => f.write_str("invalid HTTP/2 stream identifier"),
            Self::Padding => f.write_str("invalid HTTP/2 padding length or flag"),
            Self::PaddingOctets => f.write_str("nonzero HTTP/2 padding"),
            Self::Priority => f.write_str("HTTP/2 priority fields disagree with their flag"),
            Self::Flags => f.write_str("unused HTTP/2 flags must be zero when sending"),
            Self::Setting => f.write_str("invalid HTTP/2 setting value"),
            Self::Window => f.write_str("invalid HTTP/2 window increment"),
            Self::Kind => f.write_str("known HTTP/2 frame type with unknown payload"),
            Self::Shape(flaw) => flaw.fmt(f),
        }
    }
}

impl core::error::Error for Error {}

layout! {
    /// The fixed client magic, before the initial SETTINGS frame.
    pub struct Preface else Error {
        magic: [u8; 24] where { magic == *PREFACE, else Error::Preface },
    }
}

layout! {
    /// The priority word. Its high bit is exclusive, and its other bits
    /// identify the dependency stream, including the connection root zero.
    pub struct DependencyWord: u32 be {
        exclusive: 1,
        stream: 31,
    }
}

layout! {
    /// Deprecated priority fields. The scheduling weight is `weight + 1`.
    pub struct Dependency {
        node: DependencyWord,
        weight: u8,
    }
}

fn valid_setting(id: u16, value: u32) -> bool {
    match id {
        2 | 8 => value <= 1,
        4 => value <= MAX_WINDOW,
        5 => (DEFAULT_FRAME_SIZE as u32..=MAX_FRAME_SIZE as u32).contains(&value),
        _ => true,
    }
}

layout! {
    /// One SETTINGS entry. Unknown identifiers and duplicate entries are
    /// retained; their order is significant to the engine.
    pub struct Setting else Error {
        id: u16 be,
        value: u32 be where { valid_setting(id, value), else Error::Setting },
    }
}

/// The fixed header, independently readable before taking a frame's payload.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FrameHeader {
    /// Payload octets, excluding the nine header octets.
    pub length: u32,
    /// Type code, including unknown extensions.
    pub kind: u8,
    /// All received flag bits.
    pub flags: u8,
    /// The 31-bit stream identifier; zero names the connection.
    pub stream: u32,
}

fn defined_flags(kind: u8) -> u8 {
    match kind {
        0 => 0x09,
        1 => 0x2d,
        4 | 6 => 0x01,
        5 => 0x0c,
        9 => 0x04,
        2 | 3 | 7 | 8 => 0,
        _ => u8::MAX,
    }
}

impl FrameHeader {
    /// Reads just the nine-byte header, without type-specific payload rules.
    pub const fn parser() -> HeaderParser {
        HeaderParser {
            bytes: Array::new(),
        }
    }

    /// Emits the header, requiring wire ranges and zero unused flags.
    pub fn emitter(&self) -> Result<PutArray<HEADER_LEN>, Error> {
        if self.length > MAX_FRAME_SIZE as u32 {
            return Err(Error::Length);
        }
        if self.stream > MAX_WINDOW {
            return Err(Error::Stream);
        }
        if self.flags & !defined_flags(self.kind) != 0 {
            return Err(Error::Flags);
        }
        let [_, a, b, c] = self.length.to_be_bytes();
        let [s0, s1, s2, s3] = self.stream.to_be_bytes();
        Ok(PutArray::new([
            a, b, c, self.kind, self.flags, s0, s1, s2, s3,
        ]))
    }

    // The number of fixed payload octets before content or settings.
    fn fields(&self) -> Result<usize, Error> {
        if self.stream > MAX_WINDOW {
            return Err(Error::Stream);
        }
        match self.kind {
            0..=3 | 5 | 9 if self.stream == 0 => return Err(Error::Stream),
            4 | 6 | 7 if self.stream != 0 => return Err(Error::Stream),
            _ => {}
        }
        let valid = match self.kind {
            2 => self.length == 5,
            3 | 8 => self.length == 4,
            4 if self.flags & 1 != 0 => self.length == 0,
            4 => self.length.is_multiple_of(6),
            6 => self.length == 8,
            7 => self.length >= 8,
            _ => true,
        };
        if !valid || self.length > MAX_FRAME_SIZE as u32 {
            return Err(Error::Length);
        }
        let pad = usize::from(matches!(self.kind, 0 | 1 | 5) && self.flags & 8 != 0);
        let fields = match self.kind {
            0 => pad,
            1 => pad + if self.flags & 0x20 != 0 { 5 } else { 0 },
            2 => 5,
            3 | 8 => 4,
            5 => pad + 4,
            6 | 7 => 8,
            _ => 0,
        };
        if (self.length as usize) < fields {
            return Err(Error::Length);
        }
        Ok(fields)
    }
}

/// A bounded parser for a frame header.
pub struct HeaderParser {
    bytes: Array<HEADER_LEN>,
}

impl Parse for HeaderParser {
    type Out<'a> = FrameHeader;
    type Error = Error;

    fn feed(&mut self, input: &[u8]) -> Result<(usize, Fed<FrameHeader>), Error> {
        let (used, fed) = self.bytes.feed(input)?;
        Ok((
            used,
            fed.map(|[a, b, c, kind, flags, s0, s1, s2, s3]| FrameHeader {
                length: u32::from_be_bytes([0, a, b, c]),
                kind,
                flags,
                stream: u32::from_be_bytes([s0, s1, s2, s3]) & MAX_WINDOW,
            }),
        ))
    }

    fn end(&mut self) -> Result<Option<FrameHeader>, Error> {
        self.bytes.end()?;
        Ok(None)
    }

    fn reset(&mut self) {
        self.bytes.reset();
    }
}

/// A frame's typed payload. Every span is relative to the frame's start,
/// including the spans in a SETTINGS list. Unknown bytes remain inspectable.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Payload {
    /// DATA, excluding its optional padding.
    Data { data: Span, padding: Option<Span> },
    /// HEADERS, including optional deprecated priority fields.
    Headers {
        fragment: Span,
        priority: Option<Dependency>,
        padding: Option<Span>,
    },
    /// PRIORITY, with its raw weight and dependency.
    Priority(Dependency),
    /// RST_STREAM, retaining unknown error codes.
    Reset(u32),
    /// SETTINGS, retaining order, duplicates, and unknown identifiers.
    Settings(List<Setting>),
    /// PUSH_PROMISE, with a nonzero promised stream identifier.
    PushPromise {
        promised: u32,
        fragment: Span,
        padding: Option<Span>,
    },
    /// PING's eight opaque octets.
    Ping([u8; 8]),
    /// GOAWAY, retaining unknown error codes and opaque debug octets.
    GoAway {
        last_stream: u32,
        code: u32,
        debug: Span,
    },
    /// WINDOW_UPDATE's nonzero 31-bit increment.
    WindowUpdate(u32),
    /// CONTINUATION's field block fragment.
    Continuation(Span),
    /// An unrecognized type and its uninterpreted payload.
    Unknown { kind: u8, bytes: Span },
}

/// One frame. The emitter derives its length from the payload and padding.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Frame {
    /// Zero for connection frames; nonzero for stream frames.
    pub stream: u32,
    /// Flags, including unused bits on received frames.
    pub flags: u8,
    /// The fields and spans selected by the frame type.
    pub payload: Payload,
}

fn word(bytes: &[u8]) -> Result<u32, Error> {
    let [a, b, c, d, ..] = bytes else {
        return Err(Error::Length);
    };
    Ok(u32::from_be_bytes([*a, *b, *c, *d]))
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum State {
    Header,
    Fields,
    Body,
    Padding,
    Given,
}

/// Reads a frame with constant scratch, without keeping payload bytes.
pub struct FrameParser {
    header: HeaderParser,
    seen: FrameHeader,
    fields: Scratch<8>,
    setting: Array<6>,
    state: State,
    read: usize,
    want: usize,
    left: usize,
    pad: usize,
    payload: Payload,
}

impl Frame {
    /// Starts at a frame header. Read the client preface separately.
    pub const fn parser() -> FrameParser {
        FrameParser {
            header: FrameHeader::parser(),
            seen: FrameHeader {
                length: 0,
                kind: 0,
                flags: 0,
                stream: 0,
            },
            fields: Scratch::new(),
            setting: Array::new(),
            state: State::Header,
            read: 0,
            want: 0,
            left: 0,
            pad: 0,
            payload: Payload::Ping([0; 8]),
        }
    }
}

impl FrameParser {
    fn begin_body(&mut self) -> Result<(), Error> {
        let header = self.seen;
        let mut fields = self.fields.bytes();
        let end = HEADER_LEN
            .checked_add(header.length as usize)
            .ok_or(Error::Length)?;
        let padding = if matches!(header.kind, 0 | 1 | 5) && header.flags & 8 != 0 {
            let (&pad, tail) = fields.split_first().ok_or(Error::Length)?;
            fields = tail;
            self.pad = usize::from(pad);
            Some(Span {
                start: end.checked_sub(self.pad).ok_or(Error::Padding)?,
                end,
            })
        } else {
            self.pad = 0;
            None
        };
        let content_end = end.checked_sub(self.pad).ok_or(Error::Padding)?;
        let start = HEADER_LEN.checked_add(self.want).ok_or(Error::Length)?;
        self.left = content_end.checked_sub(start).ok_or(Error::Padding)?;
        let content = Span {
            start,
            end: content_end,
        };
        let priority = if header.kind == 2 || (header.kind == 1 && header.flags & 0x20 != 0) {
            let (_, fed) = Dependency::parser().feed(fields).map_err(Error::from)?;
            match fed {
                Fed::Last(value) => Some(value),
                _ => return Err(Error::Length),
            }
        } else {
            None
        };
        self.payload = match header.kind {
            0 => Payload::Data {
                data: content,
                padding,
            },
            1 => Payload::Headers {
                fragment: content,
                priority,
                padding,
            },
            2 => Payload::Priority(priority.ok_or(Error::Length)?),
            3 => Payload::Reset(word(fields)?),
            4 => Payload::Settings(List::new(content, self.left / 6)),
            5 => {
                let promised = word(fields)? & MAX_WINDOW;
                if promised == 0 {
                    return Err(Error::Stream);
                }
                Payload::PushPromise {
                    promised,
                    fragment: content,
                    padding,
                }
            }
            6 => Payload::Ping(fields.try_into().map_err(|_| Error::Length)?),
            7 => Payload::GoAway {
                last_stream: word(fields)? & MAX_WINDOW,
                code: word(rest(fields, 4))?,
                debug: content,
            },
            8 => {
                let increment = word(fields)? & MAX_WINDOW;
                if increment == 0 {
                    return Err(Error::Window);
                }
                Payload::WindowUpdate(increment)
            }
            9 => Payload::Continuation(content),
            kind => Payload::Unknown {
                kind,
                bytes: content,
            },
        };
        self.state = State::Body;
        Ok(())
    }
}

impl Parse for FrameParser {
    type Out<'a> = Frame;
    type Error = Error;

    fn feed(&mut self, input: &[u8]) -> Result<(usize, Fed<Frame>), Error> {
        let mut used = 0usize;
        loop {
            let more = rest(input, used);
            let count = match self.state {
                State::Given => return Ok((used, Fed::Nothing)),
                State::Header => {
                    let (count, fed) = self.header.feed(more)?;
                    if let Fed::Last(header) = fed {
                        self.want = header.fields()?;
                        self.seen = header;
                        self.state = State::Fields;
                    }
                    count
                }
                State::Fields if self.fields.len() == self.want => {
                    self.begin_body()?;
                    continue;
                }
                State::Fields => {
                    let count = self.want.saturating_sub(self.fields.len()).min(more.len());
                    self.fields
                        .extend(more.get(..count).ok_or(Error::Length)?)
                        .map_err(|_| Error::Length)?;
                    count
                }
                State::Body if self.left == 0 => {
                    self.state = State::Padding;
                    continue;
                }
                State::Body => {
                    let count = self.left.min(more.len());
                    let bytes = more.get(..count).ok_or(Error::Length)?;
                    let count = if self.seen.kind == 4 {
                        let (count, fed) = self.setting.feed(bytes)?;
                        if let Fed::Last(bytes) = fed {
                            let _ = Setting::parser().feed(&bytes)?;
                            self.setting.reset();
                        }
                        count
                    } else {
                        count
                    };
                    self.left = self.left.checked_sub(count).ok_or(Error::Length)?;
                    count
                }
                State::Padding if self.pad == 0 => {
                    self.state = State::Given;
                    return Ok((
                        used,
                        Fed::Last(Frame {
                            stream: self.seen.stream,
                            flags: self.seen.flags,
                            payload: self.payload,
                        }),
                    ));
                }
                State::Padding => {
                    let count = self.pad.min(more.len());
                    if more
                        .get(..count)
                        .ok_or(Error::Length)?
                        .iter()
                        .any(|&b| b != 0)
                    {
                        return Err(Error::PaddingOctets);
                    }
                    self.pad = self.pad.checked_sub(count).ok_or(Error::Length)?;
                    count
                }
            };
            self.read = self.read.checked_add(count).ok_or(Error::Length)?;
            used = used.checked_add(count).ok_or(Error::Length)?;
            if count == 0 {
                return Ok((used, Fed::Nothing));
            }
        }
    }

    fn end(&mut self) -> Result<Option<Frame>, Error> {
        if self.read == 0 || self.state == State::Given {
            Ok(None)
        } else {
            Err(Error::Cut)
        }
    }

    fn reset(&mut self) {
        *self = Frame::parser();
    }
}

/// Writes a frame, borrowing every variable-length field from its storage.
pub struct PutFrame<'a> {
    header: PutArray<HEADER_LEN>,
    fields: Scratch<8>,
    at: usize,
    content: PutBytes<'a>,
    padding: PutBytes<'a>,
}

impl Emit for PutFrame<'_> {
    fn emit(&mut self, out: &mut [u8]) -> (usize, bool) {
        let (mut written, done) = self.header.emit(out);
        if !done {
            return (written, false);
        }
        let fields = rest(self.fields.bytes(), self.at);
        let (count, done) = PutBytes::new(fields).emit(room(out, written));
        self.at = self.at.saturating_add(count);
        written = written.saturating_add(count);
        if !done {
            return (written, false);
        }
        let (count, done) = self.content.emit(room(out, written));
        written = written.saturating_add(count);
        if !done {
            return (written, false);
        }
        let (count, done) = self.padding.emit(room(out, written));
        (written.saturating_add(count), done)
    }
}

fn put_fields(fields: &mut Scratch<8>, bytes: &[u8]) -> Result<(), Error> {
    fields.extend(bytes).map_err(|_| Error::Length)
}

fn put_dependency(fields: &mut Scratch<8>, dependency: Dependency) -> Result<(), Error> {
    let _ = Dependency::emitter(&dependency, &[])?;
    put_fields(
        fields,
        &(dependency.node.stream | (dependency.node.exclusive << 31)).to_be_bytes(),
    )?;
    put_fields(fields, &[dependency.weight])
}

impl Frame {
    /// Validates the fields and spans before emitting anything. Length and
    /// pad length are derived; an ACK SETTINGS must have an empty list.
    pub fn emitter<'a>(&self, storage: &'a [u8]) -> Result<PutFrame<'a>, Error> {
        let mut fields = Scratch::new();
        let get = |span: Span| span.of(storage).ok_or(Error::Shape(Flaw::Span));
        let mut content = &[][..];
        let mut padding = &[][..];
        let padded = match self.payload {
            Payload::Data { padding, .. }
            | Payload::Headers { padding, .. }
            | Payload::PushPromise { padding, .. } => Some(padding),
            _ => None,
        };
        if let Some(span) = padded {
            if span.is_some() != (self.flags & 8 != 0) {
                return Err(Error::Padding);
            }
            if let Some(span) = span {
                padding = get(span)?;
                let length = u8::try_from(padding.len()).map_err(|_| Error::Padding)?;
                if padding.iter().any(|&byte| byte != 0) {
                    return Err(Error::PaddingOctets);
                }
                put_fields(&mut fields, &[length])?;
            }
        }
        let kind = match self.payload {
            Payload::Data { data, .. } => {
                content = get(data)?;
                0
            }
            Payload::Headers {
                fragment, priority, ..
            } => {
                if priority.is_some() != (self.flags & 0x20 != 0) {
                    return Err(Error::Priority);
                }
                if let Some(priority) = priority {
                    put_dependency(&mut fields, priority)?;
                }
                content = get(fragment)?;
                1
            }
            Payload::Priority(priority) => {
                put_dependency(&mut fields, priority)?;
                2
            }
            Payload::Reset(code) => {
                put_fields(&mut fields, &code.to_be_bytes())?;
                3
            }
            Payload::Settings(entries) => {
                let _ = ListOf::<Setting>::emitter(&entries, storage)?;
                content = get(entries.span)?;
                4
            }
            Payload::PushPromise {
                promised, fragment, ..
            } => {
                if promised == 0 || promised > MAX_WINDOW {
                    return Err(Error::Stream);
                }
                put_fields(&mut fields, &promised.to_be_bytes())?;
                content = get(fragment)?;
                5
            }
            Payload::Ping(opaque) => {
                put_fields(&mut fields, &opaque)?;
                6
            }
            Payload::GoAway {
                last_stream,
                code,
                debug,
            } => {
                if last_stream > MAX_WINDOW {
                    return Err(Error::Stream);
                }
                put_fields(&mut fields, &last_stream.to_be_bytes())?;
                put_fields(&mut fields, &code.to_be_bytes())?;
                content = get(debug)?;
                7
            }
            Payload::WindowUpdate(increment) => {
                if increment == 0 || increment > MAX_WINDOW {
                    return Err(Error::Window);
                }
                put_fields(&mut fields, &increment.to_be_bytes())?;
                8
            }
            Payload::Continuation(fragment) => {
                content = get(fragment)?;
                9
            }
            Payload::Unknown { kind, bytes } => {
                if kind <= 9 {
                    return Err(Error::Kind);
                }
                content = get(bytes)?;
                kind
            }
        };
        let length = fields
            .len()
            .checked_add(content.len())
            .and_then(|n| n.checked_add(padding.len()))
            .ok_or(Error::Length)?;
        let header = FrameHeader {
            length: u32::try_from(length).map_err(|_| Error::Length)?,
            kind,
            flags: self.flags,
            stream: self.stream,
        };
        header.fields()?;
        Ok(PutFrame {
            header: header.emitter()?,
            fields,
            at: 0,
            content: PutBytes::new(content),
            padding: PutBytes::new(padding),
        })
    }
}

fn show_number<V: View>(name: &'static str, value: u32, start: usize, len: usize, view: &mut V) {
    let span = Span {
        start,
        end: start.saturating_add(len),
    };
    view.field(Name::Is(name), span, Value::Number(value.into()));
}

fn show_stream<V: View>(name: &'static str, value: u32, start: usize, bytes: &[u8], view: &mut V) {
    let span = Span {
        start,
        end: start.saturating_add(4),
    };
    let reserved = bytes.get(start).map_or(0, |byte| u64::from(byte >> 7));
    view.field(
        Name::Is("reserved"),
        span,
        Value::Bits {
            value: reserved,
            below: 31,
            width: 1,
        },
    );
    view.field(
        Name::Is(name),
        span,
        Value::Bits {
            value: value.into(),
            below: 0,
            width: 31,
        },
    );
}

fn show_bytes<V: View>(name: &'static str, span: Span, bytes: &[u8], view: &mut V) {
    let value = match span.of(bytes) {
        Some(bytes) => Value::Bytes(bytes),
        None => Value::Missing,
    };
    view.field(Name::Is(name), span, value);
}

fn show_header<V: View>(header: FrameHeader, bytes: &[u8], view: &mut V) {
    view.open(
        Name::Is("frame header"),
        Span {
            start: 0,
            end: HEADER_LEN,
        },
    );
    show_number("length", header.length, 0, 3, view);
    show_number("type", header.kind.into(), 3, 1, view);
    show_number("flags", header.flags.into(), 4, 1, view);
    show_stream("stream", header.stream, 5, bytes, view);
    view.close();
}

impl Show for HeaderParser {
    fn show<V: View>(&self, found: &FrameHeader, place: Place<'_>, view: &mut V) {
        show_header(
            *found,
            rest(place.input, place.at.start),
            &mut Moved::new(view, place.at.start),
        );
    }
}

impl Show for FrameParser {
    fn show<V: View>(&self, found: &Frame, place: Place<'_>, view: &mut V) {
        view.open(Name::Is("frame"), place.at);
        let bytes = rest(place.input, place.at.start);
        let mut view = Moved::new(view, place.at.start);
        show_header(self.seen, bytes, &mut view);
        let padding = match found.payload {
            Payload::Data { padding, .. }
            | Payload::Headers { padding, .. }
            | Payload::PushPromise { padding, .. } => padding,
            _ => None,
        };
        let mut at = HEADER_LEN;
        if let Some(padding) = padding {
            show_number("pad length", padding.len() as u32, at, 1, &mut view);
            at = at.saturating_add(1);
        }
        match found.payload {
            Payload::Data { data, .. } => show_bytes("data", data, bytes, &mut view),
            Payload::Headers {
                fragment, priority, ..
            } => {
                if let Some(priority) = priority {
                    Dependency::show(&priority, Name::Is("priority"), at, bytes, &mut view);
                }
                show_bytes("fragment", fragment, bytes, &mut view);
            }
            Payload::Priority(priority) => {
                Dependency::show(&priority, Name::Is("priority"), at, bytes, &mut view);
            }
            Payload::Reset(code) => show_number("error code", code, at, 4, &mut view),
            Payload::Settings(entries) => {
                ListOf::<Setting>::show(&entries, Name::Is("settings"), at, bytes, &mut view);
            }
            Payload::PushPromise {
                promised, fragment, ..
            } => {
                show_stream("promised stream", promised, at, bytes, &mut view);
                show_bytes("fragment", fragment, bytes, &mut view);
            }
            Payload::Ping(opaque) => {
                view.field(
                    Name::Is("opaque"),
                    Span {
                        start: at,
                        end: at.saturating_add(8),
                    },
                    Value::Bytes(&opaque),
                );
            }
            Payload::GoAway {
                last_stream,
                code,
                debug,
            } => {
                show_stream("last stream", last_stream, at, bytes, &mut view);
                show_number("error code", code, at.saturating_add(4), 4, &mut view);
                show_bytes("debug", debug, bytes, &mut view);
            }
            Payload::WindowUpdate(increment) => {
                show_stream("increment", increment, at, bytes, &mut view);
            }
            Payload::Continuation(fragment) => show_bytes("fragment", fragment, bytes, &mut view),
            Payload::Unknown { bytes: payload, .. } => {
                show_bytes("payload", payload, bytes, &mut view)
            }
        }
        if let Some(padding) = padding {
            show_bytes("padding", padding, bytes, &mut view);
        }
        view.close();
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::drive::{Token, Varied, emit_in, same_however_cut};
    use std::vec::Vec;

    fn in_rooms<E: Emit>(make: impl Fn() -> E) -> Vec<u8> {
        let bytes = emit_in(make(), 4096);
        for room in [1, 2, 7] {
            assert_eq!(emit_in(make(), room), bytes);
        }
        bytes
    }

    fn span(bytes: &[u8]) -> Span {
        Span {
            start: 0,
            end: bytes.len(),
        }
    }

    fn note(frame: Frame, storage: &[u8]) -> Vec<Token> {
        let mut tokens = vec![Token::Mark(format!("{} {}", frame.stream, frame.flags))];
        let (message, content, padding) = match frame.payload {
            Payload::Data { data, padding } => ("data".into(), Some(data), padding),
            Payload::Headers {
                fragment,
                priority,
                padding,
            } => (format!("headers {priority:?}"), Some(fragment), padding),
            Payload::Priority(priority) => (format!("priority {priority:?}"), None, None),
            Payload::Reset(code) => (format!("reset {code}"), None, None),
            Payload::Settings(entries) => {
                let values: Vec<_> = entries.items(storage).collect();
                assert_eq!(entries.count, values.len());
                (format!("settings {values:?}"), None, None)
            }
            Payload::PushPromise {
                promised,
                fragment,
                padding,
            } => (format!("push {promised}"), Some(fragment), padding),
            Payload::Ping(opaque) => (format!("ping {opaque:?}"), None, None),
            Payload::GoAway {
                last_stream,
                code,
                debug,
            } => (format!("goaway {last_stream} {code}"), Some(debug), None),
            Payload::WindowUpdate(increment) => (format!("window {increment}"), None, None),
            Payload::Continuation(fragment) => ("continuation".into(), Some(fragment), None),
            Payload::Unknown { kind, bytes } => (format!("unknown {kind}"), Some(bytes), None),
        };
        tokens.push(Token::Mark(message));
        if let Some(content) = content {
            let bytes = content.of(storage).expect("content span");
            if !bytes.is_empty() {
                tokens.push(Token::Data(bytes.to_vec()));
            }
        }
        tokens.push(Token::Mark(format!("padding {}", padding.is_some())));
        if let Some(padding) = padding {
            let bytes = padding.of(storage).expect("padding span");
            if !bytes.is_empty() {
                tokens.push(Token::Data(bytes.to_vec()));
            }
        }
        tokens
    }

    fn parse(bytes: &[u8]) -> Result<Frame, Error> {
        let (used, fed) = Frame::parser().feed(bytes)?;
        assert_eq!(used, bytes.len());
        if let Fed::Last(frame) = fed {
            Ok(frame)
        } else {
            Err(Error::Cut)
        }
    }

    fn raw(kind: u8, flags: u8, stream: u32, payload: &[u8]) -> Vec<u8> {
        let header = FrameHeader {
            length: payload.len() as u32,
            kind,
            flags,
            stream,
        };
        let mut bytes = emit_in(header.emitter().expect("header fields"), 7);
        bytes.extend_from_slice(payload);
        bytes
    }

    fn dep(stream: u32, exclusive: u32, weight: u8) -> Dependency {
        Dependency {
            node: DependencyWord { stream, exclusive },
            weight,
        }
    }

    fn samples() -> Vec<(Frame, Vec<u8>)> {
        let mut samples = Vec::new();
        for data in [b"".as_slice(), b"octets\0\xff"] {
            let content = span(data);
            for stream in [1, MAX_WINDOW] {
                for padded in [None, Some(0), Some(3)] {
                    let mut storage = data.to_vec();
                    let padding = padded.map(|len| {
                        storage.extend_from_slice(&[0; 3][..len]);
                        Span {
                            start: data.len(),
                            end: storage.len(),
                        }
                    });
                    let flags = if padding.is_some() { 8 } else { 0 };
                    for end in [0, 1] {
                        samples.push((
                            Frame {
                                stream,
                                flags: flags | end,
                                payload: Payload::Data {
                                    data: content,
                                    padding,
                                },
                            },
                            storage.clone(),
                        ));
                    }
                    for priority in [None, Some(dep(0, 0, 0)), Some(dep(MAX_WINDOW, 1, 255))] {
                        let flags = flags | 5 | if priority.is_some() { 0x20 } else { 0 };
                        samples.push((
                            Frame {
                                stream,
                                flags,
                                payload: Payload::Headers {
                                    fragment: content,
                                    priority,
                                    padding,
                                },
                            },
                            storage.clone(),
                        ));
                    }
                    for promised in [2, MAX_WINDOW] {
                        samples.push((
                            Frame {
                                stream,
                                flags: flags | 4,
                                payload: Payload::PushPromise {
                                    promised,
                                    fragment: content,
                                    padding,
                                },
                            },
                            storage.clone(),
                        ));
                    }
                }
                samples.push((
                    Frame {
                        stream,
                        flags: 4,
                        payload: Payload::Continuation(content),
                    },
                    data.to_vec(),
                ));
                for priority in [dep(0, 0, 0), dep(MAX_WINDOW, 1, 255)] {
                    samples.push((
                        Frame {
                            stream,
                            flags: 0,
                            payload: Payload::Priority(priority),
                        },
                        Vec::new(),
                    ));
                }
                for code in [0, u32::MAX] {
                    samples.push((
                        Frame {
                            stream,
                            flags: 0,
                            payload: Payload::Reset(code),
                        },
                        Vec::new(),
                    ));
                    samples.push((
                        Frame {
                            stream: 0,
                            flags: 0,
                            payload: Payload::GoAway {
                                last_stream: stream,
                                code,
                                debug: content,
                            },
                        },
                        data.to_vec(),
                    ));
                }
                for increment in [1, MAX_WINDOW] {
                    for stream in [0, stream] {
                        samples.push((
                            Frame {
                                stream,
                                flags: 0,
                                payload: Payload::WindowUpdate(increment),
                            },
                            Vec::new(),
                        ));
                    }
                }
                for kind in [10, 255] {
                    samples.push((
                        Frame {
                            stream,
                            flags: 0,
                            payload: Payload::Unknown {
                                kind,
                                bytes: content,
                            },
                        },
                        data.to_vec(),
                    ));
                }
            }
        }
        for opaque in [[0; 8], [255; 8], *b"opaque!!"] {
            for flags in [0, 1] {
                samples.push((
                    Frame {
                        stream: 0,
                        flags,
                        payload: Payload::Ping(opaque),
                    },
                    Vec::new(),
                ));
            }
        }
        let settings = [
            Setting { id: 1, value: 4096 },
            Setting { id: 1, value: 0 },
            Setting { id: 2, value: 1 },
            Setting {
                id: 3,
                value: u32::MAX,
            },
            Setting {
                id: 4,
                value: MAX_WINDOW,
            },
            Setting {
                id: 5,
                value: MAX_FRAME_SIZE as u32,
            },
            Setting {
                id: 6,
                value: u32::MAX,
            },
            Setting { id: 8, value: 0 },
            Setting {
                id: u16::MAX,
                value: u32::MAX,
            },
        ];
        let mut storage = Vec::new();
        for entry in settings {
            storage.extend(emit_in(Setting::emitter(&entry, &[]).expect("setting"), 7));
            let entries = List::new(span(&storage), storage.len() / 6);
            samples.push((
                Frame {
                    stream: 0,
                    flags: 0,
                    payload: Payload::Settings(entries),
                },
                storage.clone(),
            ));
        }
        for flags in [0, 1] {
            samples.push((
                Frame {
                    stream: 0,
                    flags,
                    payload: Payload::Settings(List::EMPTY),
                },
                Vec::new(),
            ));
        }
        samples
    }

    #[test]
    fn http2_frames_round_trip_across_every_input_cut_and_output_room() {
        for (message, storage) in samples() {
            let wire = in_rooms(|| message.emitter(&storage).expect("valid frame"));
            let source = wire.as_slice();
            let found = same_however_cut(Frame::parser, source, |_, _, found, last, tokens| {
                assert!(last);
                tokens.extend(note(found, source));
            })
            .expect("frame parses at every cut");
            assert_eq!(found, note(message, &storage));
        }
    }

    #[test]
    fn http2_fixed_messages_round_trip_across_every_cut_and_room() {
        let preface = Preface { magic: *PREFACE };
        let bytes = in_rooms(|| Preface::emitter(&preface, &[]).expect("preface"));
        let found = same_however_cut(Preface::parser, &bytes, |_, _, found, last, tokens| {
            assert!(last);
            tokens.push(Token::Mark(format!("{found:?}")));
        })
        .expect("preface at every cut");
        assert_eq!(found, vec![Token::Mark(format!("{preface:?}"))]);
        for length in [0, 1, DEFAULT_FRAME_SIZE as u32, MAX_FRAME_SIZE as u32] {
            for stream in [0, 1, MAX_WINDOW] {
                let header = FrameHeader {
                    length,
                    stream,
                    kind: 255,
                    flags: 0x2d,
                };
                let bytes = in_rooms(|| header.emitter().expect("header"));
                let found =
                    same_however_cut(FrameHeader::parser, &bytes, |_, _, found, last, tokens| {
                        assert!(last);
                        tokens.push(Token::Mark(format!("{found:?}")));
                    })
                    .expect("header at every cut");
                assert_eq!(found, vec![Token::Mark(format!("{header:?}"))]);
            }
        }
        for message in [dep(0, 0, 0), dep(MAX_WINDOW, 1, 255), dep(7, 0, 19)] {
            let bytes = in_rooms(|| Dependency::emitter(&message, &[]).expect("dependency"));
            let found =
                same_however_cut(Dependency::parser, &bytes, |_, _, found, last, tokens| {
                    assert!(last);
                    tokens.push(Token::Mark(format!("{found:?}")));
                })
                .expect("dependency at every cut");
            assert_eq!(found, vec![Token::Mark(format!("{message:?}"))]);
        }
        for message in [
            Setting { id: 1, value: 4096 },
            Setting {
                id: 5,
                value: 16384,
            },
            Setting {
                id: 65535,
                value: u32::MAX,
            },
        ] {
            let bytes = in_rooms(|| Setting::emitter(&message, &[]).expect("setting"));
            let found = same_however_cut(Setting::parser, &bytes, |_, _, found, last, tokens| {
                assert!(last);
                tokens.push(Token::Mark(format!("{found:?}")));
            })
            .expect("setting at every cut");
            assert_eq!(found, vec![Token::Mark(format!("{message:?}"))]);
        }
    }

    #[test]
    fn http2_lengths_and_counts_describe_exactly_their_fields() {
        for (message, storage) in samples() {
            let bytes = emit_in(message.emitter(&storage).expect("frame"), 4096);
            let (_, fed) = FrameHeader::parser().feed(&bytes).expect("header");
            let Fed::Last(header) = fed else {
                panic!("whole header")
            };
            assert_eq!(header.length as usize, bytes.len() - HEADER_LEN);
            let found = parse(&bytes).expect("frame");
            let (padding, content, fixed) = match found.payload {
                Payload::Data { data, padding } => (padding, data.len(), 0),
                Payload::Headers {
                    fragment,
                    priority,
                    padding,
                } => (
                    padding,
                    fragment.len(),
                    if priority.is_some() { 5 } else { 0 },
                ),
                Payload::PushPromise {
                    fragment, padding, ..
                } => (padding, fragment.len(), 4),
                Payload::Settings(entries) => {
                    assert_eq!(
                        entries.span.len(),
                        entries.count * Setting::size(&Setting { id: 0, value: 0 })
                    );
                    assert_eq!(entries.count, entries.items(&bytes).count());
                    assert_eq!(header.length as usize, entries.span.len());
                    continue;
                }
                _ => continue,
            };
            let overhead = if let Some(padding) = padding {
                assert_eq!(usize::from(bytes[HEADER_LEN]), padding.len());
                padding.len() + 1
            } else {
                0
            };
            assert_eq!(header.length as usize, fixed + content + overhead);
        }
    }

    #[test]
    fn http2_views_cover_each_field_at_its_wire_position() {
        use crate::drive::{Kept, Tree};
        use fictionet_codec::view::read;

        for (message, storage) in samples() {
            let wire = emit_in(message.emitter(&storage).expect("frame"), 7);
            let mut capture = b"capture".to_vec();
            let start = capture.len();
            capture.extend_from_slice(&wire);
            let mut tree = Tree::default();
            let end = read(&mut Frame::parser(), &capture, start, &mut tree).expect("view a frame");
            assert_eq!(end, capture.len());
            tree.closed();
            tree.covers(Span { start, end });
            for leaf in &tree.leaves {
                let bytes = leaf.span.of(&capture).expect("field in capture");
                match &leaf.value {
                    Kept::Number(value) => {
                        let wire_value = bytes.iter().fold(0u128, |n, b| n << 8 | u128::from(*b));
                        assert_eq!(*value, wire_value);
                    }
                    Kept::Bits {
                        value,
                        below,
                        width,
                    } => {
                        let wire_value = bytes.iter().fold(0u64, |n, b| n << 8 | u64::from(*b));
                        assert_eq!(
                            *value,
                            fictionet_codec::layout::bits_of(wire_value, *below, *width)
                        );
                    }
                    Kept::Bytes(value) => assert_eq!(value, bytes),
                    other => panic!("a frame field must have bytes or a number: {other:?}"),
                }
            }
            let mut tree = Tree::default();
            let end = read(&mut FrameHeader::parser(), &capture, start, &mut tree)
                .expect("view a header");
            assert_eq!(end, start + HEADER_LEN);
            tree.closed();
            tree.covers(Span { start, end });
        }
        let preface = Preface { magic: *PREFACE };
        let wire = emit_in(Preface::emitter(&preface, &[]).expect("preface"), 7);
        let mut tree = Tree::default();
        read(&mut Preface::parser(), &wire, 0, &mut tree).expect("view a preface");
        tree.closed();
        tree.covers(span(&wire));
    }

    #[test]
    fn http2_stream_and_connection_frames_require_their_stream_scope() {
        for (message, storage) in samples() {
            let wire = emit_in(message.emitter(&storage).expect("frame"), 4096);
            let kind = wire[3];
            let mut wrong = wire;
            match kind {
                0..=3 | 5 | 9 => wrong[5..9].copy_from_slice(&0u32.to_be_bytes()),
                4 | 6 | 7 => wrong[5..9].copy_from_slice(&1u32.to_be_bytes()),
                _ => continue,
            }
            assert_eq!(Frame::parser().feed(&wrong).err(), Some(Error::Stream));
            let mut wrong = message;
            wrong.stream = if message.stream == 0 { 1 } else { 0 };
            assert_eq!(wrong.emitter(&storage).err(), Some(Error::Stream));
        }
    }

    #[test]
    fn http2_fixed_payload_lengths_and_settings_ack_are_enforced() {
        for (kind, stream, lengths) in [
            (2, 1, &[0, 4, 6][..]),
            (3, 1, &[0, 3, 5]),
            (6, 0, &[0, 7, 9]),
            (8, 1, &[0, 3, 5]),
            (7, 0, &[0, 1, 7]),
            (4, 0, &[1, 5, 7]),
        ] {
            for &length in lengths {
                let wire = raw(kind, 0, stream, &vec![0; length]);
                assert_eq!(Frame::parser().feed(&wire).err(), Some(Error::Length));
            }
        }
        let setting = Setting { id: 1, value: 4096 };
        let payload = emit_in(Setting::emitter(&setting, &[]).expect("setting"), 7);
        assert_eq!(
            Frame::parser().feed(&raw(4, 1, 0, &payload)).err(),
            Some(Error::Length)
        );
        let message = Frame {
            stream: 0,
            flags: 1,
            payload: Payload::Settings(List::new(span(&payload), 1)),
        };
        assert_eq!(message.emitter(&payload).err(), Some(Error::Length));
    }

    #[test]
    fn http2_padding_fits_after_all_mandatory_fields() {
        for (kind, flags, payload, error) in [
            (0, 8, &[][..], Error::Length),
            (0, 8, &[1], Error::Padding),
            (0, 8, &[2, 0], Error::Padding),
            (1, 0x28, &[0; 5], Error::Length),
            (1, 0x28, &[1, 0, 0, 0, 0, 0], Error::Padding),
            (5, 8, &[0; 4], Error::Length),
            (5, 8, &[1, 0, 0, 0, 2], Error::Padding),
        ] {
            assert_eq!(
                Frame::parser().feed(&raw(kind, flags, 1, payload)).err(),
                Some(error)
            );
        }
        let empty = Span::EMPTY;
        for (flags, padding) in [(8, None), (0, Some(empty))] {
            let message = Frame {
                stream: 1,
                flags,
                payload: Payload::Data {
                    data: empty,
                    padding,
                },
            };
            assert_eq!(message.emitter(&[]).err(), Some(Error::Padding));
        }
        let storage = [0; 256];
        let message = Frame {
            stream: 1,
            flags: 8,
            payload: Payload::Data {
                data: empty,
                padding: Some(span(&storage)),
            },
        };
        assert_eq!(message.emitter(&storage).err(), Some(Error::Padding));
    }

    #[test]
    fn http2_padding_octets_are_zero_when_read_and_written() {
        for kind in [0, 1, 5] {
            let payload: &[u8] = if kind == 5 {
                &[1, 0, 0, 0, 2, 1]
            } else {
                &[1, 1]
            };
            assert_eq!(
                Frame::parser().feed(&raw(kind, 8, 1, payload)).err(),
                Some(Error::PaddingOctets)
            );
        }
        let message = Frame {
            stream: 1,
            flags: 8,
            payload: Payload::Data {
                data: Span::EMPTY,
                padding: Some(Span { start: 0, end: 1 }),
            },
        };
        assert_eq!(message.emitter(&[1]).err(), Some(Error::PaddingOctets));
    }

    #[test]
    fn http2_priority_presence_matches_its_flag_and_bit_widths() {
        for (flags, priority) in [(0, Some(dep(0, 0, 1))), (0x20, None)] {
            let message = Frame {
                stream: 1,
                flags,
                payload: Payload::Headers {
                    fragment: Span::EMPTY,
                    priority,
                    padding: None,
                },
            };
            assert_eq!(message.emitter(&[]).err(), Some(Error::Priority));
        }
        for dependency in [dep(MAX_WINDOW + 1, 0, 0), dep(0, 2, 0)] {
            assert!(Dependency::emitter(&dependency, &[]).is_err());
            let message = Frame {
                stream: 1,
                flags: 0,
                payload: Payload::Priority(dependency),
            };
            assert!(message.emitter(&[]).is_err());
        }
    }

    fn setting_rule(id: u16, good: &[u32], bad: &[u32]) {
        for &value in good {
            let message = Setting { id, value };
            let bytes = in_rooms(|| Setting::emitter(&message, &[]).expect("allowed setting"));
            assert_eq!(
                Setting::parser().feed(&bytes),
                Ok((bytes.len(), Fed::Last(message)))
            );
        }
        for &value in bad {
            let message = Setting { id, value };
            assert_eq!(Setting::emitter(&message, &[]).err(), Some(Error::Setting));
            let mut bytes = id.to_be_bytes().to_vec();
            bytes.extend_from_slice(&value.to_be_bytes());
            assert_eq!(Setting::parser().feed(&bytes).err(), Some(Error::Setting));
            assert_eq!(
                Frame::parser().feed(&raw(4, 0, 0, &bytes)).err(),
                Some(Error::Setting)
            );
        }
    }

    #[test]
    fn http2_boolean_settings_are_zero_or_one() {
        for id in [2, 8] {
            setting_rule(id, &[0, 1], &[2, u32::MAX]);
        }
    }

    #[test]
    fn http2_initial_window_setting_fits_in_thirty_one_bits() {
        setting_rule(4, &[0, 1, MAX_WINDOW], &[MAX_WINDOW + 1, u32::MAX]);
    }

    #[test]
    fn http2_maximum_frame_setting_is_within_the_protocol_range() {
        setting_rule(
            5,
            &[DEFAULT_FRAME_SIZE as u32, MAX_FRAME_SIZE as u32],
            &[
                0,
                DEFAULT_FRAME_SIZE as u32 - 1,
                MAX_FRAME_SIZE as u32 + 1,
                u32::MAX,
            ],
        );
    }

    #[test]
    fn http2_other_setting_values_and_duplicate_identifiers_are_preserved() {
        for id in [0, 1, 3, 6, 65535] {
            setting_rule(id, &[0, 1, u32::MAX], &[]);
        }
        let values = [
            Setting { id: 1, value: 4096 },
            Setting { id: 1, value: 128 },
        ];
        let storage: Vec<_> = values
            .iter()
            .flat_map(|s| emit_in(Setting::emitter(s, &[]).expect("setting"), 7))
            .collect();
        let frame = parse(&raw(4, 0, 0, &storage)).expect("settings");
        let Payload::Settings(entries) = frame.payload else {
            panic!("settings")
        };
        let wire = raw(4, 0, 0, &storage);
        assert_eq!(entries.items(&wire).collect::<Vec<_>>(), values);
    }

    #[test]
    fn http2_window_increments_are_nonzero_and_fit_in_thirty_one_bits() {
        for stream in [0, 1] {
            for value in [0u32, 1 << 31] {
                assert_eq!(
                    Frame::parser()
                        .feed(&raw(8, 0, stream, &value.to_be_bytes()))
                        .err(),
                    Some(Error::Window)
                );
            }
            for increment in [0, MAX_WINDOW + 1, u32::MAX] {
                let message = Frame {
                    stream,
                    flags: 0,
                    payload: Payload::WindowUpdate(increment),
                };
                assert_eq!(message.emitter(&[]).err(), Some(Error::Window));
            }
        }
    }

    #[test]
    fn http2_promised_stream_is_nonzero_and_fits_in_thirty_one_bits() {
        for value in [0u32, 1 << 31] {
            assert_eq!(
                Frame::parser()
                    .feed(&raw(5, 4, 1, &value.to_be_bytes()))
                    .err(),
                Some(Error::Stream)
            );
        }
        for promised in [0, MAX_WINDOW + 1, u32::MAX] {
            let message = Frame {
                stream: 1,
                flags: 4,
                payload: Payload::PushPromise {
                    promised,
                    fragment: Span::EMPTY,
                    padding: None,
                },
            };
            assert_eq!(message.emitter(&[]).err(), Some(Error::Stream));
        }
    }

    #[test]
    fn http2_reserved_bits_are_ignored_on_input_and_zero_on_output() {
        for (message, storage) in samples() {
            let wire = emit_in(message.emitter(&storage).expect("frame"), 4096);
            assert_eq!(wire[5] & 0x80, 0);
            let mut reserved = wire.clone();
            reserved[5] |= 0x80;
            let position = match wire[3] {
                5 => Some(HEADER_LEN + usize::from(wire[4] & 8 != 0)),
                7 | 8 => Some(HEADER_LEN),
                _ => None,
            };
            if let Some(position) = position {
                assert_eq!(wire[position] & 0x80, 0);
                reserved[position] |= 0x80;
            }
            let found = parse(&reserved).expect("reserved bits ignored");
            assert_eq!(note(found, &reserved), note(message, &storage));
            assert_eq!(
                emit_in(found.emitter(&reserved).expect("reserved bits cleared"), 7),
                wire
            );
        }
    }

    #[test]
    fn http2_unused_flags_are_ignored_on_input_and_refused_on_output() {
        for (message, storage) in samples() {
            let mut wire = emit_in(message.emitter(&storage).expect("frame"), 4096);
            let unused = !defined_flags(wire[3]);
            if unused == 0 {
                continue;
            }
            wire[4] |= unused;
            let mut found = parse(&wire).expect("unused flags ignored");
            assert_eq!(found.emitter(&wire).err(), Some(Error::Flags));
            assert_eq!(found.flags, wire[4]);
            found.flags &= !unused;
            assert_eq!(note(found, &wire), note(message, &storage));
        }
    }

    #[test]
    fn http2_integer_ranges_and_unknown_payload_tags_are_checked_before_emission() {
        for header in [
            FrameHeader {
                length: MAX_FRAME_SIZE as u32 + 1,
                kind: 0,
                flags: 0,
                stream: 1,
            },
            FrameHeader {
                length: 0,
                kind: 0,
                flags: 0,
                stream: u32::MAX,
            },
        ] {
            assert!(header.emitter().is_err());
        }
        let message = Frame {
            stream: 0,
            flags: 0,
            payload: Payload::GoAway {
                last_stream: u32::MAX,
                code: 0,
                debug: Span::EMPTY,
            },
        };
        assert_eq!(message.emitter(&[]).err(), Some(Error::Stream));
        for kind in 0..=9 {
            let message = Frame {
                stream: 1,
                flags: 0,
                payload: Payload::Unknown {
                    kind,
                    bytes: Span::EMPTY,
                },
            };
            assert_eq!(message.emitter(&[]).err(), Some(Error::Kind));
        }
        let message = Frame {
            stream: u32::MAX,
            flags: 0,
            payload: Payload::Data {
                data: Span::EMPTY,
                padding: None,
            },
        };
        assert_eq!(message.emitter(&[]).err(), Some(Error::Stream));
        let storage = vec![0; MAX_FRAME_SIZE + 1];
        let message = Frame {
            stream: 1,
            flags: 0,
            payload: Payload::Data {
                data: span(&storage),
                padding: None,
            },
        };
        assert_eq!(message.emitter(&storage).err(), Some(Error::Length));
    }

    #[test]
    fn http2_unavailable_spans_and_incorrect_list_counts_are_errors() {
        for invalid in [
            Span { start: 0, end: 1 },
            Span { start: 1, end: 0 },
            Span {
                start: usize::MAX,
                end: usize::MAX,
            },
        ] {
            let message = Frame {
                stream: 1,
                flags: 0,
                payload: Payload::Data {
                    data: invalid,
                    padding: None,
                },
            };
            assert!(message.emitter(&[]).is_err());
        }
        for count in [0, 2, usize::MAX] {
            let entries = List::new(Span { start: 0, end: 6 }, count);
            let message = Frame {
                stream: 0,
                flags: 0,
                payload: Payload::Settings(entries),
            };
            assert!(message.emitter(&[0; 6]).is_err());
        }
    }

    #[test]
    fn http2_a_preface_must_match_and_partial_messages_end_in_an_error() {
        for position in 0..PREFACE.len() {
            let mut magic = *PREFACE;
            magic[position] ^= 1;
            assert_eq!(Preface::parser().feed(&magic).err(), Some(Error::Preface));
            assert_eq!(
                Preface::emitter(&Preface { magic }, &[]).err(),
                Some(Error::Preface)
            );
        }
        for cut in 1..PREFACE.len() {
            let mut parser = Preface::parser();
            parser.feed(&PREFACE[..cut]).expect("preface prefix");
            assert_eq!(parser.end(), Err(Error::Cut));
        }
        for (message, storage) in samples() {
            let wire = emit_in(message.emitter(&storage).expect("frame"), 4096);
            for cut in 1..wire.len() {
                let mut parser = Frame::parser();
                parser.feed(&wire[..cut]).expect("valid prefix");
                assert_eq!(parser.end(), Err(Error::Cut));
                parser.reset();
                assert!(matches!(parser.feed(&wire), Ok((_, Fed::Last(_)))));
            }
        }
        assert_eq!(Frame::parser().end(), Ok(None));
    }

    #[test]
    fn http2_agrees_with_http2_proto_on_built_frames() {
        use http2_proto::frame::Frame as Other;
        let priority = |p: http2_proto::Priority| (p.dependency.value(), p.exclusive, p.weight);
        for (message, storage) in samples() {
            // The independent decoder rejects padding that leaves no
            // content, permitted by RFC 9113 sections 6.1 and 6.2.
            let empty_padded = match message.payload {
                Payload::Data {
                    data,
                    padding: Some(_),
                } => data.is_empty(),
                Payload::Headers {
                    fragment,
                    priority: None,
                    padding: Some(_),
                } => fragment.is_empty(),
                _ => false,
            };
            if empty_padded {
                continue;
            }
            let wire = emit_in(message.emitter(&storage).expect("frame"), 4096);
            let mut source = wire.as_slice().into();
            let theirs = http2_proto::FrameDecoder::new()
                .decode(&mut source)
                .expect("independent frame")
                .expect("complete frame");
            assert!(source.is_empty());
            let ours = parse(&wire).expect("our frame");
            assert_eq!(theirs.stream_id().value(), ours.stream);
            let get = |span: Span| span.of(&wire).expect("span");
            let dependency = |p: Dependency| (p.node.stream, p.node.exclusive != 0, p.weight);
            match (ours.payload, &theirs) {
                (Payload::Data { data, .. }, Other::Data(other)) => {
                    assert_eq!(get(data), other.data.as_ref());
                    assert_eq!(ours.flags & 1 != 0, other.end_stream);
                }
                (
                    Payload::Headers {
                        fragment,
                        priority: ours,
                        ..
                    },
                    Other::Headers(other),
                ) => {
                    assert_eq!(get(fragment), other.header_block.as_ref());
                    assert_eq!(ours.map(dependency), other.priority.map(priority));
                    assert_eq!(message.flags & 1 != 0, other.end_stream);
                    assert_eq!(message.flags & 4 != 0, other.end_headers);
                }
                (Payload::Priority(ours), Other::Priority(other)) => {
                    assert_eq!(dependency(ours), priority(other.priority))
                }
                (Payload::Reset(code), Other::RstStream(other)) => {
                    assert_eq!(code, other.error_code)
                }
                (Payload::Settings(entries), Other::Settings(other)) => {
                    assert_eq!(entries.count, other.settings.len());
                    assert_eq!(ours.flags & 1 != 0, other.ack);
                    let values: Vec<_> = entries.items(&wire).map(|s| (s.id, s.value)).collect();
                    let other: Vec<_> = other
                        .settings
                        .iter()
                        .map(|s| (s.id.to_u16(), s.value))
                        .collect();
                    assert_eq!(values, other);
                }
                (
                    Payload::PushPromise {
                        promised, fragment, ..
                    },
                    Other::PushPromise(other),
                ) => {
                    assert_eq!(promised, other.promised_stream_id.value());
                    assert_eq!(get(fragment), other.header_block.as_ref());
                    assert_eq!(ours.flags & 4 != 0, other.end_headers);
                }
                (Payload::Ping(opaque), Other::Ping(other)) => {
                    assert_eq!(opaque, other.data);
                    assert_eq!(ours.flags & 1 != 0, other.ack);
                }
                (
                    Payload::GoAway {
                        last_stream,
                        code,
                        debug,
                    },
                    Other::GoAway(other),
                ) => {
                    assert_eq!(last_stream, other.last_stream_id.value());
                    assert_eq!(code, other.error_code);
                    assert_eq!(get(debug), other.debug_data.as_ref());
                }
                (Payload::WindowUpdate(increment), Other::WindowUpdate(other)) => {
                    assert_eq!(increment, other.increment)
                }
                (Payload::Continuation(fragment), Other::Continuation(other)) => {
                    assert_eq!(get(fragment), other.header_block.as_ref());
                    assert_eq!(ours.flags & 4 != 0, other.end_headers);
                }
                (Payload::Unknown { kind, bytes }, Other::Unknown(other)) => {
                    assert_eq!(kind, other.frame_type);
                    assert_eq!(ours.flags, other.flags);
                    assert_eq!(get(bytes), other.payload.as_ref());
                }
                pair => panic!("disagree on frame kind: {pair:?}"),
            }

            // The independent encoder writes the same frame without padding.
            let mut encoded = Default::default();
            http2_proto::FrameEncoder::new().encode(&theirs, &mut encoded);
            let found = parse(&encoded).expect("independent encoding");
            let mut unpadded = message;
            match &mut unpadded.payload {
                Payload::Data { padding, .. }
                | Payload::Headers { padding, .. }
                | Payload::PushPromise { padding, .. } => {
                    *padding = None;
                    unpadded.flags &= !8;
                }
                _ => {}
            }
            assert_eq!(note(found, &encoded), note(unpadded, &storage));
        }
    }

    #[test]
    fn http2_arbitrary_short_inputs_terminate_without_panicking() {
        let mut varied = Varied(19);
        for length in 0..64 {
            for _ in 0..32 {
                let bytes = varied.bytes(length);
                let mut parser = Frame::parser();
                for piece in bytes.chunks(1) {
                    if parser.feed(piece).is_err() {
                        break;
                    }
                }
                let _ = parser.end();
            }
        }
    }
}
