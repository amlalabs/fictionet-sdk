//! HTTP/2 frame syntax, RFC 9113. Messages retain numbers and frame-relative
//! spans; the caller retains all variable-length bytes.

use fictionet_codec::emit::{PutArray, PutBytes, room};
use fictionet_codec::layout::{Layout, List, ListOf};
use fictionet_codec::parse::Bytewise;
use fictionet_codec::parse::{Span, rest};
use fictionet_codec::view::{Name, Place, Value, View};
use fictionet_codec::{Emit, Fed, Flaw, Parse, layout};
use fictionet_core::{SM, Source, Time};

pub const PREFACE: &[u8; 24] = b"PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n";
pub const HEADER_LEN: usize = 9;
pub const MAX_FRAME_SIZE: usize = 0xff_ffff;
pub const DEFAULT_FRAME_SIZE: usize = 16384;
pub const MAX_WINDOW: u32 = 0x7fff_ffff;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u32)]
pub enum ErrorCode {
    NoError,
    ProtocolError,
    InternalError,
    FlowControlError,
    SettingsTimeout,
    StreamClosed,
    FrameSizeError,
    RefusedStream,
    Cancel,
    CompressionError,
    ConnectError,
    EnhanceYourCalm,
    InadequateSecurity,
    Http11Required,
}
impl ErrorCode {
    /// The registered name of an error code, RFC 9113 section 7.
    pub fn name(code: u32) -> Option<&'static str> {
        match code {
            0 => Some("NO_ERROR"),
            1 => Some("PROTOCOL_ERROR"),
            2 => Some("INTERNAL_ERROR"),
            3 => Some("FLOW_CONTROL_ERROR"),
            4 => Some("SETTINGS_TIMEOUT"),
            5 => Some("STREAM_CLOSED"),
            6 => Some("FRAME_SIZE_ERROR"),
            7 => Some("REFUSED_STREAM"),
            8 => Some("CANCEL"),
            9 => Some("COMPRESSION_ERROR"),
            10 => Some("CONNECT_ERROR"),
            11 => Some("ENHANCE_YOUR_CALM"),
            12 => Some("INADEQUATE_SECURITY"),
            13 => Some("HTTP_1_1_REQUIRED"),
            _ => None,
        }
    }
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    Cut,
    Preface,
    Length,
    Stream,
    Padding,
    PaddingOctets,
    Priority,
    Flags,
    Setting,
    Window,
    Kind,
    Shape(Flaw),
}
impl From<Flaw> for Error {
    fn from(error: Flaw) -> Self {
        match error {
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
        f.write_str(match self {
            Self::Cut => "incomplete HTTP/2 message",
            Self::Preface => "invalid HTTP/2 preface",
            Self::Length => "invalid HTTP/2 length",
            Self::Stream => "invalid HTTP/2 stream identifier",
            Self::Padding => "invalid HTTP/2 padding length or flag",
            Self::PaddingOctets => "nonzero HTTP/2 padding",
            Self::Priority => "priority fields disagree with their flag",
            Self::Flags => "unused HTTP/2 flags",
            Self::Setting => "invalid HTTP/2 setting",
            Self::Window => "invalid HTTP/2 window increment",
            Self::Kind => "known HTTP/2 type with unknown payload",
            Self::Shape(_) => "invalid HTTP/2 field shape",
        })
    }
}
impl core::error::Error for Error {}

layout! { pub struct Preface else Error { magic: [u8; 24] where { magic == *PREFACE, else Error::Preface }, } }
layout! { pub struct DependencyWord: u32 be { exclusive: 1, stream: 31, } }
layout! { pub struct Dependency { node: DependencyWord, weight: u8, } }
fn valid_setting(id: u16, value: u32) -> bool {
    match id {
        2 | 8 => value <= 1,
        4 => value <= MAX_WINDOW,
        5 => value >= DEFAULT_FRAME_SIZE as u32 && value <= MAX_FRAME_SIZE as u32,
        _ => true,
    }
}
layout! { pub struct Setting else Error {
    id: u16 be, value: u32 be where { valid_setting(id, value), else Error::Setting },
} }

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FrameHeader {
    pub length: u32,
    pub kind: u8,
    pub flags: u8,
    pub stream: u32,
}
fn defined_flags(kind: u8) -> u8 {
    match kind {
        0 => 9,
        1 => 45,
        4 | 6 => 1,
        5 => 12,
        9 => 4,
        2 | 3 | 7 | 8 => 0,
        _ => 255,
    }
}
impl FrameHeader {
    pub const fn parser() -> HeaderParser {
        HeaderParser {
            header: Self {
                length: 0,
                kind: 0,
                flags: 0,
                stream: 0,
            },
            read: 0,
            given: false,
            out: None,
        }
    }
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
    fn fields(&self) -> Result<usize, Error> {
        if self.stream > MAX_WINDOW {
            return Err(Error::Stream);
        }
        let stream = match self.kind {
            0..=3 | 5 | 9 if self.stream == 0 => Err(Error::Stream),
            4 | 6 | 7 if self.stream != 0 => Err(Error::Stream),
            _ => Ok(()),
        };
        stream?;
        let shape = match self.kind {
            2 if self.length != 5 => Err(Error::Length),
            3 | 8 if self.length != 4 => Err(Error::Length),
            4 if self.flags & 1 != 0 && self.length != 0 => Err(Error::Length),
            4 if self.flags & 1 == 0 && !self.length.is_multiple_of(6) => Err(Error::Length),
            6 if self.length != 8 => Err(Error::Length),
            7 if self.length < 8 => Err(Error::Length),
            _ => Ok(()),
        };
        shape?;
        if self.length > MAX_FRAME_SIZE as u32 {
            return Err(Error::Length);
        }
        let pad = usize::from(matches!(self.kind, 0 | 1 | 5) && self.flags & 8 != 0);
        let fields = match self.kind {
            0 => pad,
            1 => pad.saturating_add(if self.flags & 32 != 0 { 5 } else { 0 }),
            2 => 5,
            3 | 8 => 4,
            5 => pad.saturating_add(4),
            6 | 7 => 8,
            _ => 0,
        };
        if (self.length as usize) < fields {
            return Err(Error::Length);
        }
        Ok(fields)
    }
}

pub struct HeaderParser {
    header: FrameHeader,
    read: u8,
    given: bool,
    out: Option<Result<Fed<FrameHeader>, Error>>,
}
impl HeaderParser {
    fn advance_byte(&mut self, byte: u8) {
        match self.read {
            0..=2 => self.header.length = self.header.length << 8 | u32::from(byte),
            3 => self.header.kind = byte,
            4 => self.header.flags = byte,
            _ => self.header.stream = self.header.stream << 8 | u32::from(byte),
        }
        self.read = self.read.saturating_add(1);
        if self.read == HEADER_LEN as u8 {
            self.header.stream &= MAX_WINDOW;
            self.given = true;
            self.out = Some(Ok(Fed::Last(self.header)));
        }
    }
}
impl Bytewise for HeaderParser {
    fn full(&self) -> bool {
        (self.given) || self.out.is_some()
    }

    fn byte(&mut self, byte: u8) {
        if self.full() {
            return;
        }

        self.advance_byte(byte);
        if self.given {
            return;
        }
    }
}
impl SM<u8> for HeaderParser {
    fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        fictionet_codec::parse::pull(self, now, inputs)
    }
}
impl Source<Result<Fed<FrameHeader>, Error>> for HeaderParser {
    fn next(&mut self) -> Option<Result<Fed<FrameHeader>, Error>> {
        self.out.take()
    }
}
impl Parse for HeaderParser {
    type Out = FrameHeader;
    type Error = Error;
    fn end(&mut self) -> Result<(), Error> {
        if self.read == 0 || self.given {
            Ok(())
        } else {
            Err(Error::Cut)
        }
    }
    fn reset(&mut self) {
        *self = FrameHeader::parser();
    }
    fn show<V: View>(&self, found: &FrameHeader, place: Place<'_>, view: &mut V) {
        show_header(*found, place.fed, view);
    }
}

#[derive(Clone, Copy, Debug)]
#[cfg_attr(test, derive(PartialEq, Eq))]
pub enum Payload {
    Data {
        data: Span,
        padding: Option<Span>,
    },
    Headers {
        fragment: Span,
        priority: Option<Dependency>,
        padding: Option<Span>,
    },
    Priority(Dependency),
    Reset(u32),
    Settings(List<Setting>),
    PushPromise {
        promised: u32,
        fragment: Span,
        padding: Option<Span>,
    },
    Ping([u8; 8]),
    GoAway {
        last_stream: u32,
        code: u32,
        debug: Span,
    },
    WindowUpdate(u32),
    Continuation(Span),
    Unknown {
        kind: u8,
        bytes: Span,
    },
}
#[derive(Clone, Copy, Debug)]
#[cfg_attr(test, derive(PartialEq, Eq))]
pub struct Frame {
    pub stream: u32,
    pub flags: u8,
    pub payload: Payload,
}
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum State {
    Header,
    Fields,
    Body,
    Padding,
    Given,
}

pub struct FrameParser {
    header: HeaderParser,
    seen: FrameHeader,
    fields: u64,
    fields_read: usize,
    setting: u64,
    setting_read: u8,
    state: State,
    read: usize,
    want: usize,
    left: usize,
    pad: usize,
    payload: Payload,
    out: Option<Result<Fed<Frame>, Error>>,
}
impl Frame {
    pub const fn parser() -> FrameParser {
        FrameParser {
            header: FrameHeader::parser(),
            seen: FrameHeader {
                length: 0,
                kind: 0,
                flags: 0,
                stream: 0,
            },
            fields: 0,
            fields_read: 0,
            setting: 0,
            setting_read: 0,
            state: State::Header,
            read: 0,
            want: 0,
            left: 0,
            pad: 0,
            payload: Payload::Ping([0; 8]),
            out: None,
        }
    }
}
fn dependency(value: u64) -> Dependency {
    let word = (value >> 8) as u32;
    Dependency {
        node: DependencyWord {
            stream: word & MAX_WINDOW,
            exclusive: word >> 31,
        },
        weight: value as u8,
    }
}
impl FrameParser {
    fn begin_body(&mut self) -> Result<(), Error> {
        let end = HEADER_LEN
            .checked_add(self.seen.length as usize)
            .ok_or(Error::Length)?;
        let content_end = end.checked_sub(self.pad).ok_or(Error::Padding)?;
        let start = HEADER_LEN.checked_add(self.want).ok_or(Error::Length)?;
        self.left = content_end.checked_sub(start).ok_or(Error::Padding)?;
        let content = Span {
            start,
            end: content_end,
        };
        let padding = if matches!(self.seen.kind, 0 | 1 | 5) && self.seen.flags & 8 != 0 {
            Some(Span {
                start: content_end,
                end,
            })
        } else {
            None
        };
        self.payload = match self.seen.kind {
            0 => Payload::Data {
                data: content,
                padding,
            },
            1 => Payload::Headers {
                fragment: content,
                priority: if self.seen.flags & 32 != 0 {
                    Some(dependency(self.fields))
                } else {
                    None
                },
                padding,
            },
            2 => Payload::Priority(dependency(self.fields)),
            3 => Payload::Reset(self.fields as u32),
            4 => Payload::Settings(List::new(content, self.left / 6)),
            5 => {
                let promised = self.fields as u32 & MAX_WINDOW;
                if promised == 0 {
                    return Err(Error::Stream);
                }
                Payload::PushPromise {
                    promised,
                    fragment: content,
                    padding,
                }
            }
            6 => Payload::Ping(self.fields.to_be_bytes()),
            7 => Payload::GoAway {
                last_stream: (self.fields >> 32) as u32 & MAX_WINDOW,
                code: self.fields as u32,
                debug: content,
            },
            8 => {
                let increment = self.fields as u32 & MAX_WINDOW;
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
    fn advance(&mut self) -> Result<(), Error> {
        if self.state == State::Fields && self.fields_read == self.want {
            self.begin_body()?;
        }
        if self.state == State::Body && self.left == 0 {
            self.state = State::Padding;
        }
        if self.state == State::Padding && self.pad == 0 {
            self.state = State::Given;
            self.out = Some(Ok(Fed::Last(Frame {
                stream: self.seen.stream,
                flags: self.seen.flags,
                payload: self.payload,
            })));
        }
        Ok(())
    }
    fn advance_byte(&mut self, byte: u8) -> Result<(), Error> {
        self.read = self.read.checked_add(1).ok_or(Error::Length)?;
        match self.state {
            State::Header => {
                self.header.advance_byte(byte);
                if let Some(header) = self.header.next() {
                    self.seen = header?.found();
                    self.want = self.seen.fields()?;
                    self.state = State::Fields;
                }
            }
            State::Fields => {
                if self.fields_read == 0
                    && matches!(self.seen.kind, 0 | 1 | 5)
                    && self.seen.flags & 8 != 0
                {
                    self.pad = usize::from(byte);
                } else {
                    self.fields = self.fields << 8 | u64::from(byte);
                }
                self.fields_read = self.fields_read.checked_add(1).ok_or(Error::Length)?;
            }
            State::Body => {
                if self.seen.kind == 4 {
                    self.setting = self.setting << 8 | u64::from(byte);
                    self.setting_read = self.setting_read.saturating_add(1);
                    if self.setting_read == 6 {
                        if !valid_setting((self.setting >> 32) as u16, self.setting as u32) {
                            return Err(Error::Setting);
                        }
                        self.setting = 0;
                        self.setting_read = 0;
                    }
                }
                self.left = self.left.checked_sub(1).ok_or(Error::Length)?;
            }
            State::Padding => {
                if byte != 0 {
                    return Err(Error::PaddingOctets);
                }
                self.pad = self.pad.checked_sub(1).ok_or(Error::Padding)?;
            }
            State::Given => {}
        }
        self.advance()
    }
}
impl Bytewise for FrameParser {
    fn full(&self) -> bool {
        self.state == State::Given || self.out.is_some()
    }

    fn byte(&mut self, byte: u8) {
        if self.full() {
            return;
        }

        if let Err(error) = self.advance_byte(byte) {
            self.state = State::Given;
            self.out = Some(Err(error));
        }
        if self.out.is_some() {
            return;
        }
    }

    fn run(&mut self, bytes: &[u8]) -> usize {
        if self.full() || self.state != State::Body || self.seen.kind == 4 {
            return 0;
        }
        let count = bytes
            .len()
            .min(self.left)
            .min(usize::MAX.saturating_sub(self.read));
        if count == 0 {
            return 0;
        }
        let skipped = count - 1;
        let Some(last) = bytes.get(skipped) else {
            return 0;
        };
        self.read = self.read.saturating_add(skipped);
        self.left = self.left.saturating_sub(skipped);
        self.byte(*last);
        count
    }
}
impl SM<u8> for FrameParser {
    fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        fictionet_codec::parse::pull(self, now, inputs)
    }
}
impl Source<Result<Fed<Frame>, Error>> for FrameParser {
    fn next(&mut self) -> Option<Result<Fed<Frame>, Error>> {
        self.out.take()
    }
}
impl Parse for FrameParser {
    type Out = Frame;
    type Error = Error;
    fn end(&mut self) -> Result<(), Error> {
        if self.read == 0 || self.state == State::Given {
            Ok(())
        } else {
            Err(Error::Cut)
        }
    }
    fn reset(&mut self) {
        *self = Frame::parser();
    }
    fn show<V: View>(&self, found: &Frame, place: Place<'_>, view: &mut V) {
        let bytes = rest(place.input, place.fed);
        show_header(self.seen, place.fed, view);
        let at = place
            .fed
            .saturating_add(HEADER_LEN)
            .saturating_add(usize::from(matches!(
                found.payload,
                Payload::Data {
                    padding: Some(_),
                    ..
                } | Payload::Headers {
                    padding: Some(_),
                    ..
                } | Payload::PushPromise {
                    padding: Some(_),
                    ..
                }
            )));
        let padding = match found.payload {
            Payload::Data { data, padding } => {
                show_bytes("data", data, bytes, place.fed, view);
                padding
            }
            Payload::Headers {
                fragment,
                priority,
                padding,
            } => {
                if let Some(priority) = priority {
                    Dependency::show(&priority, Name::Is("priority"), at, bytes, view);
                }
                show_bytes("fragment", fragment, bytes, place.fed, view);
                padding
            }
            Payload::PushPromise {
                promised,
                fragment,
                padding,
            } => {
                show_number("promised stream", promised, at, 4, view);
                show_bytes("fragment", fragment, bytes, place.fed, view);
                padding
            }
            Payload::Priority(p) => {
                Dependency::show(&p, Name::Is("priority"), at, bytes, view);
                None
            }
            Payload::Reset(code) => {
                show_number("error code", code, at, 4, view);
                None
            }
            Payload::Settings(list) => {
                ListOf::<Setting>::show(&list, Name::Is("settings"), at, bytes, view);
                None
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
                None
            }
            Payload::GoAway {
                last_stream,
                code,
                debug,
            } => {
                show_number("last stream", last_stream, at, 4, view);
                show_number("error code", code, at.saturating_add(4), 4, view);
                show_bytes("debug", debug, bytes, place.fed, view);
                None
            }
            Payload::WindowUpdate(n) => {
                show_number("increment", n, at, 4, view);
                None
            }
            Payload::Continuation(s) => {
                show_bytes("fragment", s, bytes, place.fed, view);
                None
            }
            Payload::Unknown { bytes: s, .. } => {
                show_bytes("payload", s, bytes, place.fed, view);
                None
            }
        };
        if let Some(padding) = padding {
            show_number(
                "pad length",
                padding.len() as u32,
                place.fed.saturating_add(HEADER_LEN),
                1,
                view,
            );
            show_bytes("padding", padding, bytes, place.fed, view);
        }
    }
}

pub struct PutFrame<'a> {
    header: PutArray<HEADER_LEN>,
    fields: [u8; 8],
    len: usize,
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
        let fields = self.fields.get(self.at..self.len).unwrap_or(&[]);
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
fn put_fields(fields: &mut [u8; 8], len: &mut usize, bytes: &[u8]) -> Result<(), Error> {
    let end = len.checked_add(bytes.len()).ok_or(Error::Length)?;
    let Some(output) = fields.get_mut(*len..end) else {
        return Err(Error::Length);
    };
    output.copy_from_slice(bytes);
    *len = end;
    Ok(())
}
fn put_dependency(
    fields: &mut [u8; 8],
    len: &mut usize,
    dependency: Dependency,
) -> Result<(), Error> {
    let _ = Dependency::emitter(&dependency, &[])?;
    put_fields(
        fields,
        len,
        &(dependency.node.stream | dependency.node.exclusive << 31).to_be_bytes(),
    )?;
    put_fields(fields, len, &[dependency.weight])
}
impl Frame {
    pub fn emitter<'a>(&self, storage: &'a [u8]) -> Result<PutFrame<'a>, Error> {
        let mut fields = [0; 8];
        let mut len = 0usize;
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
                padding = span.of(storage).ok_or(Error::Shape(Flaw::Span))?;
                if padding.len() > usize::from(u8::MAX) {
                    return Err(Error::Padding);
                }
                let n = padding.len() as u8;
                let mut nonzero = false;
                for &byte in padding {
                    nonzero |= byte != 0;
                }
                if nonzero {
                    return Err(Error::PaddingOctets);
                }
                put_fields(&mut fields, &mut len, &[n])?;
            }
        }
        let kind = match self.payload {
            Payload::Data { data, .. } => {
                content = data.of(storage).ok_or(Error::Shape(Flaw::Span))?;
                0
            }
            Payload::Headers {
                fragment, priority, ..
            } => {
                if priority.is_some() != (self.flags & 32 != 0) {
                    return Err(Error::Priority);
                }
                if let Some(priority) = priority {
                    put_dependency(&mut fields, &mut len, priority)?;
                }
                content = fragment.of(storage).ok_or(Error::Shape(Flaw::Span))?;
                1
            }
            Payload::Priority(p) => {
                put_dependency(&mut fields, &mut len, p)?;
                2
            }
            Payload::Reset(code) => {
                put_fields(&mut fields, &mut len, &code.to_be_bytes())?;
                3
            }
            Payload::Settings(entries) => {
                let _ = ListOf::<Setting>::emitter(&entries, storage)?;
                content = entries.span.of(storage).ok_or(Error::Shape(Flaw::Span))?;
                4
            }
            Payload::PushPromise {
                promised, fragment, ..
            } => {
                if promised == 0 || promised > MAX_WINDOW {
                    return Err(Error::Stream);
                }
                put_fields(&mut fields, &mut len, &promised.to_be_bytes())?;
                content = fragment.of(storage).ok_or(Error::Shape(Flaw::Span))?;
                5
            }
            Payload::Ping(opaque) => {
                put_fields(&mut fields, &mut len, &opaque)?;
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
                put_fields(&mut fields, &mut len, &last_stream.to_be_bytes())?;
                put_fields(&mut fields, &mut len, &code.to_be_bytes())?;
                content = debug.of(storage).ok_or(Error::Shape(Flaw::Span))?;
                7
            }
            Payload::WindowUpdate(n) => {
                if n == 0 || n > MAX_WINDOW {
                    return Err(Error::Window);
                }
                put_fields(&mut fields, &mut len, &n.to_be_bytes())?;
                8
            }
            Payload::Continuation(s) => {
                content = s.of(storage).ok_or(Error::Shape(Flaw::Span))?;
                9
            }
            Payload::Unknown { kind, bytes } => {
                if kind <= 9 {
                    return Err(Error::Kind);
                }
                content = bytes.of(storage).ok_or(Error::Shape(Flaw::Span))?;
                kind
            }
        };
        self.finish_emitter(kind, fields, len, content, padding)
    }

    fn finish_emitter<'a>(
        &self,
        kind: u8,
        fields: [u8; 8],
        len: usize,
        content: &'a [u8],
        padding: &'a [u8],
    ) -> Result<PutFrame<'a>, Error> {
        let Some(length) = len.checked_add(content.len()) else {
            return Err(Error::Length);
        };
        let Some(length) = length.checked_add(padding.len()) else {
            return Err(Error::Length);
        };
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
            len,
            at: 0,
            content: PutBytes::new(content),
            padding: PutBytes::new(padding),
        })
    }
}
fn show_number<V: View>(name: &'static str, n: u32, start: usize, len: usize, view: &mut V) {
    view.field(
        Name::Is(name),
        Span {
            start,
            end: start.saturating_add(len),
        },
        Value::Number(n.into()),
    );
}
fn show_header<V: View>(header: FrameHeader, base: usize, view: &mut V) {
    show_number("length", header.length, base, 3, view);
    show_number(
        "type",
        u32::from(header.kind),
        base.saturating_add(3),
        1,
        view,
    );
    show_number(
        "flags",
        u32::from(header.flags),
        base.saturating_add(4),
        1,
        view,
    );
    show_number("stream", header.stream, base.saturating_add(5), 4, view);
}
fn show_bytes<V: View>(name: &'static str, span: Span, bytes: &[u8], base: usize, view: &mut V) {
    let place = Place {
        input: bytes,
        fed: base,
        at: span,
    };
    view.field(Name::Is(name), place.span(span), place.bytes(span));
}

#[cfg(test)]
mod tests {
    use super::*;
    use fictionet_core::Piece;
    use std::vec::Vec;

    fn wire(header: FrameHeader, payload: &[u8]) -> Result<Vec<u8>, Error> {
        let mut bytes = [0; HEADER_LEN];
        let (n, done) = header.emitter()?.emit(&mut bytes);
        assert!(done && n == HEADER_LEN);
        let mut out = Vec::from(bytes);
        out.extend_from_slice(payload);
        Ok(out)
    }
    fn read(bytes: &[u8], cut: usize) -> Result<Frame, Error> {
        let mut parser = Frame::parser();
        let (before, after) = bytes.split_at(cut);
        parser.step(Time(0), &mut Piece::new(before));
        parser.step(Time(0), &mut Piece::new(after));
        let Some(value) = parser.next() else {
            return Err(Error::Cut);
        };
        parser.end()?;
        Ok(value?.found())
    }
    #[test]
    fn frames_round_trip_without_payload_storage_at_every_cut() -> Result<(), Error> {
        for (kind, stream, payload) in [
            (0, 1, &b"payload"[..]),
            (1, 1, &b"headers"[..]),
            (2, 1, &[0; 5]),
            (3, 1, &[0; 4]),
            (4, 0, &[0, 2, 0, 0, 0, 1]),
            (5, 1, &[0, 0, 0, 2, 128]),
            (6, 0, &[7; 8]),
            (7, 0, &[0; 10]),
            (8, 0, &[0, 0, 0, 1]),
            (9, 1, &[128]),
            (255, 3, &[9; 16]),
        ] {
            let header = FrameHeader {
                length: payload.len() as u32,
                kind,
                flags: 0,
                stream,
            };
            let bytes = wire(header, payload)?;
            for cut in 0..=bytes.len() {
                let frame = read(&bytes, cut)?;
                assert!(frame.stream == stream);
                let mut encoded = [0; 64];
                let (n, done) = frame.emitter(&bytes)?.emit(&mut encoded);
                assert!(done && n == bytes.len());
                let rebuilt = read(encoded.get(..n).ok_or(Error::Length)?, 0)?;
                assert!(rebuilt == frame);
            }
        }
        Ok(())
    }
    #[test]
    fn invalid_lengths_streams_settings_and_padding_are_refused() -> Result<(), Error> {
        for (kind, stream, flags, payload) in [
            (0, 0, 0, &[][..]),
            (4, 1, 0, &[][..]),
            (6, 0, 0, &[0; 7]),
            (4, 0, 1, &[0; 6]),
            (4, 0, 0, &[0, 2, 0, 0, 0, 2]),
            (4, 0, 0, &[0, 4, 128, 0, 0, 0]),
            (4, 0, 0, &[0, 5, 0, 0, 0, 0]),
            (8, 0, 0, &[0; 4]),
            (5, 1, 0, &[0; 4]),
            (0, 1, 8, &[2, 0]),
            (0, 1, 8, &[1, 9]),
            (1, 1, 40, &[1, 0, 0, 0, 0, 0]),
        ] {
            let bytes = wire(
                FrameHeader {
                    length: payload.len() as u32,
                    kind,
                    flags,
                    stream,
                },
                payload,
            )?;
            for cut in 0..=bytes.len() {
                assert!(read(&bytes, cut).is_err());
            }
        }
        Ok(())
    }
    #[test]
    fn output_backpressure_preserves_the_next_frame() -> Result<(), Error> {
        let bytes = wire(
            FrameHeader {
                length: 0,
                kind: 0,
                flags: 0,
                stream: 1,
            },
            &[],
        )?;
        let mut pair = bytes.clone();
        pair.extend_from_slice(&bytes);
        let mut input = Piece::new(pair);
        let mut parser = Frame::parser();
        parser.step(Time(0), &mut input);
        assert!(input.as_ref().len() == bytes.len());
        assert!(parser.step(Time(0), &mut input).is_none());
        assert!(parser.next().is_some());
        parser.reset();
        parser.step(Time(0), &mut input);
        assert!(input.as_ref().is_empty());
        assert!(parser.next().is_some());
        Ok(())
    }
}
