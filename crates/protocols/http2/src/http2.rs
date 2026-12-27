//! HTTP/2 frame syntax, RFC 9113. Messages retain numbers and frame-relative
//! spans; the caller retains all variable-length bytes.

use fictionet_codec::emit::{PutArray, PutBytes, room};
use fictionet_codec::parse::Bytewise;
use fictionet_codec::parse::{Span, rest};
use fictionet_codec::view::{Name, Place, Value, View};
use fictionet_codec::{
    emit::Emit,
    error::Flaw,
    parse::{Fed, Parse},
};
use fictionet_pz::byteorder::{U16, U32};
use fictionet_pz::{FromBytes, Immutable, IntoBytes, KnownLayout, Unaligned};

/// Literal client connection preface from RFC 9113 §3.4.
pub const PREFACE: &[u8; 24] = b"PRI * HTTP/2.0\r\n\r\nSM\r\n\r\n";
/// Wire length of a frame header, in octets.
pub const HEADER_LEN: usize = 9;
/// Largest payload the 24-bit length field can represent, in octets.
pub const MAX_FRAME_SIZE: usize = 0xff_ffff;
/// Initial maximum frame payload size, in octets.
pub const DEFAULT_FRAME_SIZE: usize = 16384;
/// Largest flow-control window or stream identifier.
pub const MAX_WINDOW: u32 = 0x7fff_ffff;

/// Which end of the connection writes a frame (RFC 9113 section 3.4: the
/// client sends the connection preface). Some send rules differ by role.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Role {
    /// The endpoint that opened the connection.
    Client,
    /// The endpoint that accepted it.
    Server,
}

/// Registered HTTP/2 error codes from RFC 9113 §7.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[repr(u32)]
pub enum ErrorCode {
    /// Graceful operation without a protocol error.
    NoError,
    /// An unspecific protocol violation.
    ProtocolError,
    /// An internal endpoint failure.
    InternalError,
    /// The peer violated flow-control rules.
    FlowControlError,
    /// A settings acknowledgement timed out.
    SettingsTimeout,
    /// A frame arrived on a closed stream.
    StreamClosed,
    /// The frame size was invalid.
    FrameSizeError,
    /// The endpoint refused the stream before processing it.
    RefusedStream,
    /// The endpoint cancelled the stream.
    Cancel,
    /// The endpoint could not maintain the field compression context.
    CompressionError,
    /// A connection established by CONNECT was reset or closed abnormally.
    ConnectError,
    /// The peer is producing excessive load.
    EnhanceYourCalm,
    /// The connection did not meet HTTP/2 security requirements.
    InadequateSecurity,
    /// The endpoint requires HTTP/1.1.
    Http11Required,
}
impl ErrorCode {
    /// The registered name of an error code, RFC 9113 section 7.
    #[must_use]
    pub const fn name(code: u32) -> Option<&'static str> {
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
/// HTTP/2 wire parsing or emission error.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// The input ended inside a preface or frame.
    Cut,
    /// The client connection preface bytes were invalid.
    Preface,
    /// A frame or field length was invalid.
    Length,
    /// The stream identifier was invalid for the frame.
    Stream,
    /// The padding length and flag were inconsistent or exceeded the frame.
    Padding,
    /// Padding contained a nonzero octet.
    PaddingOctets,
    /// The priority fields and flag were inconsistent.
    Priority,
    /// The frame used a flag outside the defined mask.
    Flags,
    /// A setting value was invalid for its identifier (`PROTOCOL_ERROR`).
    Setting,
    /// `SETTINGS_INITIAL_WINDOW_SIZE` was above 2^31-1 (RFC 9113 section
    /// 6.5.2, `FLOW_CONTROL_ERROR`).
    SettingWindow,
    /// The flow-control increment was zero or too large.
    Window,
    /// The frame type was not allowed: a known type with an opaque payload,
    /// or one the endpoint's role must not send.
    Kind,
    /// The frame contained a field with an invalid wire shape or span.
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
impl From<fictionet_codec::error::Cut> for Error {
    fn from(_: fictionet_codec::error::Cut) -> Self {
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
            Self::SettingWindow => "HTTP/2 initial window size above 2^31-1",
            Self::Window => "invalid HTTP/2 window increment",
            Self::Kind => "HTTP/2 frame type not allowed",
            Self::Shape(_) => "invalid HTTP/2 field shape",
        })
    }
}
impl core::error::Error for Error {}

/// The literal 24-octet client connection preface (RFC 9113 section 3.4).
#[derive(
    FromBytes, IntoBytes, KnownLayout, Immutable, Unaligned, Clone, Copy, Debug, PartialEq, Eq,
)]
#[repr(C)]
pub struct Preface {
    /// Preface bytes, which must match `PREFACE`.
    pub magic: [u8; 24],
}
impl Preface {
    /// The preface at the front of `source`, and the octets after it.
    ///
    /// # Errors
    ///
    /// `Cut` when `source` is shorter than 24 octets, and `Preface` when
    /// they are not `PREFACE`.
    #[inline]
    pub fn parse(source: &[u8]) -> Result<(Self, &[u8]), Error> {
        match fictionet_pz::split::<24>(source) {
            Some((a, after)) => {
                let preface = Self::pz_read(a);
                if preface.magic == *PREFACE {
                    Ok((preface, after))
                } else {
                    Err(Error::Preface)
                }
            }
            None => Err(Error::Cut),
        }
    }
}
/// Priority dependency followed by the encoded weight (RFC 9113 section
/// 6.3): the exclusive bit and the 31-bit stream identifier in one word.
#[derive(
    FromBytes, IntoBytes, KnownLayout, Immutable, Unaligned, Clone, Copy, Debug, PartialEq, Eq,
)]
#[repr(C)]
pub struct Dependency {
    /// Exclusive bit (1 bit) and the stream this stream depends on (31).
    #[pz(bits(exclusive: 1, stream: 31))]
    pub node: U32,
    /// Encoded weight, one less than the weight from 1 through 256.
    pub weight: u8,
}
impl Dependency {
    /// The dependency on `stream` with weight octet `weight`, exclusive when
    /// `exclusive` is 1. Bits of `stream` above the 31st are dropped.
    #[inline]
    #[must_use]
    pub const fn new(exclusive: u8, stream: u32, weight: u8) -> Self {
        let mut dependency = Self {
            node: U32::new(0),
            weight,
        };
        dependency.set_exclusive(exclusive);
        dependency.set_stream(stream);
        dependency
    }
    /// A group over the five octets: the word's two bit fields, then the
    /// weight.
    fn show<V: View>(self, name: Name, at: usize, view: &mut V) {
        view.open(name, span_at(at, 5));
        let word = span_at(at, 4);
        view.open(Name::Is("node"), word);
        view.field(
            Name::Is("exclusive"),
            word,
            Value::Bits {
                value: u64::from(self.exclusive()),
                below: 31,
                width: 1,
            },
        );
        view.field(
            Name::Is("stream"),
            word,
            Value::Bits {
                value: u64::from(self.stream()),
                below: 0,
                width: 31,
            },
        );
        view.close();
        show_number(
            "weight",
            u32::from(self.weight),
            at.saturating_add(4),
            1,
            view,
        );
        view.close();
    }
}
/// The refusal of a setting's value, or `None` when the value is allowed
/// (RFC 9113 section 6.5.2). `INITIAL_WINDOW_SIZE` above 2^31-1 is a
/// `FLOW_CONTROL_ERROR`, so it has its own refusal; `ENABLE_PUSH` and
/// `MAX_FRAME_SIZE` out of range are `PROTOCOL_ERROR`. Every other
/// identifier is unknown to this crate, and section 6.5.2 has its value
/// ignored.
const fn setting_fault(id: u16, value: u32) -> Option<Error> {
    match id {
        2 if value > 1 => Some(Error::Setting),
        4 if value > MAX_WINDOW => Some(Error::SettingWindow),
        5 if value < DEFAULT_FRAME_SIZE as u32 || value > MAX_FRAME_SIZE as u32 => {
            Some(Error::Setting)
        }
        _ => None,
    }
}
/// The refusal [`setting_fault`] gives for a value it refuses.
const fn setting_refusal(id: u16, value: u32) -> Error {
    match setting_fault(id, value) {
        Some(fault) => fault,
        None => Error::Setting,
    }
}
/// A setting identifier and its value (RFC 9113 section 6.5.1).
#[derive(
    FromBytes, IntoBytes, KnownLayout, Immutable, Unaligned, Clone, Copy, Debug, PartialEq, Eq,
)]
#[repr(C)]
pub struct Setting {
    /// Registered or unrecognized setting identifier.
    pub id: U16,
    /// Value interpreted according to the identifier.
    pub value: U32,
}
impl Setting {
    /// The setting `id` with `value`.
    #[inline]
    #[must_use]
    pub const fn new(id: u16, value: u32) -> Self {
        Self {
            id: U16::new(id),
            value: U32::new(value),
        }
    }
    /// Whether the value is allowed for its identifier.
    ///
    /// # Errors
    ///
    /// The error for a setting with an invalid value.
    #[inline]
    pub const fn validate(&self) -> Result<(), Error> {
        let id = self.id.get();
        let value = self.value.get();
        if setting_fault(id, value).is_none() {
            Ok(())
        } else {
            Err(setting_refusal(id, value))
        }
    }
    /// The setting at the front of `source`, if its value is allowed, and
    /// the octets after it.
    ///
    /// # Errors
    ///
    /// `Cut` when `source` is shorter than six octets, else the refusal of
    /// the value.
    #[inline]
    pub fn parse(source: &[u8]) -> Result<(Self, &[u8]), Error> {
        match fictionet_pz::split::<6>(source) {
            Some((a, after)) => {
                let setting = Self::pz_read(a);
                match setting.validate() {
                    Ok(()) => Ok((setting, after)),
                    Err(e) => Err(e),
                }
            }
            None => Err(Error::Cut),
        }
    }
}
/// The span of `size` octets from position `at`.
const fn span_at(at: usize, size: usize) -> Span {
    Span {
        start: at,
        end: at.saturating_add(size),
    }
}
/// The settings of a SETTINGS frame: where their octets are, six for each
/// setting in wire order, and how many settings they hold. Each setting is
/// read from its six octets with [`Setting::parse`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SettingList {
    /// The octets of every setting, counted from the first octet of the
    /// frame.
    pub span: Span,
    /// The count of settings.
    pub count: usize,
}
impl SettingList {
    /// The list of `count` settings whose octets are at `span`.
    #[inline]
    #[must_use]
    pub const fn new(span: Span, count: usize) -> Self {
        Self { span, count }
    }
}
/// Whether `setting` is an `ENABLE_PUSH` other than 0 sent by a server,
/// which RFC 9113 section 6.5.2 forbids: "A server MUST NOT explicitly set
/// this value to 1."
const fn server_enables_push(role: Role, setting: Setting) -> bool {
    let id = setting.id.get();
    let value = setting.value.get();
    matches!(role, Role::Server) & (id == 2) & (value != 0)
}
/// Checks that `entries` are exactly `count` settings, each one a `role`
/// endpoint may send.
fn check_settings(entries: &[u8], count: usize, role: Role) -> Result<(), Error> {
    let mut left = entries;
    let mut found = 0usize;
    while !left.is_empty() {
        match Setting::parse(left) {
            Ok((setting, after)) => {
                if server_enables_push(role, setting) {
                    return Err(Error::Setting);
                }
                left = after;
            }
            Err(e) => return Err(e),
        }
        found = found.saturating_add(1);
    }
    if found == count {
        Ok(())
    } else {
        Err(Error::Shape(Flaw::Size))
    }
}
/// The settings at `list`, a group with each one inside it, named by its
/// place.
fn show_settings<V: View>(list: SettingList, at: usize, bytes: &[u8], view: &mut V) {
    view.open(Name::Is("settings"), span_at(at, list.span.len()));
    let mut left = list.span.of(bytes).unwrap_or(&[]);
    let mut at = at;
    let mut nth = 0usize;
    while let Some((a, after)) = fictionet_pz::split::<6>(left) {
        let setting = Setting::pz_read(a);
        view.open(Name::Nth(nth), span_at(at, 6));
        show_number("id", u32::from(setting.id.get()), at, 2, view);
        show_number("value", setting.value.get(), at.saturating_add(2), 4, view);
        view.close();
        left = after;
        at = at.saturating_add(6);
        nth = nth.saturating_add(1);
    }
    view.close();
}

/// Decoded nine-octet frame header.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct FrameHeader {
    /// Payload length in octets, excluding the frame header.
    pub length: u32,
    /// Wire frame type.
    pub kind: u8,
    /// Wire flags for this frame type.
    pub flags: u8,
    /// Stream identifier, or zero for a connection-level frame.
    pub stream: u32,
}
const fn defined_flags(kind: u8) -> u8 {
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
    /// Creates an incremental frame header reader.
    #[must_use]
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
    /// Prepares the fixed header octets for emission.
    ///
    /// # Errors
    ///
    /// Returns an error if the payload length, stream identifier, or flags are invalid.
    pub const fn emitter(&self) -> Result<PutArray<HEADER_LEN>, Error> {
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
    /// The octets of fixed fields the header promises, its Pad Length
    /// octet included, or the refusal of the header alone (RFC 9113
    /// sections 4.2 and 6), for a payload of at most `payload_bytes_max`
    /// octets.
    const fn fields(&self, payload_bytes_max: u32) -> Result<usize, Error> {
        if self.stream > MAX_WINDOW {
            return Err(Error::Stream);
        }
        if !stream_allowed(self.kind, self.stream) {
            return Err(Error::Stream);
        }
        if !length_allowed(self.kind, self.flags, self.length) {
            return Err(Error::Length);
        }
        if self.length > payload_bytes_max {
            return Err(Error::Length);
        }
        let fields = fixed_fields(self.kind, self.flags);
        // A padded frame needs room here for its Pad Length octet only:
        // whether it holds its other fields and its padding is known once
        // that octet is read (`pad_fault`).
        let least = if padded(self.kind, self.flags) {
            1
        } else {
            fields
        };
        if (self.length as usize) < least {
            return Err(Error::Length);
        }
        Ok(fields)
    }
}

/// Whether frame type `kind` allows stream identifier `stream` (RFC 9113
/// sections 6.1 to 6.10): DATA, HEADERS, PRIORITY, `RST_STREAM`,
/// `PUSH_PROMISE` and CONTINUATION need a stream, SETTINGS, PING and GOAWAY
/// the connection (stream 0); `WINDOW_UPDATE` and unknown types take either.
const fn stream_allowed(kind: u8, stream: u32) -> bool {
    match kind {
        0 | 1 | 2 | 3 | 5 | 9 => stream != 0,
        4 | 6 | 7 => stream == 0,
        _ => true,
    }
}

/// Whether a frame of type `kind` with `flags` may have a payload of
/// `length` octets, by the fixed lengths of RFC 9113 sections 6.3 to 6.9.
const fn length_allowed(kind: u8, flags: u8, length: u32) -> bool {
    match kind {
        2 => length == 5,
        3 | 8 => length == 4,
        4 => {
            if flags & 1 != 0 {
                length == 0
            } else {
                length.is_multiple_of(6)
            }
        }
        6 => length == 8,
        7 => length >= 8,
        _ => true,
    }
}

/// Whether a frame of type `kind` with `flags` starts with a Pad Length
/// octet (RFC 9113 sections 6.1, 6.2 and 6.6).
const fn padded(kind: u8, flags: u8) -> bool {
    match kind {
        0 | 1 | 5 => flags & 8 != 0,
        _ => false,
    }
}

/// The octets of fixed fields before the content of a frame of type `kind`
/// with `flags`, its Pad Length octet included (RFC 9113 section 6).
const fn fixed_fields(kind: u8, flags: u8) -> usize {
    let pad = if padded(kind, flags) { 1 } else { 0 };
    match kind {
        0 => pad,
        1 => {
            if flags & 32 != 0 {
                pad + 5
            } else {
                pad
            }
        }
        2 => 5,
        3 | 8 => 4,
        5 => pad + 4,
        6 | 7 => 8,
        _ => 0,
    }
}

/// The refusal of the pad length `pad` of a frame of `length` octets whose
/// Pad Length octet and fixed fields take `fields` octets, or `None` when
/// the payload holds them: padding as long as the payload or longer is a
/// `PROTOCOL_ERROR` (RFC 9113 sections 6.1, 6.2 and 6.6), and a payload
/// too small for the fields and the padding is a `FRAME_SIZE_ERROR`
/// (section 4.2).
const fn pad_fault(length: u32, fields: usize, pad: usize) -> Option<Error> {
    let length = length as usize;
    if pad >= length {
        Some(Error::Padding)
    } else if length - pad < fields {
        Some(Error::Length)
    } else {
        None
    }
}

/// Incremental reader for one frame header.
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
    }
}
impl Parse for HeaderParser {
    type Out = FrameHeader;
    type Error = Error;
    fn next(&mut self) -> Option<Result<Fed<FrameHeader>, Error>> {
        self.out.take()
    }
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
/// Decoded frame payload. Spans are relative to the start of the frame.
#[cfg_attr(test, derive(PartialEq, Eq))]
pub enum Payload {
    /// Stream data and optional padding.
    Data {
        /// Data octets excluding padding.
        data: Span,
        /// Padding bytes, if the PADDED flag was set.
        padding: Option<Span>,
    },
    /// Fragment of a compressed field block with optional priority and padding.
    Headers {
        /// Compressed field block fragment.
        fragment: Span,
        /// Priority data, if the PRIORITY flag was set.
        priority: Option<Dependency>,
        /// Padding bytes, if the PADDED flag was set.
        padding: Option<Span>,
    },
    /// Priority information for a stream.
    Priority(Dependency),
    /// The error code of a stream reset.
    Reset(u32),
    /// The settings carried by the frame in wire order.
    Settings(SettingList),
    /// Promised stream and the first fragment of its request field block.
    PushPromise {
        /// Identifier of the promised stream.
        promised: u32,
        /// Compressed field block fragment.
        fragment: Span,
        /// Padding bytes, if the PADDED flag was set.
        padding: Option<Span>,
    },
    /// Eight opaque octets echoed in a PING acknowledgement.
    Ping([u8; 8]),
    /// Connection shutdown information.
    GoAway {
        /// Highest stream identifier the sender may have processed.
        last_stream: u32,
        /// Error code explaining the shutdown.
        code: u32,
        /// Optional debug octets as a span.
        debug: Span,
    },
    /// Increment to a flow-control window, in octets.
    WindowUpdate(u32),
    /// Continuation of a compressed field block.
    Continuation(Span),
    /// Uninterpreted payload for an unrecognized frame type.
    Unknown {
        /// Wire frame type.
        kind: u8,
        /// Span of the opaque payload.
        bytes: Span,
    },
}
#[derive(Clone, Copy, Debug)]
/// One HTTP/2 frame with a frame-relative payload.
#[cfg_attr(test, derive(PartialEq, Eq))]
pub struct Frame {
    /// Stream identifier. Connection-level frames use zero.
    pub stream: u32,
    /// Wire flags.
    pub flags: u8,
    /// Decoded payload fields and backing spans.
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

/// Incremental reader for a complete HTTP/2 frame.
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
    payload_bytes_max: u32,
}
impl Frame {
    /// Creates a reader for one complete frame whose payload is at most
    /// `payload_bytes_max` octets: the receiver's `SETTINGS_MAX_FRAME_SIZE`
    /// (RFC 9113 section 4.2: "An endpoint MUST send an error code of
    /// `FRAME_SIZE_ERROR` if a frame exceeds the size defined in
    /// `SETTINGS_MAX_FRAME_SIZE`"). A longer frame is refused with `Length`
    /// from its header.
    #[must_use]
    pub const fn parser(payload_bytes_max: u32) -> FrameParser {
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
            payload_bytes_max,
        }
    }
}
/// The dependency the low five octets of `value` hold, in wire order.
const fn dependency(value: u64) -> Dependency {
    Dependency {
        node: U32::new((value >> 8) as u32),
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
        let padding = if padded(self.seen.kind, self.seen.flags) {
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
            4 => Payload::Settings(SettingList::new(content, self.left / 6)),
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
                    self.want = self.seen.fields(self.payload_bytes_max)?;
                    self.state = State::Fields;
                }
            }
            State::Fields => {
                if self.fields_read == 0 && padded(self.seen.kind, self.seen.flags) {
                    self.pad = usize::from(byte);
                    if let Some(fault) = pad_fault(self.seen.length, self.want, self.pad) {
                        return Err(fault);
                    }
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
                        // The entry is read whatever its value: the octet
                        // path and `read_settings` leave the same state.
                        let fault = setting_fault((self.setting >> 32) as u16, self.setting as u32);
                        self.setting = 0;
                        self.setting_read = 0;
                        if let Some(fault) = fault {
                            return Err(fault);
                        }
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

        let outcome = self.advance_byte(byte);
        self.settle(outcome);
    }

    /// The frame header, its fixed fields and whole SETTINGS entries from
    /// the slice where they are in it, then the rest of a payload the
    /// reader only spans; each part reaches the state the octets would reach
    /// one at a time.
    fn run(&mut self, bytes: &[u8]) -> usize {
        let mut taken = if !self.full() && self.state == State::Header && self.read == 0 {
            self.read_header(bytes)
        } else {
            0
        };
        if !self.full() && self.state == State::Fields {
            taken += self.read_fields(rest(bytes, taken));
        }
        if !self.full() && self.state == State::Body && self.seen.kind == 4 {
            taken += self.read_settings(rest(bytes, taken));
        }
        taken + self.span_body(rest(bytes, taken))
    }
}

impl FrameParser {
    /// What an octet's outcome leaves: a refusal leaves a parser that
    /// holds the refusal alone, takes no more octets, and gives the refusal
    /// next.
    const fn settle(&mut self, outcome: Result<(), Error>) {
        if let Err(error) = outcome {
            *self = Frame::parser(self.payload_bytes_max);
            self.state = State::Given;
            self.out = Some(Err(error));
        }
    }

    /// The nine-octet header from the start of `bytes`, when all of it is
    /// there: what the header parser gives on those octets, then the frame
    /// it begins (RFC 9113 section 4.1).
    fn read_header(&mut self, bytes: &[u8]) -> usize {
        let Some(octets) = bytes.get(..HEADER_LEN) else {
            return 0;
        };
        let word = u32::from(octets[0]) << 16 | u32::from(octets[1]) << 8 | u32::from(octets[2]);
        let stream = u32::from(octets[5]) << 24
            | u32::from(octets[6]) << 16
            | u32::from(octets[7]) << 8
            | u32::from(octets[8]);
        self.read = HEADER_LEN;
        self.header.read = HEADER_LEN as u8;
        self.header.given = true;
        self.seen = FrameHeader {
            length: word,
            kind: octets[3],
            flags: octets[4],
            stream: stream & MAX_WINDOW,
        };
        self.header.header = self.seen;
        let outcome = match self.seen.fields(self.payload_bytes_max) {
            Ok(want) => {
                self.want = want;
                self.state = State::Fields;
                self.advance()
            }
            Err(error) => Err(error),
        };
        self.settle(outcome);
        HEADER_LEN
    }

    /// The fixed fields still to come, when all of them are in `bytes`, as
    /// one big-endian number (RFC 9113 section 6). A padded frame's Pad
    /// Length octet comes first and goes through `byte`, which checks it
    /// against the payload.
    fn read_fields(&mut self, bytes: &[u8]) -> usize {
        if self.fields_read == 0 && padded(self.seen.kind, self.seen.flags) {
            return 0;
        }
        let count = self.want - self.fields_read;
        let Some(octets) = bytes.get(..count) else {
            return 0;
        };
        let Some(read) = self.read.checked_add(count) else {
            return 0;
        };
        let mut i = 0;
        while i < octets.len() {
            self.fields = self.fields << 8 | u64::from(octets[i]);
            self.fields_read += 1;
            i += 1;
        }
        self.read = read;
        let outcome = self.advance();
        self.settle(outcome);
        count
    }

    /// Whole six-octet SETTINGS entries from `bytes`, each value checked
    /// (RFC 9113 section 6.5.2), while the reader is between entries.
    fn read_settings(&mut self, bytes: &[u8]) -> usize {
        let mut taken = 0;
        while self.setting_read == 0 && self.left >= 6 {
            let Some(octets) = rest(bytes, taken).get(..6) else {
                break;
            };
            let Some(read) = self.read.checked_add(6) else {
                break;
            };
            let id = u16::from(octets[0]) << 8 | u16::from(octets[1]);
            let value = u32::from(octets[2]) << 24
                | u32::from(octets[3]) << 16
                | u32::from(octets[4]) << 8
                | u32::from(octets[5]);
            self.read = read;
            taken += 6;
            if let Some(fault) = setting_fault(id, value) {
                // As the octet path leaves it: the entry's last octet read, not
                // yet counted off the payload.
                self.left -= 5;
                self.settle(Err(fault));
                return taken;
            }
            self.left -= 6;
        }
        let outcome = self.advance();
        self.settle(outcome);
        taken
    }

    /// The payload octets of a frame other than SETTINGS, which the reader
    /// only spans, taken in one go.
    fn span_body(&mut self, bytes: &[u8]) -> usize {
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
impl Parse for FrameParser {
    type Out = Frame;
    type Error = Error;
    fn next(&mut self) -> Option<Result<Fed<Frame>, Error>> {
        self.out.take()
    }
    fn end(&mut self) -> Result<(), Error> {
        if self.read == 0 || self.state == State::Given {
            Ok(())
        } else {
            Err(Error::Cut)
        }
    }
    fn reset(&mut self) {
        *self = Frame::parser(self.payload_bytes_max);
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
        let padding = show_payload(found.payload, bytes, place.fed, at, view);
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

fn show_payload<V: View>(
    payload: Payload,
    bytes: &[u8],
    fed: usize,
    at: usize,
    view: &mut V,
) -> Option<Span> {
    match payload {
        Payload::Data { data, padding } => {
            show_bytes("data", data, bytes, fed, view);
            padding
        }
        Payload::Headers {
            fragment,
            priority,
            padding,
        } => {
            if let Some(priority) = priority {
                priority.show(Name::Is("priority"), at, view);
            }
            show_bytes("fragment", fragment, bytes, fed, view);
            padding
        }
        Payload::PushPromise {
            promised,
            fragment,
            padding,
        } => {
            show_number("promised stream", promised, at, 4, view);
            show_bytes("fragment", fragment, bytes, fed, view);
            padding
        }
        Payload::Priority(p) => {
            p.show(Name::Is("priority"), at, view);
            None
        }
        Payload::Reset(code) => {
            show_number("error code", code, at, 4, view);
            None
        }
        Payload::Settings(list) => {
            show_settings(list, at, bytes, view);
            None
        }
        Payload::Ping(opaque) => {
            let span = Span { start: 0, end: 8 };
            show_bytes("opaque", span, &opaque, at, view);
            None
        }
        Payload::GoAway {
            last_stream,
            code,
            debug,
        } => {
            show_number("last stream", last_stream, at, 4, view);
            show_number("error code", code, at.saturating_add(4), 4, view);
            show_bytes("debug", debug, bytes, fed, view);
            None
        }
        Payload::WindowUpdate(n) => {
            show_number("increment", n, at, 4, view);
            None
        }
        Payload::Continuation(s) => {
            show_bytes("fragment", s, bytes, fed, view);
            None
        }
        Payload::Unknown { bytes: s, .. } => {
            show_bytes("payload", s, bytes, fed, view);
            None
        }
    }
}

/// Incremental emitter for a validated frame and its borrowed payload.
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
    put_fields(fields, len, &dependency.pz_write())
}
impl Frame {
    /// Prepares the frame header and borrowed payload for incremental emission.
    ///
    /// # Errors
    ///
    /// Returns an error if the flags, stream, payload fields, or their backing spans
    /// cannot form a valid frame, or if a `role` endpoint must not send it.
    pub fn emitter<'a>(&self, role: Role, storage: &'a [u8]) -> Result<PutFrame<'a>, Error> {
        let mut fields = [0; 8];
        let mut len = 0usize;
        let padding = self.emit_padding(storage, &mut fields, &mut len)?;
        let (kind, span) = self.emit_payload(role, storage, &mut fields, &mut len)?;
        let content = match span {
            Some(span) => span.of(storage).ok_or(Error::Shape(Flaw::Span))?,
            None => &[],
        };
        self.finish_emitter(kind, fields, len, content, padding)
    }

    fn emit_padding<'a>(
        &self,
        storage: &'a [u8],
        fields: &mut [u8; 8],
        len: &mut usize,
    ) -> Result<&'a [u8], Error> {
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
                put_fields(fields, len, &[n])?;
            }
        }
        Ok(padding)
    }

    fn emit_payload(
        &self,
        role: Role,
        storage: &[u8],
        fields: &mut [u8; 8],
        len: &mut usize,
    ) -> Result<(u8, Option<Span>), Error> {
        Ok(match self.payload {
            Payload::Data { data, .. } => (0, Some(data)),
            Payload::Headers {
                fragment, priority, ..
            } => {
                if priority.is_some() != (self.flags & 32 != 0) {
                    return Err(Error::Priority);
                }
                if let Some(priority) = priority {
                    put_dependency(fields, len, priority)?;
                }
                (1, Some(fragment))
            }
            Payload::Priority(p) => {
                put_dependency(fields, len, p)?;
                (2, None)
            }
            Payload::Reset(code) => {
                put_fields(fields, len, &code.to_be_bytes())?;
                (3, None)
            }
            Payload::Settings(entries) => {
                check_settings(
                    entries.span.of(storage).ok_or(Error::Shape(Flaw::Span))?,
                    entries.count,
                    role,
                )?;
                (4, Some(entries.span))
            }
            Payload::PushPromise { .. } if role == Role::Client => return Err(Error::Kind),
            Payload::PushPromise {
                promised, fragment, ..
            } => {
                if promised == 0 || promised > MAX_WINDOW {
                    return Err(Error::Stream);
                }
                put_fields(fields, len, &promised.to_be_bytes())?;
                (5, Some(fragment))
            }
            Payload::Ping(opaque) => {
                put_fields(fields, len, &opaque)?;
                (6, None)
            }
            Payload::GoAway {
                last_stream,
                code,
                debug,
            } => {
                if last_stream > MAX_WINDOW {
                    return Err(Error::Stream);
                }
                put_fields(fields, len, &last_stream.to_be_bytes())?;
                put_fields(fields, len, &code.to_be_bytes())?;
                (7, Some(debug))
            }
            Payload::WindowUpdate(n) => {
                if n == 0 || n > MAX_WINDOW {
                    return Err(Error::Window);
                }
                put_fields(fields, len, &n.to_be_bytes())?;
                (8, None)
            }
            Payload::Continuation(s) => (9, Some(s)),
            Payload::Unknown { kind, bytes } => {
                if kind <= 9 {
                    return Err(Error::Kind);
                }
                (kind, Some(bytes))
            }
        })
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
        header.fields(MAX_FRAME_SIZE as u32)?;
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
    use fictionet_codec::parse::Feed;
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
        let mut parser = Frame::parser(DEFAULT_FRAME_SIZE as u32);
        let (before, after) = bytes.split_at(cut);
        parser.feed(&mut Piece::new(before));
        parser.feed(&mut Piece::new(after));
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
                length: u32::try_from(payload.len()).map_err(|_| Error::Length)?,
                kind,
                flags: 0,
                stream,
            };
            let bytes = wire(header, payload)?;
            for cut in 0..=bytes.len() {
                let frame = read(&bytes, cut)?;
                assert_eq!(frame.stream, stream);
                let mut encoded = [0; 64];
                // Only a server sends PUSH_PROMISE.
                let role = if kind == 5 {
                    Role::Server
                } else {
                    Role::Client
                };
                let (n, done) = frame.emitter(role, &bytes)?.emit(&mut encoded);
                assert!(done && n == bytes.len());
                let rebuilt = read(encoded.get(..n).ok_or(Error::Length)?, 0)?;
                assert_eq!(rebuilt, frame);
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
                    length: u32::try_from(payload.len()).map_err(|_| Error::Length)?,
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
        let mut parser = Frame::parser(DEFAULT_FRAME_SIZE as u32);
        parser.feed(&mut input);
        assert_eq!(input.as_ref().len(), bytes.len());
        assert!(!parser.feed(&mut input));
        assert!(parser.next().is_some());
        parser.reset();
        parser.feed(&mut input);
        assert_eq!(input.as_ref(), []);
        assert!(parser.next().is_some());
        Ok(())
    }

    /// What one reader does with `wire`: the outcome, the octets taken and
    /// whether it then ends cleanly, given the whole slice (`run` reads what
    /// it can from it) or one octet at a time (`byte` only).
    fn outcome(wire: &[u8], whole: bool) -> (Option<Result<Fed<Frame>, Error>>, usize, bool) {
        let mut parser = Frame::parser(DEFAULT_FRAME_SIZE as u32);
        let taken = if whole {
            let mut piece = Piece::new(wire);
            parser.feed(&mut piece);
            wire.len() - piece.len()
        } else {
            let mut taken = 0;
            for &octet in wire {
                if parser.full() {
                    break;
                }
                parser.byte(octet);
                taken += 1;
            }
            taken
        };
        let found = parser.next();
        (found, taken, parser.end().is_ok())
    }

    /// The slice path (the header, the fixed fields and whole SETTINGS
    /// entries read from the slice, the rest of a payload spanned) ends where
    /// the octet path ends, with the same frame or refusal: for every frame
    /// type, padded and not, refused headers, fields and setting values, and
    /// cut frames.
    #[test]
    fn the_slice_path_reads_what_the_octet_path_reads() {
        let frames: [(u8, u8, u32, &[u8]); 24] = [
            (0, 0, 1, b"data"),
            (0, 8, 1, &[2, b'd', 0, 0]),
            (0, 8, 1, &[9, b'd']),
            (0, 8, 1, &[1, b'd', 1]),
            (1, 4, 1, b"\x82"),
            (1, 0x2c, 3, &[1, 0x80, 0, 0, 1, 15, 0x82, 0]),
            (2, 0, 1, &[0, 0, 0, 3, 7]),
            (2, 0, 1, &[0, 0, 3]),
            (3, 0, 1, &[0, 0, 0, 8]),
            (4, 0, 0, &[0, 3, 0, 0, 0, 100, 0, 4, 0, 1, 0, 0]),
            (4, 0, 0, &[0, 4, 0x80, 0, 0, 0]),
            (4, 0, 0, &[0, 2, 0, 0, 0, 2]),
            (4, 0, 0, &[0, 5, 0, 0, 0x3f, 0xff, 0, 1, 0, 0, 0, 0]),
            (4, 1, 0, &[]),
            (4, 0, 0, &[0, 1, 0]),
            (4, 0, 1, &[]),
            (5, 4, 1, &[0, 0, 0, 2, 0x82]),
            (5, 4, 1, &[0, 0, 0, 0]),
            (6, 0, 0, b"opaque!!"),
            (6, 1, 0, b"opaque"),
            (7, 0, 0, &[0, 0, 0, 3, 0, 0, 0, 0, b'x']),
            (8, 0, 1, &[0, 0, 0, 0]),
            (8, 0, 0, &[0x80, 0, 0, 9]),
            (9, 4, 1, b"\x82"),
        ];
        let mut cases = 0;
        for (kind, flags, stream, payload) in frames {
            let length = u32::try_from(payload.len()).unwrap_or(0);
            let [_, high, middle, low] = length.to_be_bytes();
            let mut wire = vec![high, middle, low, kind, flags];
            wire.extend_from_slice(&stream.to_be_bytes());
            wire.extend_from_slice(payload);
            wire.extend_from_slice(b"next");
            for end in 0..=wire.len() {
                let part = &wire[..end];
                assert_eq!(
                    outcome(part, true),
                    outcome(part, false),
                    "{kind} {flags} {end}"
                );
                cases += 1;
            }
        }
        assert!(cases > 300, "{cases} cases");
    }

    /// A payload one octet over the receiver's `SETTINGS_MAX_FRAME_SIZE` is
    /// refused from the header, at the default limit and at a larger one,
    /// and a reset or refused reader keeps its limit (RFC 9113 section 4.2).
    #[test]
    fn a_frame_over_the_receivers_limit_is_refused() -> Result<(), Error> {
        for limit in [DEFAULT_FRAME_SIZE as u32, 20000] {
            let mut header = wire(
                FrameHeader {
                    length: limit + 1,
                    kind: 0,
                    flags: 0,
                    stream: 1,
                },
                &[],
            )?;
            let mut parser = Frame::parser(limit);
            for _ in 0..2 {
                for &octet in &header {
                    parser.byte(octet);
                }
                assert!(matches!(parser.next(), Some(Err(Error::Length))));
                parser.reset();
            }
            header = wire(
                FrameHeader {
                    length: limit,
                    kind: 0,
                    flags: 0,
                    stream: 1,
                },
                &[],
            )?;
            for &octet in &header {
                parser.byte(octet);
            }
            assert!(parser.next().is_none());
            assert!(!parser.full());
        }
        Ok(())
    }

    /// A server never writes `ENABLE_PUSH` other than 0; a client may write
    /// 0 or 1 (RFC 9113 section 6.5.2).
    #[test]
    fn a_server_never_enables_push() {
        for (value, client, server) in [(0u8, true, true), (1, true, false), (2, false, false)] {
            let storage = [0, 2, 0, 0, 0, value];
            let frame = Frame {
                stream: 0,
                flags: 0,
                payload: Payload::Settings(SettingList::new(Span { start: 0, end: 6 }, 1)),
            };
            assert_eq!(frame.emitter(Role::Client, &storage).is_ok(), client);
            assert_eq!(frame.emitter(Role::Server, &storage).is_ok(), server);
        }
    }

    /// A client cannot push (RFC 9113 section 8.4).
    #[test]
    fn a_client_never_writes_push_promise() {
        let frame = Frame {
            stream: 1,
            flags: 4,
            payload: Payload::PushPromise {
                promised: 2,
                fragment: Span { start: 0, end: 1 },
                padding: None,
            },
        };
        assert_eq!(
            frame.emitter(Role::Client, &[0x82]).err(),
            Some(Error::Kind)
        );
        assert!(frame.emitter(Role::Server, &[0x82]).is_ok());
    }
}
