//! Messages: DATA, HEADERS, CANCEL_PUSH, SETTINGS and its entries,
//! PUSH_PROMISE, GOAWAY, MAX_PUSH_ID, unknown frames and unidirectional
//! stream prefixes from RFC 9114 sections 6 and 7; PRIORITY_UPDATE and
//! Priority dictionaries from RFC 9218 sections 4, 5 and 7.2, with the
//! structured field grammar of RFC 8941. ENABLE_CONNECT_PROTOCOL follows
//! RFC 9220 section 3. QPACK field sections remain opaque spans.
//!
//! Parsers keep fields, never input buffers. Spans count from the start
//! of the message. Integer widths are retained, including nonminimal
//! encodings. Stream placement, negotiated limits, HTTP field semantics,
//! QPACK tables and connection state belong to the engine.

use fictionet_codec::emit::{Each, PutBytes};
use fictionet_codec::layout::{Layout, List, ListOf, span_at};
use fictionet_codec::parse::Bytewise;
use fictionet_codec::parse::{Seq, Span};
use fictionet_codec::view::{Name, Place, Value, View};
use fictionet_codec::{Emit, Fed, Flaw, Parse, layout};
use fictionet_core::{SM, Source, Time};

use fictionet_proto_quic::quic::{Integer, PutInteger, VarInt};

pub const MAX_VARINT: u64 = fictionet_proto_quic::quic::MAX_VARINT;
pub const MAX_FRAME_HEADER: usize = 16;
pub const MAX_SETTINGS: usize = 128;
pub const MAX_SETTINGS_BYTES: usize = MAX_SETTINGS * 16;
pub const MAX_STREAM_HEADER: usize = 16;
pub const MAX_PRIORITY_BYTES: usize = 4096;
pub const MAX_PRIORITY_MEMBERS: usize = 128;
pub const MAX_PRIORITY_ITEMS: usize = 128;

pub mod frame_type {
    pub const DATA: u64 = 0;
    pub const HEADERS: u64 = 1;
    pub const CANCEL_PUSH: u64 = 3;
    pub const SETTINGS: u64 = 4;
    pub const PUSH_PROMISE: u64 = 5;
    pub const GOAWAY: u64 = 7;
    pub const MAX_PUSH_ID: u64 = 0x0d;
    pub const PRIORITY_UPDATE_REQUEST: u64 = 0x0f0700;
    pub const PRIORITY_UPDATE_PUSH: u64 = 0x0f0701;
}

pub mod setting {
    pub const QPACK_MAX_TABLE_CAPACITY: u64 = 1;
    pub const MAX_FIELD_SECTION_SIZE: u64 = 6;
    pub const QPACK_BLOCKED_STREAMS: u64 = 7;
    pub const ENABLE_CONNECT_PROTOCOL: u64 = 8;
}

pub mod error_code {
    pub const NO_ERROR: u64 = 0x100;
    pub const GENERAL_PROTOCOL_ERROR: u64 = 0x101;
    pub const INTERNAL_ERROR: u64 = 0x102;
    pub const STREAM_CREATION_ERROR: u64 = 0x103;
    pub const CLOSED_CRITICAL_STREAM: u64 = 0x104;
    pub const FRAME_UNEXPECTED: u64 = 0x105;
    pub const FRAME_ERROR: u64 = 0x106;
    pub const EXCESSIVE_LOAD: u64 = 0x107;
    pub const ID_ERROR: u64 = 0x108;
    pub const SETTINGS_ERROR: u64 = 0x109;
    pub const MISSING_SETTINGS: u64 = 0x10a;
    pub const REQUEST_REJECTED: u64 = 0x10b;
    pub const REQUEST_CANCELLED: u64 = 0x10c;
    pub const REQUEST_INCOMPLETE: u64 = 0x10d;
    pub const MESSAGE_ERROR: u64 = 0x10e;
    pub const CONNECT_ERROR: u64 = 0x10f;
    pub const VERSION_FALLBACK: u64 = 0x110;
    pub const QPACK_DECOMPRESSION_FAILED: u64 = 0x200;
    pub const QPACK_ENCODER_STREAM_ERROR: u64 = 0x201;
    pub const QPACK_DECODER_STREAM_ERROR: u64 = 0x202;
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    Shape(Flaw),
    Length,
    Limit,
    Kind,
    Id,
    DuplicateSetting(u64),
    Http2Setting(u64),
    SettingValue,
    Priority,
}

impl From<Flaw> for Error {
    fn from(error: Flaw) -> Self {
        Self::Shape(error)
    }
}

pub const fn is_reserved(value: u64) -> bool {
    value >= 0x21 && value <= MAX_VARINT && (value - 0x21).is_multiple_of(0x1f)
}

fn allowed_kind(kind: u64) -> bool {
    !matches!(kind, 2 | 6 | 8 | 9)
}

fn known_kind(kind: u64) -> bool {
    matches!(kind, 0..=9 | 0x0d | 0x0f0700 | 0x0f0701)
}

/// Whether a frame of type `kind` can have a payload of `length` octets on
/// the wire (RFC 9114 7.1, 7.2): any length a variable-length integer holds,
/// except that a payload of exactly one variable-length integer
/// (CANCEL_PUSH, GOAWAY, MAX_PUSH_ID) takes one to eight octets. Limits on
/// what a reader keeps are the reader's, not the header's: see
/// [`local_limit`].
fn allowed_length(kind: u64, length: u64) -> bool {
    !matches!(kind, 3 | 7 | 0x0d) || (length >= 1 && length <= 8)
}

/// The largest payload this crate's frame reader takes of a type whose
/// payload it reads into a value (SETTINGS, PRIORITY_UPDATE), or `None` for
/// a type whose payload it only spans or skips (DATA, HEADERS, PUSH_PROMISE
/// field sections, unknown types), which may be as long as the wire allows.
fn local_limit(kind: u64) -> Option<u64> {
    match kind {
        4 => Some(MAX_SETTINGS_BYTES as u64),
        0x0f0700 | 0x0f0701 => Some(MAX_PRIORITY_BYTES as u64 + 8),
        _ => None,
    }
}

layout! {
    pub struct FrameHeader else Error {
        kind: VarInt where { allowed_kind(kind.value), else Error::Kind },
        length: VarInt where { allowed_length(kind.value, length.value), else Error::Length },
    }
}

layout! {
    pub struct Setting else Error {
        id: VarInt where { !matches!(id.value, 2..=5), else Error::Http2Setting(id.value) },
        value: VarInt where { id.value != setting::ENABLE_CONNECT_PROTOCOL || value.value <= 1, else Error::SettingValue },
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Settings {
    pub entries: List<Setting>,
}

pub struct ReadSettings {
    entry: <Setting as Layout<'static>>::Parser,
    ids: [u64; MAX_SETTINGS],
    count: usize,
    used: usize,
    boundary: usize,
    done: bool,
    out: Option<Result<Fed<Settings>, Error>>,
}
impl ReadSettings {
    fn advance_byte(&mut self, byte: u8) -> Result<Option<Settings>, Error> {
        self.used = self
            .used
            .checked_add(1)
            .filter(|n| *n <= MAX_SETTINGS_BYTES)
            .ok_or(Error::Limit)?;
        if let Some(entry) = {
            let parser = &mut self.entry;
            parser.byte(byte);
            parser.next().transpose()?.map(Fed::found)
        } {
            if self
                .ids
                .get(..self.count)
                .ok_or(Error::Limit)?
                .contains(&entry.id.value)
            {
                return Err(Error::DuplicateSetting(entry.id.value));
            }
            let Some(slot) = self.ids.get_mut(self.count) else {
                return Err(Error::Limit);
            };
            *slot = entry.id.value;
            self.count = self.count.checked_add(1).ok_or(Error::Limit)?;
            self.boundary = self.used;
            self.entry.reset();
        }
        Ok(None)
    }
}

impl Bytewise for ReadSettings {
    fn full(&self) -> bool {
        self.done || self.out.is_some()
    }

    fn byte(&mut self, byte: u8) {
        if self.full() {
            return;
        }

        match self.advance_byte(byte) {
            Ok(None) => {}
            Ok(Some(value)) => {
                self.done = true;
                self.out = Some(Ok(Fed::Last(value)));
            }
            Err(error) => {
                self.done = true;
                self.out = Some(Err(error));
            }
        }
    }
}
impl SM<u8> for ReadSettings {
    fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        fictionet_codec::parse::pull(self, now, inputs)
    }
}
impl Source<Result<Fed<Settings>, Error>> for ReadSettings {
    fn next(&mut self) -> Option<Result<Fed<Settings>, Error>> {
        self.out.take()
    }
}
impl Parse for ReadSettings {
    type Out = Settings;
    type Error = Error;
    fn end(&mut self) -> Result<(), Error> {
        if self.done {
            return Ok(());
        }
        if self.used != self.boundary {
            return Err(Flaw::Cut.into());
        }
        self.done = true;
        self.out = Some(Ok(Fed::Last(Settings {
            entries: List::new(span_at(0, self.used), self.count),
        })));
        Ok(())
    }
    fn reset(&mut self) {
        *self = Settings::parser();
    }
    fn show<V: View>(&self, found: &Settings, place: Place<'_>, view: &mut V) {
        Settings::show_fields(
            found,
            Name::Is("settings"),
            place.fed,
            fictionet_codec::parse::rest(place.input, place.fed),
            view,
        );
    }
}
impl<'a> Layout<'a> for Settings {
    type Value = Self;
    type Error = Error;
    type Parser = ReadSettings;
    type Emitter = PutBytes<'a>;
    const EMPTY: Self = Self {
        entries: List::EMPTY,
    };

    fn parser() -> ReadSettings {
        ReadSettings {
            entry: Setting::parser(),
            ids: [0; MAX_SETTINGS],
            count: 0,
            used: 0,
            boundary: 0,
            done: false,
            out: None,
        }
    }

    fn emitter(value: &Self, bytes: &'a [u8]) -> Result<PutBytes<'a>, Error> {
        let entries = value.entries.span.of(bytes).ok_or(Flaw::Span)?;
        let mut parser = Self::parser();
        parser.step(Time(0), &mut fictionet_core::Piece::new(entries));
        parser.end()?;
        let found = parser.next().ok_or(Flaw::Short)??.found();
        if found.entries.count != value.entries.count {
            return Err(Error::Length);
        }
        Ok(PutBytes::new(entries))
    }

    fn size(value: &Self) -> usize {
        Self::wire_size(value)
    }

    fn shifted(value: Self, by: usize) -> Result<Self, Flaw> {
        Ok(Self {
            entries: ListOf::<Setting>::shifted(value.entries, by)?,
        })
    }

    fn show<V: View>(value: &Self, name: Name, at: usize, bytes: &[u8], view: &mut V) {
        Self::show_fields(value, name, at, bytes, view);
    }
}
impl Settings {
    fn wire_size(value: &Self) -> usize {
        value.entries.span.len()
    }
    fn show_fields<V: View>(value: &Self, name: Name, at: usize, bytes: &[u8], view: &mut V) {
        ListOf::<Setting>::show(&value.entries, name, at, bytes, view);
    }
}

layout! { pub struct PushPromise { push_id: VarInt, field_section: bytes, } }
layout! { pub struct PriorityUpdate { element: VarInt, value: bytes, } }

/// A payload's variant determines its frame type; unknown types remain
/// visible. PRIORITY_UPDATE syntax is decoded separately as a Priority,
/// so a capture can inspect malformed dictionaries too.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Payload {
    Data(Span),
    Headers(Span),
    CancelPush(VarInt),
    Settings(Settings),
    PushPromise(PushPromise),
    Goaway(VarInt),
    MaxPushId(VarInt),
    PriorityUpdateRequest(PriorityUpdate),
    PriorityUpdatePush(PriorityUpdate),
    Unknown(Span),
}

impl Payload {
    fn size(&self) -> usize {
        match self {
            Self::Data(s) | Self::Headers(s) | Self::Unknown(s) => s.len(),
            Self::CancelPush(n) | Self::Goaway(n) | Self::MaxPushId(n) => VarInt::size(n),
            Self::Settings(s) => Settings::size(s),
            Self::PushPromise(p) => PushPromise::size(p),
            Self::PriorityUpdateRequest(p) | Self::PriorityUpdatePush(p) => PriorityUpdate::size(p),
        }
    }

    fn fits(&self, kind: u64) -> bool {
        match self {
            Self::Data(_) => kind == 0,
            Self::Headers(_) => kind == 1,
            Self::CancelPush(_) => kind == 3,
            Self::Settings(_) => kind == 4,
            Self::PushPromise(_) => kind == 5,
            Self::Goaway(_) => kind == 7,
            Self::MaxPushId(_) => kind == 0x0d,
            Self::PriorityUpdateRequest(p) => kind == 0x0f0700 && p.element.value.is_multiple_of(4),
            Self::PriorityUpdatePush(_) => kind == 0x0f0701,
            Self::Unknown(_) => !known_kind(kind),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Frame {
    pub header: FrameHeader,
    pub payload: Payload,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum FrameAt {
    Header,
    Id,
    Bytes,
    Settings,
    Done,
}

pub struct ReadFrame {
    head: <FrameHeader as Layout<'static>>::Parser,
    header: FrameHeader,
    integer: Integer,
    id: VarInt,
    settings: ReadSettings,
    at: FrameAt,
    used: usize,
    body: usize,
    start: usize,
    /// Payload octets still to come: up to the largest variable-length
    /// integer, whatever the platform's `usize`.
    left: u64,
    out: Option<Result<Fed<Frame>, Error>>,
}
impl ReadFrame {
    fn finish(&mut self) -> Result<Frame, Error> {
        let bytes = Span {
            start: self.start,
            end: self.used,
        };
        let payload = match self.header.kind.value {
            0 => Payload::Data(bytes),
            1 => Payload::Headers(bytes),
            3 => Payload::CancelPush(self.id),
            4 => Payload::Settings(Settings::shifted(
                {
                    self.settings.end()?;
                    self.settings.next().ok_or(Flaw::Short)??.found()
                },
                self.body,
            )?),
            5 => Payload::PushPromise(PushPromise {
                push_id: self.id,
                field_section: bytes,
            }),
            7 => Payload::Goaway(self.id),
            0x0d => Payload::MaxPushId(self.id),
            0x0f0700 => Payload::PriorityUpdateRequest(PriorityUpdate {
                element: self.id,
                value: bytes,
            }),
            0x0f0701 => Payload::PriorityUpdatePush(PriorityUpdate {
                element: self.id,
                value: bytes,
            }),
            _ => Payload::Unknown(bytes),
        };
        self.finish_frame(payload)
    }

    fn finish_frame(&mut self, payload: Payload) -> Result<Frame, Error> {
        if !payload.fits(self.header.kind.value) {
            return Err(Error::Id);
        }
        self.at = FrameAt::Done;
        Ok(Frame {
            header: self.header,
            payload,
        })
    }
}

impl ReadFrame {
    fn advance_byte(&mut self, byte: u8) -> Result<Option<Frame>, Error> {
        self.used = self.used.checked_add(1).ok_or(Error::Limit)?;
        if self.at == FrameAt::Header {
            if let Some(header) = {
                let parser = &mut self.head;
                parser.byte(byte);
                parser.next().transpose()?.map(Fed::found)
            } {
                self.header = header;
                if let Some(limit) = local_limit(header.kind.value)
                    && header.length.value > limit
                {
                    return Err(Error::Limit);
                }
                self.left = header.length.value;
                self.body = self.used;
                self.start = self.used;
                self.at = match header.kind.value {
                    3 | 5 | 7 | 0x0d | 0x0f0700 | 0x0f0701 => FrameAt::Id,
                    4 => FrameAt::Settings,
                    _ => FrameAt::Bytes,
                };
                if self.left == 0 {
                    if self.at == FrameAt::Id {
                        return Err(Error::Length);
                    }
                    return match self.finish() {
                        Ok(value) => Ok(Some(value)),
                        Err(error) => Err(error),
                    };
                }
            }
            return Ok(None);
        }
        self.left = self.left.checked_sub(1).ok_or(Error::Length)?;
        self.payload_byte(byte)?;
        self.finish_byte()
    }

    fn payload_byte(&mut self, byte: u8) -> Result<(), Error> {
        match self.at {
            FrameAt::Id => {
                if let Some(id) = {
                    let parser = &mut self.integer;
                    parser.byte(byte);
                    parser.next().transpose()?.map(Fed::found)
                } {
                    self.id = id;
                    self.start = self.used;
                    if matches!(self.header.kind.value, 3 | 7 | 0x0d) && self.left != 0 {
                        return Err(Error::Length);
                    }
                    if self.header.kind.value == 0x0f0700 && !id.value.is_multiple_of(4) {
                        return Err(Error::Id);
                    }
                    if matches!(self.header.kind.value, 0x0f0700 | 0x0f0701)
                        && self.left > MAX_PRIORITY_BYTES as u64
                    {
                        return Err(Error::Limit);
                    }
                    self.at = FrameAt::Bytes;
                } else if self.left == 0 {
                    return Err(Error::Length);
                }
            }
            FrameAt::Settings => {
                {
                    let parser = &mut self.settings;
                    parser.byte(byte);
                    parser.next().transpose()?.map(Fed::found)
                };
            }
            FrameAt::Bytes => {
                if matches!(self.header.kind.value, 0x0f0700 | 0x0f0701)
                    && !matches!(byte, b'\t' | 0x20..=0x7e)
                {
                    return Err(Error::Priority);
                }
            }
            _ => return Err(Error::Length),
        }
        Ok(())
    }

    fn finish_byte(&mut self) -> Result<Option<Frame>, Error> {
        if self.left == 0 {
            match self.finish() {
                Ok(value) => Ok(Some(value)),
                Err(error) => Err(error),
            }
        } else {
            Ok(None)
        }
    }
}

impl Bytewise for ReadFrame {
    fn full(&self) -> bool {
        self.at == FrameAt::Done || self.out.is_some()
    }

    fn byte(&mut self, byte: u8) {
        if self.full() {
            return;
        }

        match self.advance_byte(byte) {
            Ok(None) => {}
            Ok(Some(value)) => {
                self.at = FrameAt::Done;
                self.out = Some(Ok(Fed::Last(value)));
            }
            Err(error) => {
                self.at = FrameAt::Done;
                self.out = Some(Err(error));
            }
        }
    }

    fn run(&mut self, bytes: &[u8]) -> usize {
        if self.full()
            || self.at != FrameAt::Bytes
            || matches!(self.header.kind.value, 0x0f0700 | 0x0f0701)
        {
            return 0;
        }
        // At most the payload left, which may be more than a `usize` holds.
        let left = match usize::try_from(self.left) {
            Ok(left) => left,
            Err(_) => usize::MAX,
        };
        let count = bytes
            .len()
            .min(left)
            .min(usize::MAX.saturating_sub(self.used));
        let Some(part) = bytes.get(..count) else {
            return 0;
        };
        let Some((last, before)) = part.split_last() else {
            return 0;
        };
        let skipped = before.len();
        self.used = self.used.saturating_add(skipped);
        self.left = self.left.saturating_sub(skipped as u64);
        self.byte(*last);
        count
    }
}
impl SM<u8> for ReadFrame {
    fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        fictionet_codec::parse::pull(self, now, inputs)
    }
}
impl Source<Result<Fed<Frame>, Error>> for ReadFrame {
    fn next(&mut self) -> Option<Result<Fed<Frame>, Error>> {
        self.out.take()
    }
}
impl Parse for ReadFrame {
    type Out = Frame;
    type Error = Error;
    fn end(&mut self) -> Result<(), Error> {
        if self.at == FrameAt::Done || self.used == 0 {
            Ok(())
        } else {
            Err(Flaw::Cut.into())
        }
    }
    fn reset(&mut self) {
        *self = Frame::parser();
    }
    fn show<V: View>(&self, found: &Frame, place: Place<'_>, view: &mut V) {
        Frame::show_fields(
            *found,
            Name::Is("frame"),
            place.fed,
            fictionet_codec::parse::rest(place.input, place.fed),
            view,
        );
    }
}
pub enum PutPayload<'a> {
    Bytes(PutBytes<'a>),
    Id(PutInteger),
    PushPromise(<PushPromise as Layout<'a>>::Emitter),
    PriorityUpdate(<PriorityUpdate as Layout<'a>>::Emitter),
}

impl Emit for PutPayload<'_> {
    fn emit(&mut self, out: &mut [u8]) -> (usize, bool) {
        match self {
            Self::Bytes(p) => p.emit(out),
            Self::Id(p) => p.emit(out),
            Self::PushPromise(p) => p.emit(out),
            Self::PriorityUpdate(p) => p.emit(out),
        }
    }
}

impl<'a> Layout<'a> for Frame {
    type Value = Self;
    type Error = Error;
    type Parser = ReadFrame;
    type Emitter = Seq<<FrameHeader as Layout<'a>>::Emitter, PutPayload<'a>>;
    const EMPTY: Self = Self {
        header: FrameHeader::EMPTY,
        payload: Payload::Data(Span::EMPTY),
    };

    fn parser() -> ReadFrame {
        ReadFrame {
            head: FrameHeader::parser(),
            header: FrameHeader::EMPTY,
            integer: Integer::default(),
            id: VarInt::EMPTY,
            settings: Settings::parser(),
            out: None,
            at: FrameAt::Header,
            used: 0,
            body: 0,
            start: 0,
            left: 0,
        }
    }

    fn emitter(value: &Self, bytes: &'a [u8]) -> Result<Self::Emitter, Error> {
        let header = FrameHeader::emitter(&value.header, bytes)?;
        if !value.payload.fits(value.header.kind.value) {
            return Err(Error::Kind);
        }
        if value.header.length.value
            != u64::try_from(value.payload.size()).map_err(|_| Error::Length)?
        {
            return Err(Error::Length);
        }
        let payload = match &value.payload {
            Payload::Data(s) | Payload::Headers(s) | Payload::Unknown(s) => {
                PutPayload::Bytes(PutBytes::new(s.of(bytes).ok_or(Flaw::Span)?))
            }
            Payload::CancelPush(n) | Payload::Goaway(n) | Payload::MaxPushId(n) => {
                PutPayload::Id(VarInt::emitter(n, bytes)?)
            }
            Payload::Settings(s) => PutPayload::Bytes(Settings::emitter(s, bytes)?),
            Payload::PushPromise(p) => PutPayload::PushPromise(PushPromise::emitter(p, bytes)?),
            Payload::PriorityUpdateRequest(p) | Payload::PriorityUpdatePush(p) => {
                let text = p.value.of(bytes).ok_or(Flaw::Span)?;
                if text.len() > MAX_PRIORITY_BYTES {
                    return Err(Error::Priority);
                }
                let mut valid = true;
                for &byte in text {
                    valid &= matches!(byte, b'\t' | 0x20..=0x7e);
                }
                if !valid {
                    return Err(Error::Priority);
                }
                PutPayload::PriorityUpdate(PriorityUpdate::emitter(p, bytes)?)
            }
        };
        Ok(Seq::new(header, payload))
    }

    fn size(value: &Self) -> usize {
        Self::wire_size(value)
    }

    fn shifted(mut value: Self, by: usize) -> Result<Self, Flaw> {
        match &mut value.payload {
            Payload::Data(s) | Payload::Headers(s) | Payload::Unknown(s) => {
                *s = s.shifted(by).ok_or(Flaw::Long)?
            }
            Payload::Settings(s) => *s = Settings::shifted(*s, by)?,
            Payload::PushPromise(p) => *p = PushPromise::shifted(*p, by)?,
            Payload::PriorityUpdateRequest(p) | Payload::PriorityUpdatePush(p) => {
                *p = PriorityUpdate::shifted(*p, by)?
            }
            _ => {}
        }
        Ok(value)
    }

    fn show<V: View>(value: &Self, name: Name, at: usize, bytes: &[u8], view: &mut V) {
        Self::show_fields(*value, name, at, bytes, view);
    }
}
impl Frame {
    fn wire_size(value: &Self) -> usize {
        FrameHeader::size(&value.header).saturating_add(value.payload.size())
    }
    fn show_fields<V: View>(value: Self, name: Name, at: usize, bytes: &[u8], view: &mut V) {
        let size = Self::wire_size(&value);
        let header_size = FrameHeader::size(&value.header);
        view.open(name, span_at(at, size));
        FrameHeader::show(&value.header, Name::Is("header"), at, bytes, view);
        let at = at.saturating_add(header_size);
        match value.payload {
            Payload::Data(s) | Payload::Headers(s) | Payload::Unknown(s) => {
                let span = span_at(at, s.len());
                let place = Place {
                    input: bytes,
                    fed: 0,
                    at: span,
                };
                view.field(Name::Is("payload"), span, place.bytes(s));
                view.close();
                return;
            }
            Payload::CancelPush(n) | Payload::Goaway(n) | Payload::MaxPushId(n) => {
                VarInt::show(&n, Name::Is("id"), at, bytes, view);
                view.close();
                return;
            }
            Payload::Settings(s) => {
                Settings::show(&s, Name::Is("settings"), at, bytes, view);
                view.close();
                return;
            }
            Payload::PushPromise(p) => {
                PushPromise::show(&p, Name::Is("promise"), at, bytes, view);
                view.close();
                return;
            }
            Payload::PriorityUpdateRequest(p) | Payload::PriorityUpdatePush(p) => {
                PriorityUpdate::show(&p, Name::Is("priority update"), at, bytes, view);
                view.close();
                return;
            }
        }
    }
}

/// The type of a unidirectional stream, followed by an ID only for push.
/// Unknown types use exactly the same prefix as known non-push types.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StreamHeader {
    pub kind: VarInt,
    pub push_id: Option<VarInt>,
}

#[derive(Default)]
pub struct ReadStreamHeader {
    integer: Integer,
    kind: Option<VarInt>,
    used: usize,
    done: bool,
    out: Option<Result<Fed<StreamHeader>, Flaw>>,
}
impl ReadStreamHeader {
    fn advance_byte(&mut self, byte: u8) -> Result<Option<StreamHeader>, Flaw> {
        self.used = self.used.checked_add(1).ok_or(Flaw::Long)?;
        let Some(number) = ({
            let parser = &mut self.integer;
            parser.byte(byte);
            parser.next().transpose()?.map(Fed::found)
        }) else {
            return Ok(None);
        };
        if let Some(kind) = self.kind {
            return Ok(Some(StreamHeader {
                kind,
                push_id: Some(number),
            }));
        }
        if number.value == 1 {
            self.kind = Some(number);
            self.integer.reset();
            Ok(None)
        } else {
            Ok(Some(StreamHeader {
                kind: number,
                push_id: None,
            }))
        }
    }
}

impl Bytewise for ReadStreamHeader {
    fn full(&self) -> bool {
        self.done || self.out.is_some()
    }

    fn byte(&mut self, byte: u8) {
        if self.full() {
            return;
        }

        match self.advance_byte(byte) {
            Ok(None) => {}
            Ok(Some(value)) => {
                self.done = true;
                self.out = Some(Ok(Fed::Last(value)));
            }
            Err(error) => {
                self.done = true;
                self.out = Some(Err(error));
            }
        }
    }
}
impl SM<u8> for ReadStreamHeader {
    fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        fictionet_codec::parse::pull(self, now, inputs)
    }
}
impl Source<Result<Fed<StreamHeader>, Flaw>> for ReadStreamHeader {
    fn next(&mut self) -> Option<Result<Fed<StreamHeader>, Flaw>> {
        self.out.take()
    }
}
impl Parse for ReadStreamHeader {
    type Out = StreamHeader;
    type Error = Flaw;
    fn end(&mut self) -> Result<(), Flaw> {
        if self.done || self.used == 0 {
            Ok(())
        } else {
            Err(Flaw::Cut)
        }
    }
    fn reset(&mut self) {
        *self = Self::default();
    }
    fn show<V: View>(&self, found: &StreamHeader, place: Place<'_>, view: &mut V) {
        StreamHeader::show_fields(
            found,
            Name::Is("stream header"),
            place.fed,
            fictionet_codec::parse::rest(place.input, place.fed),
            view,
        );
    }
}
impl<'a> Layout<'a> for StreamHeader {
    type Value = Self;
    type Error = Flaw;
    type Parser = ReadStreamHeader;
    type Emitter = Seq<PutInteger, Each<core::option::IntoIter<PutInteger>>>;
    const EMPTY: Self = Self {
        kind: VarInt::EMPTY,
        push_id: None,
    };

    fn parser() -> ReadStreamHeader {
        ReadStreamHeader::default()
    }

    fn emitter(value: &Self, _: &'a [u8]) -> Result<Self::Emitter, Flaw> {
        if (value.kind.value == 1) != value.push_id.is_some() {
            return Err(Flaw::Size);
        }
        let kind = VarInt::emitter(&value.kind, &[])?;
        let push_id = match value.push_id {
            Some(id) => Some(VarInt::emitter(&id, &[])?),
            None => None,
        };
        Ok(Seq::new(kind, Each::new(push_id.into_iter())))
    }

    fn size(value: &Self) -> usize {
        Self::wire_size(value)
    }

    fn shifted(value: Self, _: usize) -> Result<Self, Flaw> {
        Ok(value)
    }

    fn show<V: View>(value: &Self, name: Name, at: usize, bytes: &[u8], view: &mut V) {
        Self::show_fields(value, name, at, bytes, view);
    }
}
impl StreamHeader {
    fn wire_size(value: &Self) -> usize {
        VarInt::size(&value.kind)
            .saturating_add(value.push_id.as_ref().map_or(0, |id| VarInt::size(id)))
    }
    fn show_fields<V: View>(value: &Self, name: Name, at: usize, bytes: &[u8], view: &mut V) {
        view.open(name, span_at(at, Self::wire_size(value)));
        VarInt::show(&value.kind, Name::Is("type"), at, bytes, view);
        if let Some(id) = value.push_id {
            VarInt::show(
                &id,
                Name::Is("push id"),
                at.saturating_add(VarInt::size(&value.kind)),
                bytes,
                view,
            );
        }
        view.close();
    }
}

/// Recognized members of a Priority dictionary. Unknown members and
/// parameters are parsed and ignored; the last duplicate member wins.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Priority {
    pub urgency: Option<u8>,
    pub incremental: Option<bool>,
}

#[derive(Clone, Copy, PartialEq, Eq)]
enum Site {
    Member,
    Parameter,
    Item,
    ItemParameter,
}

#[derive(Clone, Copy)]
enum Scalar {
    Integer(i64),
    Boolean(bool),
    Other,
}

#[derive(Clone, Copy)]
enum DictAt {
    Start,
    Comma,
    Key {
        first: u8,
        single: bool,
    },
    Parameter,
    Value,
    Sign,
    Number {
        negative: bool,
        digits: u8,
        whole: i64,
        fraction: Option<u8>,
    },
    Boolean,
    Token,
    Quote,
    Escape,
    Binary {
        remainder: u8,
        padding: u8,
    },
    AfterMember,
    Ows,
    InnerSpace,
    AfterItem,
    Done,
}

pub struct ReadPriority {
    out: Option<Result<Fed<Priority>, Error>>,
    at: DictAt,
    site: Site,
    key: u8,
    members: usize,
    items: usize,
    used: usize,
    value: Priority,
}

fn key_first(byte: u8) -> bool {
    matches!(byte, b'a'..=b'z' | b'*')
}
fn key_rest(byte: u8) -> bool {
    key_first(byte) || byte.is_ascii_digit() || matches!(byte, b'_' | b'-' | b'.')
}

impl ReadPriority {
    fn scalar(&mut self, scalar: Scalar) {
        if self.site == Site::Member {
            match self.key {
                b'u' => {
                    self.value.urgency = match scalar {
                        Scalar::Integer(n @ 0..=7) => Some(n as u8),
                        _ => None,
                    }
                }
                b'i' => {
                    self.value.incremental = match scalar {
                        Scalar::Boolean(b) => Some(b),
                        _ => None,
                    }
                }
                _ => {}
            }
        }
        self.at = if matches!(self.site, Site::Item | Site::ItemParameter) {
            DictAt::AfterItem
        } else {
            DictAt::AfterMember
        };
    }

    fn key(&mut self, byte: u8) -> Result<(), Error> {
        if !key_first(byte) {
            return Err(Error::Priority);
        }
        self.members = self.members.checked_add(1).ok_or(Error::Limit)?;
        if self.members > MAX_PRIORITY_MEMBERS {
            return Err(Error::Limit);
        }
        self.at = DictAt::Key {
            first: byte,
            single: true,
        };
        Ok(())
    }

    /// A state may finish before this byte, in which case the next state
    /// reads that same byte. Every such transition advances the grammar.
    fn advance_byte(&mut self, byte: u8) -> Result<(), Error> {
        let mut again = true;
        let mut result = Ok(());
        while again && result.is_ok() {
            match self.transition(byte) {
                Ok(reuse) => again = reuse,
                Err(error) => result = Err(error),
            }
        }
        result
    }

    fn transition(&mut self, byte: u8) -> Result<bool, Error> {
        match self.at {
            DictAt::Start if byte == b' ' => {}
            DictAt::Start | DictAt::Comma => {
                if matches!(self.at, DictAt::Comma) && matches!(byte, b' ' | b'\t') {
                    return Ok(false);
                }
                self.site = Site::Member;
                self.key(byte)?;
            }
            DictAt::Key { first, single } => {
                if key_rest(byte) {
                    self.at = DictAt::Key {
                        first,
                        single: false,
                    };
                } else {
                    if self.site == Site::Member {
                        self.key = if single { first } else { 0 };
                    }
                    if byte == b'=' {
                        self.at = DictAt::Value;
                    } else {
                        self.scalar(Scalar::Boolean(true));
                        return Ok(true);
                    }
                }
            }
            DictAt::Parameter if byte == b' ' => {}
            DictAt::Parameter => self.key(byte)?,
            DictAt::Value => match byte {
                b'(' if self.site == Site::Member => {
                    self.scalar(Scalar::Other);
                    self.at = DictAt::InnerSpace;
                }
                b'?' => self.at = DictAt::Boolean,
                b'-' => self.at = DictAt::Sign,
                b'0'..=b'9' => {
                    self.at = DictAt::Number {
                        negative: false,
                        digits: 1,
                        whole: i64::from(byte - b'0'),
                        fraction: None,
                    }
                }
                b'"' => self.at = DictAt::Quote,
                b':' => {
                    self.at = DictAt::Binary {
                        remainder: 0,
                        padding: 0,
                    }
                }
                b'a'..=b'z' | b'A'..=b'Z' | b'*' => self.at = DictAt::Token,
                _ => return Err(Error::Priority),
            },
            DictAt::Sign => {
                if !byte.is_ascii_digit() {
                    return Err(Error::Priority);
                }
                self.at = DictAt::Number {
                    negative: true,
                    digits: 1,
                    whole: i64::from(byte - b'0'),
                    fraction: None,
                };
            }
            DictAt::Number {
                negative,
                digits,
                whole,
                fraction,
            } => {
                if byte.is_ascii_digit() {
                    let (digits, whole, fraction) = if let Some(fraction) = fraction {
                        if fraction >= 3 {
                            return Err(Error::Priority);
                        }
                        (digits, whole, Some(fraction.saturating_add(1)))
                    } else {
                        if digits >= 15 {
                            return Err(Error::Priority);
                        }
                        (
                            digits.saturating_add(1),
                            whole
                                .checked_mul(10)
                                .and_then(|n| n.checked_add(i64::from(byte - b'0')))
                                .ok_or(Error::Priority)?,
                            None,
                        )
                    };
                    self.at = DictAt::Number {
                        negative,
                        digits,
                        whole,
                        fraction,
                    };
                } else if byte == b'.' && fraction.is_none() && digits <= 12 {
                    self.at = DictAt::Number {
                        negative,
                        digits,
                        whole,
                        fraction: Some(0),
                    };
                } else {
                    self.number(negative, whole, fraction)?;
                    return Ok(true);
                }
            }
            DictAt::Boolean => match byte {
                b'0' | b'1' => self.scalar(Scalar::Boolean(byte == b'1')),
                _ => return Err(Error::Priority),
            },
            DictAt::Token => {
                if !fictionet_codec::ascii::is_tchar(byte) && !matches!(byte, b':' | b'/') {
                    self.scalar(Scalar::Other);
                    return Ok(true);
                }
            }
            DictAt::Quote => match byte {
                b'"' => self.scalar(Scalar::Other),
                b'\\' => self.at = DictAt::Escape,
                0x20..=0x7e => {}
                _ => return Err(Error::Priority),
            },
            DictAt::Escape => {
                if !matches!(byte, b'"' | b'\\') {
                    return Err(Error::Priority);
                }
                self.at = DictAt::Quote;
            }
            DictAt::Binary { remainder, padding } => {
                if byte == b':' {
                    let allowed = match remainder {
                        0 => 0,
                        2 => 2,
                        3 => 1,
                        _ => return Err(Error::Priority),
                    };
                    if padding > allowed {
                        return Err(Error::Priority);
                    }
                    self.scalar(Scalar::Other);
                } else if byte == b'=' && padding < 2 {
                    self.at = DictAt::Binary {
                        remainder,
                        padding: padding.saturating_add(1),
                    };
                } else if padding == 0
                    && (byte.is_ascii_alphanumeric() || matches!(byte, b'+' | b'/'))
                {
                    self.at = DictAt::Binary {
                        remainder: remainder.saturating_add(1) % 4,
                        padding,
                    };
                } else {
                    return Err(Error::Priority);
                }
            }
            DictAt::AfterMember => match byte {
                b';' => {
                    self.site = Site::Parameter;
                    self.at = DictAt::Parameter;
                }
                b',' => self.at = DictAt::Comma,
                b' ' | b'\t' => self.at = DictAt::Ows,
                _ => return Err(Error::Priority),
            },
            DictAt::Ows => match byte {
                b' ' | b'\t' => {}
                b',' => self.at = DictAt::Comma,
                _ => return Err(Error::Priority),
            },
            DictAt::InnerSpace => match byte {
                b' ' => {}
                b')' => self.at = DictAt::AfterMember,
                _ => {
                    self.items = self.items.checked_add(1).ok_or(Error::Limit)?;
                    if self.items > MAX_PRIORITY_ITEMS {
                        return Err(Error::Limit);
                    }
                    self.site = Site::Item;
                    self.at = DictAt::Value;
                    return Ok(true);
                }
            },
            DictAt::AfterItem => match byte {
                b';' => {
                    self.site = Site::ItemParameter;
                    self.at = DictAt::Parameter;
                }
                b' ' => self.at = DictAt::InnerSpace,
                b')' => self.at = DictAt::AfterMember,
                _ => return Err(Error::Priority),
            },
            DictAt::Done => return Err(Error::Priority),
        }
        Ok(false)
    }

    fn number(&mut self, negative: bool, whole: i64, fraction: Option<u8>) -> Result<(), Error> {
        match fraction {
            Some(0) => return Err(Error::Priority),
            Some(_) => self.scalar(Scalar::Other),
            None => self.scalar(Scalar::Integer(if negative {
                whole.checked_neg().ok_or(Error::Priority)?
            } else {
                whole
            })),
        }
        Ok(())
    }
}

impl Bytewise for ReadPriority {
    fn full(&self) -> bool {
        (matches!(self.at, DictAt::Done)) || self.out.is_some()
    }

    fn byte(&mut self, byte: u8) {
        if self.full() {
            return;
        }

        let result = match self.used.checked_add(1) {
            Some(used) if used <= MAX_PRIORITY_BYTES => {
                self.used = used;
                self.advance_byte(byte)
            }
            _ => Err(Error::Limit),
        };
        if let Err(error) = result {
            self.at = DictAt::Done;
            self.out = Some(Err(error));
            return;
        }
    }
}
impl SM<u8> for ReadPriority {
    fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        fictionet_codec::parse::pull(self, now, inputs)
    }
}
impl Source<Result<Fed<Priority>, Error>> for ReadPriority {
    fn next(&mut self) -> Option<Result<Fed<Priority>, Error>> {
        self.out.take()
    }
}
impl Parse for ReadPriority {
    type Out = Priority;
    type Error = Error;
    fn end(&mut self) -> Result<(), Error> {
        match self.at {
            DictAt::Done => return Ok(()),
            DictAt::Number {
                negative,
                whole,
                fraction,
                ..
            } => self.number(negative, whole, fraction)?,
            DictAt::Key { first, single } => {
                if self.site == Site::Member {
                    self.key = if single { first } else { 0 };
                }
                self.scalar(Scalar::Boolean(true));
            }
            DictAt::Token => self.scalar(Scalar::Other),
            _ => {}
        }
        if !matches!(self.at, DictAt::Start | DictAt::AfterMember | DictAt::Ows) {
            return Err(Error::Priority);
        }
        self.at = DictAt::Done;
        self.out = Some(Ok(Fed::Last(self.value)));
        Ok(())
    }

    fn reset(&mut self) {
        *self = Priority::parser();
    }

    fn show<V: View>(&self, found: &Priority, place: Place<'_>, view: &mut V) {
        view.open(Name::Is("priority"), place.at);
        if let Some(urgency) = found.urgency {
            view.field(
                Name::Is("urgency"),
                place.at,
                Value::Number(u128::from(urgency)),
            );
        }
        if let Some(incremental) = found.incremental {
            view.field(Name::Is("incremental"), place.at, Value::Flag(incremental));
        }
        view.close();
    }
}

pub struct PutPriority {
    bytes: [u8; 9],
    len: usize,
    at: usize,
}

impl Emit for PutPriority {
    fn emit(&mut self, out: &mut [u8]) -> (usize, bool) {
        let Some(remaining) = self.bytes.get(self.at..self.len) else {
            return (0, true);
        };
        let (n, done) = PutBytes::new(remaining).emit(out);
        self.at = self.at.saturating_add(n);
        (n, done)
    }
}

impl<'a> Layout<'a> for Priority {
    type Value = Self;
    type Error = Error;
    type Parser = ReadPriority;
    type Emitter = PutPriority;
    const EMPTY: Self = Self {
        urgency: None,
        incremental: None,
    };

    fn parser() -> ReadPriority {
        ReadPriority {
            out: None,
            at: DictAt::Start,
            site: Site::Member,
            key: 0,
            members: 0,
            items: 0,
            used: 0,
            value: Self::EMPTY,
        }
    }

    fn emitter(value: &Self, _: &[u8]) -> Result<PutPriority, Error> {
        let digit = match value.urgency {
            Some(u @ 0..=7) => b'0'.checked_add(u).ok_or(Error::Priority)?,
            Some(_) => return Err(Error::Priority),
            None => b'0',
        };
        let (bytes, len) = match (value.urgency, value.incremental) {
            (None, None) => ([0; 9], 0),
            (Some(_), None) => ([b'u', b'=', digit, 0, 0, 0, 0, 0, 0], 3),
            (None, Some(true)) => ([b'i', 0, 0, 0, 0, 0, 0, 0, 0], 1),
            (None, Some(false)) => ([b'i', b'=', b'?', b'0', 0, 0, 0, 0, 0], 4),
            (Some(_), Some(true)) => ([b'u', b'=', digit, b',', b' ', b'i', 0, 0, 0], 6),
            (Some(_), Some(false)) => ([b'u', b'=', digit, b',', b' ', b'i', b'=', b'?', b'0'], 9),
        };
        Ok(PutPriority { bytes, len, at: 0 })
    }

    fn size(value: &Self) -> usize {
        let urgency: usize = if value.urgency.is_some() { 3 } else { 0 };
        let incremental: usize = match value.incremental {
            None => 0,
            Some(true) => 1,
            Some(false) => 4,
        };
        urgency
            .saturating_add(incremental)
            .saturating_add(if urgency > 0 && incremental > 0 { 2 } else { 0 })
    }

    fn shifted(value: Self, _: usize) -> Result<Self, Flaw> {
        Ok(value)
    }

    fn show<V: View>(value: &Self, name: Name, at: usize, _: &[u8], view: &mut V) {
        let span = span_at(at, Self::size(value));
        view.open(name, span);
        if let Some(u) = value.urgency {
            view.field(Name::Is("urgency"), span, Value::Number(u128::from(u)));
        }
        if let Some(i) = value.incremental {
            view.field(Name::Is("incremental"), span, Value::Flag(i));
        }
        view.close();
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    use crate::drive::{self, Tree};
    use fictionet_core::Piece;
    use std::vec::Vec;
    fn span(bytes: &[u8]) -> Span {
        Span {
            start: 0,
            end: bytes.len(),
        }
    }
    fn read<P: Parse>(mut parser: P, wire: &[u8], cut: usize) -> Result<Option<P::Out>, P::Error> {
        let mut found = None;
        for bytes in [
            wire.get(..cut).map_or(&[][..], |bytes| bytes),
            wire.get(cut..).map_or(&[][..], |bytes| bytes),
        ] {
            let mut piece = Piece::new(bytes);
            parser.step(Time(7), &mut piece);
            if let Some(output) = parser.next() {
                found = Some(output?.found());
            }
            if found.is_some() {
                let left = piece.len();
                assert!(parser.step(Time(7), &mut piece).is_none());
                assert!(piece.len() == left);
                assert!(parser.next().is_none());
            }
        }
        parser.end()?;
        if let Some(output) = parser.next() {
            found = Some(output?.found());
        }
        Ok(found)
    }
    fn check<'wire, L: Layout<'wire>>(
        value: L::Value,
        bytes: &'wire [u8],
    ) -> Result<Vec<u8>, L::Error>
    where
        L::Value: PartialEq + core::fmt::Debug,
        L::Error: From<Flaw>,
        <L::Parser as Parse>::Error: Into<L::Error>,
    {
        let wire = drive::emit_in(L::emitter(&value, bytes)?, 3);
        assert!(wire.len() == L::size(&value));
        let mut first = None;
        for cut in 0..=wire.len() {
            let found = read(L::parser(), &wire, cut)
                .map_err(|error| Into::into(error))?
                .ok_or(Flaw::Short)?;
            if let Some(expected) = &first {
                assert!(&found == expected);
            } else {
                first = Some(found);
            }
        }
        let mut view = Tree::default();
        L::show(&value, Name::Is("message"), 0, bytes, &mut view);
        view.closed();
        if let Some(found) = first {
            let mut view = Tree::default();
            L::parser().show(
                &found,
                Place {
                    at: span(&wire),
                    input: &wire,
                    fed: 0,
                },
                &mut view,
            );
            view.closed();
        }
        Ok(wire)
    }
    fn integer(value: u64) -> VarInt {
        VarInt { value, width: 8 }
    }
    fn frame(kind: u64, payload: Payload) -> Frame {
        Frame {
            header: FrameHeader {
                kind: integer(kind),
                length: integer(payload.size() as u64),
            },
            payload,
        }
    }
    fn raw_frame(kind: u64, bytes: &[u8]) -> Result<Vec<u8>, Error> {
        let mut wire = drive::emit_in(VarInt::emitter(&integer(kind), &[])?, 3);
        wire.extend(drive::emit_in(
            VarInt::emitter(&integer(bytes.len() as u64), &[])?,
            3,
        ));
        wire.extend_from_slice(bytes);
        Ok(wire)
    }
    fn priority(bytes: &[u8]) -> Result<Priority, Error> {
        read(Priority::parser(), bytes, bytes.len() / 2)?.ok_or(Error::Priority)
    }
    #[test]
    fn opaque_frames_preserve_payload_spans_and_unknown_kinds() -> Result<(), Error> {
        let bytes = b"fields and payload";
        for kind in [0, 1, 33, MAX_VARINT] {
            let payload = match kind {
                0 => Payload::Data(span(bytes)),
                1 => Payload::Headers(span(bytes)),
                _ => Payload::Unknown(span(bytes)),
            };
            let value = frame(kind, payload);
            let wire = check::<Frame>(value, bytes)?;
            let found = read(Frame::parser(), &wire, 3)?.ok_or(Flaw::Short)?;
            let payload = match found.payload {
                Payload::Data(s) | Payload::Headers(s) | Payload::Unknown(s) => s,
                _ => return Err(Error::Kind),
            };
            assert!(payload.of(&wire) == Some(&bytes[..]));
            assert!(found.header == value.header);
        }
        let mut wire = Vec::new();
        for kind in [0, 1, 33] {
            wire.extend(raw_frame(kind, bytes)?);
        }
        let outputs = drive::same_however_cut(Frame::parser, &wire)?;
        assert!(outputs.len() == 3);
        Ok(())
    }
    #[test]
    fn identifier_frames_cover_one_integer_of_any_width() -> Result<(), Error> {
        for kind in [3, 7, 13] {
            for width in [1, 2, 4, 8] {
                let id = VarInt { value: 17, width };
                let payload = match kind {
                    3 => Payload::CancelPush(id),
                    7 => Payload::Goaway(id),
                    _ => Payload::MaxPushId(id),
                };
                let wire = check::<Frame>(frame(kind, payload), &[])?;
                let found = read(Frame::parser(), &wire, 2)?.ok_or(Flaw::Short)?;
                assert!(found.payload == payload);
                let mut two = drive::emit_in(VarInt::emitter(&id, &[])?, 1);
                two.push(0);
                assert!(read(Frame::parser(), &raw_frame(kind, &two)?, 1).is_err());
            }
        }
        for kind in [3, 5, 7, 13, 0x0f0700, 0x0f0701] {
            assert!(read(Frame::parser(), &raw_frame(kind, &[])?, 1).is_err());
        }
        Ok(())
    }
    #[test]
    fn settings_are_complete_unique_pairs_with_protocol_constraints() -> Result<(), Error> {
        let mut bytes = Vec::new();
        for (id, value) in [(1, 128), (6, 65536), (7, 10), (8, 1), (33, 0)] {
            bytes.extend(drive::emit_in(
                Setting::emitter(
                    &Setting {
                        id: integer(id),
                        value: integer(value),
                    },
                    &[],
                )?,
                1,
            ));
        }
        let value = Settings {
            entries: List::new(span(&bytes), 5),
        };
        let wire = check::<Settings>(value, &bytes)?;
        let found = read(Settings::parser(), &wire, 1)?.ok_or(Flaw::Short)?;
        assert!(found.entries.count == value.entries.count);
        check::<Frame>(frame(4, Payload::Settings(value)), &bytes)?;
        for id in 2..=5 {
            assert!(
                Setting::emitter(
                    &Setting {
                        id: integer(id),
                        value: integer(0)
                    },
                    &[]
                )
                .is_err()
            );
        }
        for value in 0..=2 {
            assert!(
                Setting::emitter(
                    &Setting {
                        id: integer(8),
                        value: integer(value)
                    },
                    &[]
                )
                .is_ok()
                    == (value <= 1)
            );
        }
        for width in [1, 2, 4, 8] {
            let mut duplicate = bytes.clone();
            duplicate.extend(drive::emit_in(
                Setting::emitter(
                    &Setting {
                        id: VarInt { value: 1, width },
                        value: integer(99),
                    },
                    &[],
                )?,
                2,
            ));
            assert!(read(Settings::parser(), &duplicate, 1).is_err());
        }
        assert!(read(Settings::parser(), &[1], 0).is_err());
        let mut too_many = Vec::new();
        for id in 32..32usize.saturating_add(MAX_SETTINGS).saturating_add(1) {
            too_many.extend(drive::emit_in(
                Setting::emitter(
                    &Setting {
                        id: integer(id as u64),
                        value: integer(0),
                    },
                    &[],
                )?,
                2,
            ));
        }
        assert!(read(Settings::parser(), &too_many, 3).is_err());
        Ok(())
    }
    #[test]
    fn stream_prefixes_leave_the_following_bytes_unread() -> Result<(), Flaw> {
        for kind in [0, 1, 2, 3, 33, MAX_VARINT] {
            let value = StreamHeader {
                kind: integer(kind),
                push_id: if kind == 1 { Some(integer(17)) } else { None },
            };
            let wire = check::<StreamHeader>(value, &[])?;
            assert!(read(StreamHeader::parser(), &wire, 3)? == Some(value));
            let mut joined = wire.clone();
            joined.extend_from_slice(b"stream");
            let mut piece = Piece::new(joined);
            let mut reader = StreamHeader::parser();
            reader.step(Time(1), &mut piece);
            assert!(reader.next().transpose()?.map(Fed::found) == Some(value));
            assert!(piece.as_ref() == b"stream");
        }
        Ok(())
    }
    #[test]
    fn push_promises_and_priority_updates_separate_identifiers_and_text() -> Result<(), Error> {
        let bytes = b"u=3, i";
        for kind in [5, 0x0f0700, 0x0f0701] {
            let id = integer(4);
            let payload = match kind {
                5 => Payload::PushPromise(PushPromise {
                    push_id: id,
                    field_section: span(bytes),
                }),
                0x0f0700 => Payload::PriorityUpdateRequest(PriorityUpdate {
                    element: id,
                    value: span(bytes),
                }),
                _ => Payload::PriorityUpdatePush(PriorityUpdate {
                    element: id,
                    value: span(bytes),
                }),
            };
            let wire = check::<Frame>(frame(kind, payload), bytes)?;
            let found = read(Frame::parser(), &wire, 1)?.ok_or(Flaw::Short)?;
            let (found_id, body) = match found.payload {
                Payload::PushPromise(p) => (p.push_id, p.field_section),
                Payload::PriorityUpdateRequest(p) | Payload::PriorityUpdatePush(p) => {
                    (p.element, p.value)
                }
                _ => return Err(Error::Kind),
            };
            assert!(found_id == id && body.of(&wire) == Some(&bytes[..]));
        }
        for id in [1, 2, 3, 5] {
            let value = frame(
                0x0f0700,
                Payload::PriorityUpdateRequest(PriorityUpdate {
                    element: integer(id),
                    value: Span::EMPTY,
                }),
            );
            assert!(Frame::emitter(&value, &[]).is_err());
        }
        for bytes in [&[0x7f][..], &[0x80][..], &[b'\n'][..]] {
            let mut body = drive::emit_in(VarInt::emitter(&integer(0), &[])?, 1);
            body.extend_from_slice(bytes);
            assert!(read(Frame::parser(), &raw_frame(0x0f0701, &body)?, 1).is_err());
        }
        Ok(())
    }
    #[test]
    fn frame_kinds_sizes_variants_and_truncation_are_checked() -> Result<(), Error> {
        for kind in [2, 6, 8, 9] {
            assert!(
                FrameHeader::emitter(
                    &FrameHeader {
                        kind: integer(kind),
                        length: integer(0)
                    },
                    &[]
                )
                .is_err()
            );
        }
        // RFC 9114 7.1: the length is any variable-length integer; only a
        // payload of one integer is one to eight octets.
        for kind in [0, 1, 5, 33, 4, 0x0f0700, 0x0f0701] {
            for length in [0, (1 << 20) + 1, MAX_VARINT] {
                let header = FrameHeader {
                    kind: integer(kind),
                    length: integer(length),
                };
                let wire = drive::emit_in(FrameHeader::emitter(&header, &[])?, 3);
                assert_eq!(
                    read(FrameHeader::parser(), &wire, 1)?,
                    Some(header),
                    "{kind} {length}"
                );
            }
        }
        for kind in [3, 7, 0x0d] {
            for length in [0, 9, MAX_VARINT] {
                let header = FrameHeader {
                    kind: integer(kind),
                    length: integer(length),
                };
                assert!(FrameHeader::emitter(&header, &[]).is_err());
            }
        }
        let value = frame(0, Payload::Headers(Span::EMPTY));
        assert!(Frame::emitter(&value, &[]).is_err());
        let value = Frame {
            header: FrameHeader {
                kind: integer(0),
                length: integer(1),
            },
            payload: Payload::Data(Span::EMPTY),
        };
        assert!(Frame::emitter(&value, &[]).is_err());
        let wire = raw_frame(0, b"body")?;
        for end in 1..wire.len() {
            assert!(read(Frame::parser(), wire.get(..end).ok_or(Flaw::Span)?, 0).is_err());
        }
        for bad in [
            Span { start: 1, end: 0 },
            Span {
                start: 0,
                end: usize::MAX,
            },
        ] {
            assert!(Frame::emitter(&frame(0, Payload::Data(bad)), &[]).is_err());
            assert!(
                Settings::emitter(
                    &Settings {
                        entries: List::new(bad, 0)
                    },
                    &[]
                )
                .is_err()
            );
        }
        Ok(())
    }
    #[test]
    fn priority_members_preserve_semantics_and_agree_with_independent_decoding() -> Result<(), Error>
    {
        for urgency in [None, Some(0), Some(3), Some(7)] {
            for incremental in [None, Some(false), Some(true)] {
                let value = Priority {
                    urgency,
                    incremental,
                };
                let wire = check::<Priority>(value, &[])?;
                assert!(priority(&wire)? == value);
                let other =
                    quiche::h3::Priority::try_from(wire.as_slice()).map_err(|_| Error::Priority)?;
                let default_urgency = match urgency {
                    Some(u) => u,
                    None => 3,
                };
                let default_incremental = matches!(incremental, Some(true));
                assert!(other == quiche::h3::Priority::new(default_urgency, default_incremental));
            }
        }
        assert!(
            Priority::emitter(
                &Priority {
                    urgency: Some(8),
                    incremental: None
                },
                &[]
            )
            .is_err()
        );
        for source in [
            &b"x=123"[..],
            b"u=8",
            b"u=-1",
            b"u=1.0",
            b"u=?1",
            b"u=()",
            b"i=0",
            b"i=token",
            b"i=\"text\"",
            b"u=3, u=8",
            b"i, i=7",
        ] {
            let found = priority(source)?;
            assert!(found.urgency.is_none() && found.incremental.is_none());
        }
        let first = Priority {
            urgency: Some(1),
            incremental: Some(true),
        };
        for source in [
            &b"u=7, i=?0, u=1, i"[..],
            b"u=1;x=99;i=?0, i;u=7",
            b"x=(1;a=?1 \"a\\\"b\";b=token 2.5 :YQ:);p, u=1, i",
        ] {
            for cut in 0..=source.len() {
                assert!(read(Priority::parser(), source, cut)? == Some(first));
            }
        }
        Ok(())
    }
    #[test]
    fn http3_priority_dictionary_keys_separators_and_parameters_follow_the_grammar() {
        for source in [
            &b"U=1"[..],
            b"1x=1",
            b"u =1",
            b"u= 1",
            b",u=1",
            b"u=1,",
            b"u=1 i",
            b"i ;p",
            b"i;",
            b"i; p=",
            b"x=(1,2)",
            b"x=(1\t2)",
            b"x=((1))",
            b"\ti",
        ] {
            assert!(priority(source).is_err(), "accepted {source:?}");
        }
        for source in [
            &b" *a_b.c-1=token"[..],
            b"i; p=?1",
            b"i\t,\tu=1\t",
            b"x=( 1;p=3 2; i )",
            b"x=( )",
        ] {
            assert!(priority(source).is_ok(), "refused {source:?}");
        }
    }

    #[test]
    fn http3_priority_numbers_have_bounded_digits_and_nonempty_fractions() {
        for source in [
            &b"x=999999999999999"[..],
            b"x=-999999999999999",
            b"x=999999999999.999",
            b"u=-0",
        ] {
            assert!(priority(source).is_ok());
        }
        for source in [
            &b"x=1000000000000000"[..],
            b"x=-1000000000000000",
            b"x=1000000000000.1",
            b"x=1.",
            b"x=1.0000",
            b"x=-",
            b"x=+1",
        ] {
            assert!(priority(source).is_err());
        }
    }

    #[test]
    fn http3_priority_strings_tokens_booleans_and_binary_values_follow_the_grammar() {
        for source in [
            &b"x=\"escaped \\\\ and \\\"\""[..],
            b"x=*token:/",
            b"x=?0",
            b"x=:YQ==:",
            b"x=:YQ:",
            b"x=:YWI=:",
            b"x=::",
        ] {
            assert!(priority(source).is_ok(), "refused {source:?}");
        }
        for source in [
            &b"x=\"unterminated"[..],
            b"x=\"bad\\x\"",
            b"x=\"\x7f\"",
            b"x=/token",
            b"x=?2",
            b"x=?01",
            b"x=:Y:",
            b"x=:YQ===:",
            b"x=:Y=Q:",
            b"x=:YWJj=:",
            b"x=:YQ",
        ] {
            assert!(priority(source).is_err(), "accepted {source:?}");
        }
    }

    #[test]
    fn http3_priority_resource_limits_apply_to_bytes_members_and_items() {
        let source = vec![b' '; MAX_PRIORITY_BYTES];
        assert!(priority(&source).is_ok());
        let source = vec![b' '; MAX_PRIORITY_BYTES + 1];
        assert!(priority(&source).is_err());
        let source = vec!["x"; MAX_PRIORITY_MEMBERS].join(",");
        assert!(priority(source.as_bytes()).is_ok());
        assert!(priority(format!("{source},x").as_bytes()).is_err());
        let source = format!("x=({})", vec!["1"; MAX_PRIORITY_ITEMS].join(" "));
        assert!(priority(source.as_bytes()).is_ok());
        let source = format!("x=({})", vec!["1"; MAX_PRIORITY_ITEMS + 1].join(" "));
        assert!(priority(source.as_bytes()).is_err());
    }

    /// RFC 9114 7.1 and 9: DATA and unknown frames longer than any local
    /// limit are read, in bounded pieces, to the exact payload length; the
    /// reader keeps no payload, only counts. SETTINGS and PRIORITY_UPDATE,
    /// which it reads into values, stop at its limits, refused at the
    /// header.
    #[test]
    fn long_frames_are_read_in_pieces_and_local_limits_are_the_reader_s() -> Result<(), Error> {
        let length = (1 << 20) + 5;
        let body: Vec<u8> = (0..length).map(|i| (i % 251) as u8).collect();
        for kind in [0, 33] {
            let mut wire = raw_frame(kind, &body)?;
            let frame_end = wire.len();
            wire.extend_from_slice(b"next frame");
            let mut parser = Frame::parser();
            let mut pieces = 0;
            let mut consumed = 0;
            let mut found = None;
            for chunk in wire.chunks(4096) {
                let mut piece = Piece::new(chunk);
                parser.step(Time(0), &mut piece);
                pieces += 1;
                consumed += chunk.len() - piece.len();
                if let Some(output) = parser.next() {
                    found = Some(output?.found());
                    break;
                }
            }
            // The frame ends at its length: the octets after it stay.
            assert_eq!(consumed, frame_end);
            let frame = found.ok_or(Flaw::Short)?;
            assert_eq!(frame.header.length.value, length as u64);
            let span = match frame.payload {
                Payload::Data(span) if kind == 0 => span,
                Payload::Unknown(span) if kind == 33 => span,
                _ => return Err(Error::Kind),
            };
            assert_eq!(span.of(&wire), Some(&body[..]));
            assert!(pieces > 256, "read in {pieces} pieces");
        }
        let over = |kind: u64, length: usize| -> Result<Result<Option<Frame>, Error>, Error> {
            let mut wire = drive::emit_in(VarInt::emitter(&integer(kind), &[])?, 3);
            wire.extend(drive::emit_in(
                VarInt::emitter(&integer(length as u64), &[])?,
                3,
            ));
            Ok(read(Frame::parser(), &wire, 1))
        };
        assert_eq!(over(4, MAX_SETTINGS_BYTES + 1)?, Err(Error::Limit));
        for kind in [0x0f0700, 0x0f0701] {
            assert_eq!(over(kind, MAX_PRIORITY_BYTES + 9)?, Err(Error::Limit));
        }
        Ok(())
    }
}
