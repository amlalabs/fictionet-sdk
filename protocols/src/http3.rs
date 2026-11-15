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
use fictionet_codec::parse::{Seq, Span, rest};
use fictionet_codec::view::{Name, Place, Show, Value, View};
use fictionet_codec::{Emit, Fed, Flaw, Parse, layout};

use crate::quic::{Integer, PutInteger, VarInt};

pub const MAX_VARINT: u64 = crate::quic::MAX_VARINT;
pub const MAX_FRAME_PAYLOAD: usize = 1 << 20;
pub const MAX_FRAME_HEADER: usize = 16;
pub const MAX_FRAME: usize = MAX_FRAME_HEADER + MAX_FRAME_PAYLOAD;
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

fn allowed_length(kind: u64, length: u64) -> bool {
    let limit = match kind {
        4 => MAX_SETTINGS_BYTES,
        0x0f0700 | 0x0f0701 => MAX_PRIORITY_BYTES + 8,
        _ => MAX_FRAME_PAYLOAD,
    };
    length <= limit as u64 && (!matches!(kind, 3 | 7 | 0x0d) || (1..=8).contains(&length))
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
    entry: <Setting as Layout>::Parser,
    ids: [u64; MAX_SETTINGS],
    count: usize,
    used: usize,
    boundary: usize,
    done: bool,
}

impl Parse for ReadSettings {
    type Out<'a> = Settings;
    type Error = Error;

    fn feed(&mut self, input: &[u8]) -> Result<(usize, Fed<Settings>), Error> {
        if self.done {
            return Ok((0, Fed::Nothing));
        }
        let mut used = 0usize;
        while used < input.len() {
            let (n, fed) = self.entry.feed(rest(input, used))?;
            used = used.checked_add(n).ok_or(Error::Limit)?;
            self.used = self.used.checked_add(n).ok_or(Error::Limit)?;
            if self.used > MAX_SETTINGS_BYTES {
                return Err(Error::Limit);
            }
            let Fed::Last(entry) = fed else {
                break;
            };
            let earlier = self.ids.get(..self.count).ok_or(Error::Limit)?;
            if earlier.contains(&entry.id.value) {
                return Err(Error::DuplicateSetting(entry.id.value));
            }
            *self.ids.get_mut(self.count).ok_or(Error::Limit)? = entry.id.value;
            self.count = self.count.checked_add(1).ok_or(Error::Limit)?;
            self.boundary = self.used;
            self.entry.reset();
        }
        Ok((used, Fed::Nothing))
    }

    fn end(&mut self) -> Result<Option<Settings>, Error> {
        if self.done {
            return Ok(None);
        }
        if self.used != self.boundary {
            return Err(Flaw::Cut.into());
        }
        self.done = true;
        Ok(Some(Settings {
            entries: List::new(span_at(0, self.used), self.count),
        }))
    }

    fn reset(&mut self) {
        self.entry.reset();
        self.count = 0;
        self.used = 0;
        self.boundary = 0;
        self.done = false;
    }
}

impl Show for ReadSettings {
    fn show<V: View>(&self, found: &Settings, place: Place<'_>, view: &mut V) {
        fictionet_codec::view::laid_out::<Settings, V>(found, Name::Is("settings"), place, view);
    }
}

impl Layout for Settings {
    type Value = Self;
    type Error = Error;
    type Parser = ReadSettings;
    type Emitter<'a> = PutBytes<'a>;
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
        }
    }

    fn emitter<'a>(value: &Self, bytes: &'a [u8]) -> Result<PutBytes<'a>, Error> {
        let entries = value.entries.span.of(bytes).ok_or(Flaw::Span)?;
        let mut parser = Self::parser();
        parser.feed(entries)?;
        let found = parser.end()?.ok_or(Flaw::Short)?;
        if found.entries.count != value.entries.count {
            return Err(Error::Length);
        }
        Ok(PutBytes::new(entries))
    }

    fn size(value: &Self) -> usize {
        value.entries.span.len()
    }

    fn shifted(value: Self, by: usize) -> Result<Self, Flaw> {
        Ok(Self {
            entries: ListOf::<Setting>::shifted(value.entries, by)?,
        })
    }

    fn show<V: View>(value: &Self, name: Name, at: usize, bytes: &[u8], view: &mut V) {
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
    head: <FrameHeader as Layout>::Parser,
    header: FrameHeader,
    integer: Integer,
    id: VarInt,
    settings: ReadSettings,
    at: FrameAt,
    used: usize,
    body: usize,
    start: usize,
    left: usize,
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
                self.settings.end()?.ok_or(Flaw::Short)?,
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

impl Parse for ReadFrame {
    type Out<'a> = Frame;
    type Error = Error;

    fn feed(&mut self, input: &[u8]) -> Result<(usize, Fed<Frame>), Error> {
        if self.at == FrameAt::Done {
            return Ok((0, Fed::Nothing));
        }
        let mut used = 0usize;
        if self.at == FrameAt::Header {
            let (n, fed) = self.head.feed(input)?;
            used = n;
            self.used = self.used.checked_add(n).ok_or(Error::Limit)?;
            let Fed::Last(header) = fed else {
                return Ok((used, Fed::Nothing));
            };
            self.header = header;
            self.left = usize::try_from(header.length.value).map_err(|_| Error::Limit)?;
            self.body = self.used;
            self.start = self.used;
            self.at = match header.kind.value {
                3 | 5 | 7 | 0x0d | 0x0f0700 | 0x0f0701 => FrameAt::Id,
                4 => FrameAt::Settings,
                _ => FrameAt::Bytes,
            };
        }
        if self.at == FrameAt::Id {
            let window = rest(input, used);
            let window = window
                .get(..window.len().min(self.left))
                .ok_or(Error::Length)?;
            let (n, fed) = self.integer.feed(window)?;
            self.left = self.left.checked_sub(n).ok_or(Error::Length)?;
            self.used = self.used.checked_add(n).ok_or(Error::Limit)?;
            used = used.checked_add(n).ok_or(Error::Limit)?;
            if let Fed::Last(id) = fed {
                self.id = id;
                self.start = self.used;
                if matches!(self.header.kind.value, 3 | 7 | 0x0d) && self.left != 0 {
                    return Err(Error::Length);
                }
                if self.header.kind.value == 0x0f0700 && !id.value.is_multiple_of(4) {
                    return Err(Error::Id);
                }
                self.at = FrameAt::Bytes;
            } else if self.left == 0 {
                return Err(Error::Length);
            } else {
                return Ok((used, Fed::Nothing));
            }
        }
        let window = rest(input, used);
        let window = window
            .get(..window.len().min(self.left))
            .ok_or(Error::Length)?;
        if self.at == FrameAt::Settings {
            self.settings.feed(window)?;
        }
        if matches!(self.header.kind.value, 0x0f0700 | 0x0f0701) {
            if self
                .header
                .length
                .value
                .saturating_sub(u64::from(self.id.width))
                > MAX_PRIORITY_BYTES as u64
            {
                return Err(Error::Limit);
            }
            if window.iter().any(|b| !matches!(b, b'\t' | 0x20..=0x7e)) {
                return Err(Error::Priority);
            }
        }
        self.left = self.left.checked_sub(window.len()).ok_or(Error::Length)?;
        self.used = self.used.checked_add(window.len()).ok_or(Error::Limit)?;
        used = used.checked_add(window.len()).ok_or(Error::Limit)?;
        if self.left == 0 {
            return Ok((used, Fed::Last(self.finish()?)));
        }
        Ok((used, Fed::Nothing))
    }

    fn end(&mut self) -> Result<Option<Frame>, Error> {
        if self.at == FrameAt::Done || self.used == 0 {
            Ok(None)
        } else {
            Err(Flaw::Cut.into())
        }
    }

    fn reset(&mut self) {
        self.head.reset();
        self.integer.reset();
        self.settings.reset();
        self.at = FrameAt::Header;
        self.used = 0;
    }
}

impl Show for ReadFrame {
    fn show<V: View>(&self, found: &Frame, place: Place<'_>, view: &mut V) {
        fictionet_codec::view::laid_out::<Frame, V>(found, Name::Is("frame"), place, view);
    }
}

pub enum PutPayload<'a> {
    Bytes(PutBytes<'a>),
    Id(PutInteger),
    PushPromise(<PushPromise as Layout>::Emitter<'a>),
    PriorityUpdate(<PriorityUpdate as Layout>::Emitter<'a>),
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

impl Layout for Frame {
    type Value = Self;
    type Error = Error;
    type Parser = ReadFrame;
    type Emitter<'a> = Seq<<FrameHeader as Layout>::Emitter<'a>, PutPayload<'a>>;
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
            at: FrameAt::Header,
            used: 0,
            body: 0,
            start: 0,
            left: 0,
        }
    }

    fn emitter<'a>(value: &Self, bytes: &'a [u8]) -> Result<Self::Emitter<'a>, Error> {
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
                if text.len() > MAX_PRIORITY_BYTES
                    || text.iter().any(|b| !matches!(b, b'\t' | 0x20..=0x7e))
                {
                    return Err(Error::Priority);
                }
                PutPayload::PriorityUpdate(PriorityUpdate::emitter(p, bytes)?)
            }
        };
        Ok(Seq::new(header, payload))
    }

    fn size(value: &Self) -> usize {
        FrameHeader::size(&value.header).saturating_add(value.payload.size())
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
        view.open(name, span_at(at, Self::size(value)));
        FrameHeader::show(&value.header, Name::Is("header"), at, bytes, view);
        let at = at.saturating_add(FrameHeader::size(&value.header));
        match &value.payload {
            Payload::Data(s) | Payload::Headers(s) | Payload::Unknown(s) => view.field(
                Name::Is("payload"),
                span_at(at, s.len()),
                s.of(bytes).map_or(Value::Missing, Value::Bytes),
            ),
            Payload::CancelPush(n) | Payload::Goaway(n) | Payload::MaxPushId(n) => {
                VarInt::show(n, Name::Is("id"), at, bytes, view)
            }
            Payload::Settings(s) => Settings::show(s, Name::Is("settings"), at, bytes, view),
            Payload::PushPromise(p) => PushPromise::show(p, Name::Is("promise"), at, bytes, view),
            Payload::PriorityUpdateRequest(p) | Payload::PriorityUpdatePush(p) => {
                PriorityUpdate::show(p, Name::Is("priority update"), at, bytes, view)
            }
        }
        view.close();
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
}

impl Parse for ReadStreamHeader {
    type Out<'a> = StreamHeader;
    type Error = Flaw;

    fn feed(&mut self, input: &[u8]) -> Result<(usize, Fed<StreamHeader>), Flaw> {
        if self.done {
            return Ok((0, Fed::Nothing));
        }
        let (mut used, fed) = self.integer.feed(input)?;
        self.used = self.used.checked_add(used).ok_or(Flaw::Long)?;
        let Fed::Last(number) = fed else {
            return Ok((used, Fed::Nothing));
        };
        let value = if let Some(kind) = self.kind {
            StreamHeader {
                kind,
                push_id: Some(number),
            }
        } else if number.value == 1 {
            self.kind = Some(number);
            self.integer.reset();
            let (n, fed) = self.integer.feed(rest(input, used))?;
            used = used.checked_add(n).ok_or(Flaw::Long)?;
            self.used = self.used.checked_add(n).ok_or(Flaw::Long)?;
            let Fed::Last(push_id) = fed else {
                return Ok((used, Fed::Nothing));
            };
            StreamHeader {
                kind: number,
                push_id: Some(push_id),
            }
        } else {
            StreamHeader {
                kind: number,
                push_id: None,
            }
        };
        self.done = true;
        Ok((used, Fed::Last(value)))
    }

    fn end(&mut self) -> Result<Option<StreamHeader>, Flaw> {
        if self.done || self.used == 0 {
            Ok(None)
        } else {
            Err(Flaw::Cut)
        }
    }

    fn reset(&mut self) {
        *self = Self::default();
    }
}

impl Show for ReadStreamHeader {
    fn show<V: View>(&self, found: &StreamHeader, place: Place<'_>, view: &mut V) {
        fictionet_codec::view::laid_out::<StreamHeader, V>(
            found,
            Name::Is("stream header"),
            place,
            view,
        );
    }
}

impl Layout for StreamHeader {
    type Value = Self;
    type Error = Flaw;
    type Parser = ReadStreamHeader;
    type Emitter<'a> = Seq<PutInteger, Each<core::option::IntoIter<PutInteger>>>;
    const EMPTY: Self = Self {
        kind: VarInt::EMPTY,
        push_id: None,
    };

    fn parser() -> ReadStreamHeader {
        ReadStreamHeader::default()
    }

    fn emitter<'a>(value: &Self, _: &'a [u8]) -> Result<Self::Emitter<'a>, Flaw> {
        if (value.kind.value == 1) != value.push_id.is_some() {
            return Err(Flaw::Size);
        }
        Ok(Seq::new(
            VarInt::emitter(&value.kind, &[])?,
            Each::new(
                value
                    .push_id
                    .map(|id| VarInt::emitter(&id, &[]))
                    .transpose()?
                    .into_iter(),
            ),
        ))
    }

    fn size(value: &Self) -> usize {
        VarInt::size(&value.kind).saturating_add(value.push_id.as_ref().map_or(0, VarInt::size))
    }

    fn shifted(value: Self, _: usize) -> Result<Self, Flaw> {
        Ok(value)
    }

    fn show<V: View>(value: &Self, name: Name, at: usize, bytes: &[u8], view: &mut V) {
        view.open(name, span_at(at, Self::size(value)));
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
    fn byte(&mut self, byte: u8) -> Result<(), Error> {
        loop {
            match self.at {
                DictAt::Start if byte == b' ' => {}
                DictAt::Start | DictAt::Comma => {
                    if matches!(self.at, DictAt::Comma) && matches!(byte, b' ' | b'\t') {
                        return Ok(());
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
                            continue;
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
                        continue;
                    }
                }
                DictAt::Boolean => match byte {
                    b'0' | b'1' => self.scalar(Scalar::Boolean(byte == b'1')),
                    _ => return Err(Error::Priority),
                },
                DictAt::Token => {
                    if !fictionet_codec::ascii::is_tchar(byte) && !matches!(byte, b':' | b'/') {
                        self.scalar(Scalar::Other);
                        continue;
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
                        continue;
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
            return Ok(());
        }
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

impl Parse for ReadPriority {
    type Out<'a> = Priority;
    type Error = Error;

    fn feed(&mut self, input: &[u8]) -> Result<(usize, Fed<Priority>), Error> {
        if matches!(self.at, DictAt::Done) {
            return Ok((0, Fed::Nothing));
        }
        for &byte in input {
            self.used = self.used.checked_add(1).ok_or(Error::Limit)?;
            if self.used > MAX_PRIORITY_BYTES {
                return Err(Error::Limit);
            }
            self.byte(byte)?;
        }
        Ok((input.len(), Fed::Nothing))
    }

    fn end(&mut self) -> Result<Option<Priority>, Error> {
        match self.at {
            DictAt::Done => return Ok(None),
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
        Ok(Some(self.value))
    }

    fn reset(&mut self) {
        *self = Priority::parser();
    }
}

impl Show for ReadPriority {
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
        let remaining = self.bytes.get(self.at..self.len).map_or(&[][..], |s| s);
        let (n, done) = PutBytes::new(remaining).emit(out);
        self.at = self.at.saturating_add(n);
        (n, done)
    }
}

impl Layout for Priority {
    type Value = Self;
    type Error = Error;
    type Parser = ReadPriority;
    type Emitter<'a> = PutPriority;
    const EMPTY: Self = Self {
        urgency: None,
        incremental: None,
    };

    fn parser() -> ReadPriority {
        ReadPriority {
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
    use crate::drive::{self, Token, Tree};
    use core::fmt::Debug;
    use std::vec::Vec;

    fn integer(value: u64) -> VarInt {
        VarInt::new(value).unwrap()
    }
    fn span(bytes: &[u8]) -> Span {
        span_at(0, bytes.len())
    }

    fn shown<L: Layout>(value: &L::Value, bytes: &[u8]) -> Token {
        let mut tree = Tree::default();
        L::show(value, Name::Is("message"), 0, bytes, &mut tree);
        tree.closed();
        Token::Mark(format!("{:?}", tree.leaves))
    }

    fn check<L: Layout>(value: L::Value, source: &[u8]) -> Vec<u8>
    where
        L::Error: Debug,
        <L::Parser as Parse>::Error: Debug + PartialEq,
    {
        let bytes = drive::emit_in(L::emitter(&value, source).unwrap(), 4096);
        assert_eq!(
            L::emitter(&value, source).unwrap().emit(&mut []),
            (0, bytes.is_empty())
        );
        for room in [1, 2, 7, 4096] {
            assert_eq!(
                drive::emit_in(L::emitter(&value, source).unwrap(), room),
                bytes
            );
        }
        assert_eq!(bytes.len(), L::size(&value));
        let found = drive::same_however_cut(L::parser, &bytes, |_, _, found, _, tokens| {
            tokens.push(shown::<L>(&found, &bytes));
        })
        .unwrap();
        assert_eq!(found, vec![shown::<L>(&value, source)]);
        bytes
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

    fn raw_frame(kind: u64, payload: &[u8]) -> Vec<u8> {
        let mut header = [0; 16];
        let mut out = octets::OctetsMut::with_slice(&mut header);
        out.put_varint(kind).unwrap();
        out.put_varint(payload.len() as u64).unwrap();
        let n = out.off();
        let mut wire = header[..n].to_vec();
        wire.extend_from_slice(payload);
        wire
    }

    fn setting_bytes(entries: &[(u64, u64)]) -> Vec<u8> {
        let mut bytes = Vec::new();
        for &(id, value) in entries {
            let mut buffer = [0; 16];
            let mut out = octets::OctetsMut::with_slice(&mut buffer);
            out.put_varint(id).unwrap();
            out.put_varint(value).unwrap();
            let n = out.off();
            bytes.extend_from_slice(&buffer[..n]);
        }
        bytes
    }

    fn agrees(value: Frame, source: &[u8], wire: &[u8]) {
        use quiche::h3::frame::Frame as Other;
        let mut input = octets::Octets::with_slice(wire);
        let kind = input.get_varint().unwrap();
        let length = input.get_varint().unwrap();
        assert_eq!(kind, value.header.kind.value);
        assert_eq!(length as usize, input.cap());
        let payload = input.get_bytes(length as usize).unwrap();
        let other = Other::from_bytes(kind, length, payload.as_ref()).unwrap();
        match (value.payload, other) {
            (Payload::Data(s), Other::Data { payload }) => {
                assert_eq!(s.of(source).unwrap(), payload)
            }
            (Payload::Headers(s), Other::Headers { header_block }) => {
                assert_eq!(s.of(source).unwrap(), header_block)
            }
            (Payload::CancelPush(id), Other::CancelPush { push_id })
            | (Payload::MaxPushId(id), Other::MaxPushId { push_id }) => {
                assert_eq!(id.value, push_id)
            }
            (Payload::Goaway(id), Other::GoAway { id: found }) => assert_eq!(id.value, found),
            (
                Payload::Settings(s),
                Other::Settings {
                    raw: Some(entries), ..
                },
            ) => {
                let ours: Vec<_> = s
                    .entries
                    .items(source)
                    .map(|s| (s.id.value, s.value.value))
                    .collect();
                assert_eq!(s.entries.count, entries.len());
                assert_eq!(ours, entries);
            }
            (
                Payload::PushPromise(p),
                Other::PushPromise {
                    push_id,
                    header_block,
                },
            ) => {
                assert_eq!(p.push_id.value, push_id);
                assert_eq!(p.field_section.of(source).unwrap(), header_block);
            }
            (
                Payload::PriorityUpdateRequest(p),
                Other::PriorityUpdateRequest {
                    prioritized_element_id,
                    priority_field_value,
                },
            )
            | (
                Payload::PriorityUpdatePush(p),
                Other::PriorityUpdatePush {
                    prioritized_element_id,
                    priority_field_value,
                },
            ) => {
                assert_eq!(p.element.value, prioritized_element_id);
                assert_eq!(p.value.of(source).unwrap(), priority_field_value);
            }
            (Payload::Unknown(s), Other::Unknown { raw_type, payload }) => {
                assert_eq!(kind, raw_type);
                assert_eq!(s.of(source).unwrap(), payload);
            }
            _ => panic!("independent frame variants disagree"),
        }
    }

    fn check_frame(value: Frame, source: &[u8]) -> Vec<u8> {
        let wire = check::<Frame>(value, source);
        agrees(value, source, &wire);
        let mut view = Tree::default();
        assert_eq!(
            fictionet_codec::view::read(&mut Frame::parser(), &wire, 0, &mut view).unwrap(),
            wire.len()
        );
        view.covers(span(&wire));
        let mut direct = Tree::default();
        Frame::show(&value, Name::Is("frame"), 0, source, &mut direct);
        assert_eq!(view.leaves, direct.leaves);
        let mut coalesced = wire.clone();
        coalesced.extend_from_slice(&wire);
        assert_eq!(Frame::parser().feed(&coalesced).unwrap().0, wire.len());
        for cut in 1..wire.len() {
            let mut parser = Frame::parser();
            assert!(!parser.feed(&wire[..cut]).unwrap().1.is_last());
            assert!(parser.end().is_err());
        }
        wire
    }

    #[test]
    fn http3_opaque_frames_preserve_payloads_and_unknown_types() {
        for source in [&b""[..], &b"body"[..], &[0xa5; 80][..]] {
            for kind in [0, 1, 0x21, 0x40, MAX_VARINT] {
                let payload = match kind {
                    0 => Payload::Data(span(source)),
                    1 => Payload::Headers(span(source)),
                    _ => Payload::Unknown(span(source)),
                };
                check_frame(frame(kind, payload), source);
            }
        }
    }

    #[test]
    fn http3_identifier_frames_cover_exactly_one_integer_of_any_legal_width() {
        for number in [0, 63, 64, 16384, MAX_VARINT] {
            for width in [1, 2, 4, 8] {
                let id = VarInt {
                    value: number,
                    width,
                };
                if VarInt::emitter(&id, &[]).is_err() {
                    continue;
                }
                for (kind, payload) in [
                    (3, Payload::CancelPush(id)),
                    (7, Payload::Goaway(id)),
                    (0x0d, Payload::MaxPushId(id)),
                ] {
                    check_frame(frame(kind, payload), &[]);
                }
            }
        }
    }

    #[test]
    fn http3_frame_headers_accept_nonminimal_integer_widths() {
        for type_width in [1, 2, 4, 8] {
            for length_width in [1, 2, 4, 8] {
                let value = FrameHeader {
                    kind: VarInt {
                        value: 1,
                        width: type_width,
                    },
                    length: VarInt {
                        value: 3,
                        width: length_width,
                    },
                };
                check::<FrameHeader>(value, &[]);
                check_frame(
                    Frame {
                        header: value,
                        payload: Payload::Headers(span(b"abc")),
                    },
                    b"abc",
                );
            }
        }
    }

    #[test]
    fn http3_settings_counts_and_pairs_agree_with_an_independent_implementation() {
        for entries in [
            vec![],
            vec![(1, 0), (6, 1000), (7, 7), (8, 1)],
            vec![(0x21, MAX_VARINT), (0x40, 0)],
        ] {
            let source = setting_bytes(&entries);
            let settings = Settings {
                entries: List::new(span(&source), entries.len()),
            };
            check::<Settings>(settings, &source);
            let mut view = Tree::default();
            fictionet_codec::view::read(&mut Settings::parser(), &source, 0, &mut view).unwrap();
            view.covers(span(&source));
            let wire = check_frame(frame(4, Payload::Settings(settings)), &source);
            let (_, Fed::Last(found)) = Frame::parser().feed(&wire).unwrap() else {
                panic!()
            };
            let Payload::Settings(found) = found.payload else {
                panic!()
            };
            assert_eq!(found.entries.items(&wire).count(), entries.len());
            let mut wrong = settings;
            wrong.entries.count += 1;
            assert!(Settings::emitter(&wrong, &source).is_err());
            for &(id, value) in &entries {
                check::<Setting>(
                    Setting {
                        id: integer(id),
                        value: integer(value),
                    },
                    &[],
                );
            }
        }
    }

    #[test]
    fn http3_settings_identifiers_cannot_repeat_even_with_different_widths() {
        for id in [1, 6, 7, 8, 0x21, MAX_VARINT] {
            let mut source = check::<Setting>(
                Setting {
                    id: integer(id),
                    value: integer(0),
                },
                &[],
            );
            source.extend(check::<Setting>(
                Setting {
                    id: VarInt {
                        value: id,
                        width: 8,
                    },
                    value: integer(1),
                },
                &[],
            ));
            assert_eq!(
                Settings::parser().feed(&source),
                Err(Error::DuplicateSetting(id))
            );
            assert!(Frame::parser().feed(&raw_frame(4, &source)).is_err());
            assert!(
                Settings::emitter(
                    &Settings {
                        entries: List::new(span(&source), 2)
                    },
                    &source
                )
                .is_err()
            );
        }
    }

    #[test]
    fn http3_http2_settings_and_frame_types_are_refused() {
        for id in 2..=5 {
            let source = setting_bytes(&[(id, 0)]);
            assert_eq!(
                Setting::parser().feed(&source),
                Err(Error::Http2Setting(id))
            );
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
            assert!(Frame::parser().feed(&raw_frame(4, &source)).is_err());
        }
        for kind in [2, 6, 8, 9] {
            assert!(FrameHeader::parser().feed(&raw_frame(kind, &[])).is_err());
            assert!(Frame::parser().feed(&raw_frame(kind, &[])).is_err());
            assert!(Frame::emitter(&frame(kind, Payload::Unknown(Span::EMPTY)), &[]).is_err());
        }
    }

    #[test]
    fn http3_extended_connect_is_a_boolean_setting() {
        for value in [0, 1] {
            check::<Setting>(
                Setting {
                    id: integer(8),
                    value: integer(value),
                },
                &[],
            );
        }
        for value in [2, 7, MAX_VARINT] {
            let invalid = Setting {
                id: integer(8),
                value: integer(value),
            };
            assert!(Setting::emitter(&invalid, &[]).is_err());
            assert!(
                Setting::parser()
                    .feed(&setting_bytes(&[(8, value)]))
                    .is_err()
            );
        }
    }

    #[test]
    fn http3_settings_need_complete_pairs_and_respect_resource_limits() {
        let source = setting_bytes(&[(1, MAX_VARINT)]);
        for cut in 1..source.len() {
            let mut parser = Settings::parser();
            parser.feed(&source[..cut]).unwrap();
            assert!(parser.end().is_err());
            assert!(Frame::parser().feed(&raw_frame(4, &source[..cut])).is_err());
        }
        let entries: Vec<_> = (0..MAX_SETTINGS)
            .map(|i| (i as u64 + 100, i as u64))
            .collect();
        let mut source = setting_bytes(&entries);
        let settings = Settings {
            entries: List::new(span(&source), entries.len()),
        };
        check::<Settings>(settings, &source);
        source.extend(setting_bytes(&[(999, 0)]));
        assert!(Settings::parser().feed(&source).is_err());
    }

    #[test]
    fn http3_push_promises_separate_the_identifier_and_field_section() {
        for id in [0, 70, MAX_VARINT] {
            for source in [&b""[..], &b"compressed fields"[..]] {
                let promise = PushPromise {
                    push_id: integer(id),
                    field_section: span(source),
                };
                check::<PushPromise>(promise, source);
                check_frame(frame(5, Payload::PushPromise(promise)), source);
            }
        }
    }

    #[test]
    fn http3_priority_updates_distinguish_request_and_push_identifiers() {
        for id in [0, 4, 64, MAX_VARINT - 3] {
            for source in [&b""[..], &b"u=1, i"[..]] {
                let update = PriorityUpdate {
                    element: integer(id),
                    value: span(source),
                };
                check::<PriorityUpdate>(update, source);
                check_frame(
                    frame(0x0f0700, Payload::PriorityUpdateRequest(update)),
                    source,
                );
                check_frame(frame(0x0f0701, Payload::PriorityUpdatePush(update)), source);
            }
        }
        for id in [1, 2, 3, MAX_VARINT] {
            let update = PriorityUpdate {
                element: integer(id),
                value: Span::EMPTY,
            };
            check_frame(frame(0x0f0701, Payload::PriorityUpdatePush(update)), &[]);
            assert!(
                Frame::emitter(
                    &frame(0x0f0700, Payload::PriorityUpdateRequest(update)),
                    &[]
                )
                .is_err()
            );
            let payload = drive::emit_in(PriorityUpdate::emitter(&update, &[]).unwrap(), 7);
            assert!(
                Frame::parser()
                    .feed(&raw_frame(0x0f0700, &payload))
                    .is_err()
            );
        }
    }

    #[test]
    fn http3_priority_update_text_is_ascii_and_bounded() {
        for byte in 0..=255u8 {
            let source = [byte];
            let update = PriorityUpdate {
                element: integer(0),
                value: span(&source),
            };
            let value = frame(0x0f0701, Payload::PriorityUpdatePush(update));
            let allowed = matches!(byte, b'\t' | 0x20..=0x7e);
            assert_eq!(Frame::emitter(&value, &source).is_ok(), allowed);
            let mut payload = vec![0];
            payload.extend(source);
            assert_eq!(
                Frame::parser().feed(&raw_frame(0x0f0701, &payload)).is_ok(),
                allowed
            );
        }
        let source = vec![b' '; MAX_PRIORITY_BYTES + 1];
        let update = PriorityUpdate {
            element: integer(0),
            value: span(&source),
        };
        assert!(
            Frame::emitter(
                &frame(0x0f0701, Payload::PriorityUpdatePush(update)),
                &source
            )
            .is_err()
        );
        let mut payload = vec![0];
        payload.extend(source);
        assert!(
            Frame::parser()
                .feed(&raw_frame(0x0f0701, &payload))
                .is_err()
        );
    }

    #[test]
    fn http3_lengths_and_variants_must_describe_the_payload() {
        let source = b"body";
        let mut value = frame(0, Payload::Data(span(source)));
        value.header.length.value += 1;
        assert!(Frame::emitter(&value, source).is_err());
        for kind in [0, 1, 3, 4, 5, 7, 0x0d, 0x0f0700, 0x0f0701] {
            assert!(Frame::emitter(&frame(kind, Payload::Unknown(Span::EMPTY)), &[]).is_err());
        }
        for kind in [3, 7, 0x0d] {
            assert!(Frame::parser().feed(&raw_frame(kind, &[])).is_err());
            for width in [1, 2, 4, 8] {
                let mut payload = drive::emit_in(
                    VarInt::emitter(&VarInt { value: 1, width }, &[]).unwrap(),
                    7,
                );
                payload.push(0);
                assert!(Frame::parser().feed(&raw_frame(kind, &payload)).is_err());
            }
        }
        for kind in [3, 5, 7, 0x0d, 0x0f0700, 0x0f0701] {
            assert!(Frame::parser().feed(&raw_frame(kind, &[0xc0])).is_err());
        }
        let header = FrameHeader {
            kind: integer(0),
            length: integer(MAX_FRAME_PAYLOAD as u64 + 1),
        };
        assert!(FrameHeader::emitter(&header, &[]).is_err());
    }

    #[test]
    fn http3_stream_prefixes_leave_the_following_stream_bytes_unread() {
        for kind in [0, 1, 2, 3, 0x21, MAX_VARINT] {
            for width in [1, 2, 4, 8] {
                let number = VarInt { value: kind, width };
                if VarInt::emitter(&number, &[]).is_err() {
                    continue;
                }
                for push in [0, 70, MAX_VARINT] {
                    let value = StreamHeader {
                        kind: number,
                        push_id: if kind == 1 { Some(integer(push)) } else { None },
                    };
                    let mut wire = check::<StreamHeader>(value, &[]);
                    let mut other = octets::Octets::with_slice(&wire);
                    assert_eq!(other.get_varint().unwrap(), kind);
                    if kind == 1 {
                        assert_eq!(other.get_varint().unwrap(), push);
                    }
                    assert_eq!(other.cap(), 0);
                    let length = wire.len();
                    wire.extend_from_slice(b"stream data");
                    assert_eq!(
                        StreamHeader::parser().feed(&wire).unwrap(),
                        (length, Fed::Last(value))
                    );
                    let mut view = Tree::default();
                    fictionet_codec::view::read(&mut StreamHeader::parser(), &wire, 0, &mut view)
                        .unwrap();
                    view.covers(span_at(0, length));
                    for cut in 1..length {
                        let mut parser = StreamHeader::parser();
                        parser.feed(&wire[..cut]).unwrap();
                        assert!(parser.end().is_err());
                    }
                }
            }
        }
        for kind in [0, 1, 2, 3, MAX_VARINT] {
            let value = StreamHeader {
                kind: integer(kind),
                push_id: if kind == 1 { None } else { Some(integer(0)) },
            };
            assert!(StreamHeader::emitter(&value, &[]).is_err());
        }
    }

    fn priority(bytes: &[u8]) -> Result<Priority, Error> {
        let mut parser = Priority::parser();
        parser.feed(bytes)?;
        parser.end()?.ok_or(Error::Priority)
    }

    #[test]
    fn http3_priority_members_round_trip_and_agree_with_independent_decoding() {
        for urgency in [None, Some(0), Some(3), Some(7)] {
            for incremental in [None, Some(false), Some(true)] {
                let value = Priority {
                    urgency,
                    incremental,
                };
                let wire = check::<Priority>(value, &[]);
                assert_eq!(priority(&wire), Ok(value));
                let other = quiche::h3::Priority::try_from(wire.as_slice()).unwrap();
                assert_eq!(
                    other,
                    quiche::h3::Priority::new(urgency.unwrap_or(3), incremental.unwrap_or(false))
                );
                let mut view = Tree::default();
                fictionet_codec::view::read(&mut Priority::parser(), &wire, 0, &mut view).unwrap();
                let mut direct = Tree::default();
                Priority::show(&value, Name::Is("priority"), 0, &[], &mut direct);
                assert_eq!(view.leaves, direct.leaves);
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
    }

    #[test]
    fn http3_priority_ignores_unknown_parameters_wrong_types_and_out_of_range_values() {
        let empty = Priority::EMPTY;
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
            assert_eq!(priority(source), Ok(empty));
            drive::same_however_cut(Priority::parser, source, |_, _, value, _, tokens| {
                tokens.push(Token::Mark(format!("{value:?}")))
            })
            .unwrap();
        }
        let first = Priority {
            urgency: Some(1),
            incremental: Some(true),
        };
        assert_eq!(priority(b"u=7, i=?0, u=1, i"), Ok(first));
        assert_eq!(priority(b"u=1;x=99;i=?0, i;u=7"), Ok(first));
        let source = b"x=(1;a=?1 \"a\\\"b\";b=token 2.5 :YQ:);p, u=1, i";
        assert_eq!(priority(source), Ok(first));
        drive::same_however_cut(Priority::parser, source, |_, _, value, _, tokens| {
            tokens.push(Token::Mark(format!("{value:?}")))
        })
        .unwrap();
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

    #[test]
    fn http3_invalid_spans_widths_counts_and_overflow_are_errors() {
        for span in [
            Span { start: 1, end: 0 },
            Span {
                start: 0,
                end: usize::MAX,
            },
        ] {
            let mut invalid = frame(0, Payload::Data(Span::EMPTY));
            invalid.payload = Payload::Data(span);
            assert!(Frame::emitter(&invalid, &[]).is_err());
            assert!(
                Settings::emitter(
                    &Settings {
                        entries: List::new(span, 0)
                    },
                    &[]
                )
                .is_err()
            );
        }
        for width in [0, 3, 5, 255] {
            let header = StreamHeader {
                kind: VarInt { value: 0, width },
                push_id: None,
            };
            assert!(StreamHeader::emitter(&header, &[]).is_err());
            let mut value = frame(0, Payload::Data(Span::EMPTY));
            value.header.length.width = width;
            assert!(Frame::emitter(&value, &[]).is_err());
        }
        assert!(
            Frame::shifted(
                frame(0, Payload::Data(Span { start: 1, end: 2 })),
                usize::MAX
            )
            .is_err()
        );
        for n in [0, 1, 2, u64::MAX, MAX_VARINT + 1] {
            assert!(!is_reserved(n));
        }
        for n in [0, 1, 100, 999] {
            assert!(is_reserved(0x21 + 0x1f * n));
        }
    }
}
