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
use fictionet_codec::parse::{Seq, Span};
use fictionet_core::{FromIter, SM, Source, Time};
use fictionet_codec::view::{Name, Place, Value, View};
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


fn read_byte<P: Parse>(parser: &mut P, byte: u8) -> Result<Option<P::Out>, P::Error> {
 parser.step(Time(0), &mut FromIter(core::iter::once(byte)));
 parser.next().transpose().map(|found| found.map(Fed::found))
}

pub struct ReadSettings {
 entry:<Setting as Layout>::Parser, ids:[u64;MAX_SETTINGS], count:usize,
 used:usize,boundary:usize,done:bool,out:Option<Result<Fed<Settings>,Error>>,
}
impl ReadSettings {
 fn byte(&mut self,byte:u8)->Result<Option<Settings>,Error> {
 self.used=self.used.checked_add(1).filter(|n| *n<=MAX_SETTINGS_BYTES).ok_or(Error::Limit)?;
 if let Some(entry)=read_byte(&mut self.entry,byte)? {
  if self.ids.get(..self.count).ok_or(Error::Limit)?.contains(&entry.id.value) { return Err(Error::DuplicateSetting(entry.id.value)); }
  *self.ids.get_mut(self.count).ok_or(Error::Limit)?=entry.id.value;
  self.count=self.count.checked_add(1).ok_or(Error::Limit)?;
  self.boundary=self.used;self.entry.reset();
 }
 Ok(None)
 }
}

impl SM<u8> for ReadSettings {
 fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
  if self.done { return None; }
  let mut did = false;
  while let Some(byte) = inputs.next() {
   did = true;
   match self.byte(byte) {
    Ok(None) => {}
    Ok(Some(value)) => { self.done = true; self.out = Some(Ok(Fed::Last(value))); break; }
    Err(error) => { self.done = true; self.out = Some(Err(error)); break; }
   }
  }
  if did { Some(now) } else { None }
 }
}
impl Source<Result<Fed<Settings>, Error>> for ReadSettings {
 fn next(&mut self) -> Option<Result<Fed<Settings>, Error>> { self.out.take() }
}
impl Parse for ReadSettings {
 type Out=Settings;type Error=Error;
 fn end(&mut self)->Result<(),Error> {
 if self.done { return Ok(()); }
 if self.used!=self.boundary { return Err(Flaw::Cut.into()); }
 self.done=true;self.out=Some(Ok(Fed::Last(Settings { entries:List::new(span_at(0,self.used),self.count) })));Ok(())
 }
 fn reset(&mut self) { *self=Settings::parser(); }
 fn show<V:View>(&self,found:&Settings,place:Place<'_>,view:&mut V) {
 fictionet_codec::view::laid_out::<Settings,V>(found,Name::Is("settings"),place,view);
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
            out: None,
        }
    }

    fn emitter<'a>(value: &Self, bytes: &'a [u8]) -> Result<PutBytes<'a>, Error> {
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
 head:<FrameHeader as Layout>::Parser,header:FrameHeader,integer:Integer,id:VarInt,
 settings:ReadSettings,at:FrameAt,used:usize,body:usize,start:usize,left:usize,
 out:Option<Result<Fed<Frame>,Error>>,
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
                { self.settings.end()?; self.settings.next().ok_or(Flaw::Short)??.found() },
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


impl ReadFrame {
 fn byte(&mut self,byte:u8)->Result<Option<Frame>,Error> {
 self.used=self.used.checked_add(1).ok_or(Error::Limit)?;
 if self.at==FrameAt::Header {
  if let Some(header)=read_byte(&mut self.head,byte)? {
   self.header=header; self.left=usize::try_from(header.length.value).map_err(|_|Error::Limit)?;
   self.body=self.used; self.start=self.used;
   self.at=match header.kind.value { 3|5|7|0x0d|0x0f0700|0x0f0701=>FrameAt::Id,4=>FrameAt::Settings,_=>FrameAt::Bytes };
   if self.left==0 {
    if self.at==FrameAt::Id { return Err(Error::Length); }
    return self.finish().map(Some);
   }
  }
  return Ok(None);
 }
 self.left=self.left.checked_sub(1).ok_or(Error::Length)?;
 match self.at {
  FrameAt::Id=>{
   if let Some(id)=read_byte(&mut self.integer,byte)? {
    self.id=id;self.start=self.used;
    if matches!(self.header.kind.value,3|7|0x0d) && self.left!=0 { return Err(Error::Length); }
    if self.header.kind.value==0x0f0700 && !id.value.is_multiple_of(4) { return Err(Error::Id); }
    if matches!(self.header.kind.value,0x0f0700|0x0f0701) && self.left>MAX_PRIORITY_BYTES { return Err(Error::Limit); }
    self.at=FrameAt::Bytes;
   } else if self.left==0 { return Err(Error::Length); }
  }
  FrameAt::Settings=>{ read_byte(&mut self.settings,byte)?; }
  FrameAt::Bytes=>{
   if matches!(self.header.kind.value,0x0f0700|0x0f0701) && !matches!(byte,b'\t'|0x20..=0x7e) { return Err(Error::Priority); }
  }
  _=>return Err(Error::Length),
 }
 if self.left==0 { self.finish().map(Some) } else { Ok(None) }
 }
}

impl SM<u8> for ReadFrame {
 fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
  if self.at==FrameAt::Done { return None; }
  let mut did = false;
  while let Some(byte) = inputs.next() {
   did = true;
   match self.byte(byte) {
    Ok(None) => {}
    Ok(Some(value)) => { self.at=FrameAt::Done; self.out = Some(Ok(Fed::Last(value))); break; }
    Err(error) => { self.at=FrameAt::Done; self.out = Some(Err(error)); break; }
   }
  }
  if did { Some(now) } else { None }
 }
}
impl Source<Result<Fed<Frame>, Error>> for ReadFrame {
 fn next(&mut self) -> Option<Result<Fed<Frame>, Error>> { self.out.take() }
}
impl Parse for ReadFrame {
 type Out=Frame;type Error=Error;
 fn end(&mut self)->Result<(),Error> { if self.at==FrameAt::Done||self.used==0 { Ok(()) } else { Err(Flaw::Cut.into()) } }
 fn reset(&mut self) { *self=Frame::parser(); }
 fn show<V:View>(&self,found:&Frame,place:Place<'_>,view:&mut V) {
 fictionet_codec::view::laid_out::<Frame,V>(found,Name::Is("frame"),place,view);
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
            out: None,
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
 integer:Integer,kind:Option<VarInt>,used:usize,done:bool,out:Option<Result<Fed<StreamHeader>,Flaw>>,
}
impl ReadStreamHeader {
 fn byte(&mut self,byte:u8)->Result<Option<StreamHeader>,Flaw> {
 self.used=self.used.checked_add(1).ok_or(Flaw::Long)?;
 let Some(number)=read_byte(&mut self.integer,byte)? else { return Ok(None); };
 if let Some(kind)=self.kind { return Ok(Some(StreamHeader { kind,push_id:Some(number) })); }
 if number.value==1 { self.kind=Some(number);self.integer.reset();Ok(None) }
 else { Ok(Some(StreamHeader { kind:number,push_id:None })) }
 }
}

impl SM<u8> for ReadStreamHeader {
 fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
  if self.done { return None; }
  let mut did = false;
  while let Some(byte) = inputs.next() {
   did = true;
   match self.byte(byte) {
    Ok(None) => {}
    Ok(Some(value)) => { self.done = true; self.out = Some(Ok(Fed::Last(value))); break; }
    Err(error) => { self.done = true; self.out = Some(Err(error)); break; }
   }
  }
  if did { Some(now) } else { None }
 }
}
impl Source<Result<Fed<StreamHeader>, Flaw>> for ReadStreamHeader {
 fn next(&mut self) -> Option<Result<Fed<StreamHeader>, Flaw>> { self.out.take() }
}
impl Parse for ReadStreamHeader {
 type Out=StreamHeader;type Error=Flaw;
 fn end(&mut self)->Result<(),Flaw> { if self.done||self.used==0 { Ok(()) } else { Err(Flaw::Cut) } }
 fn reset(&mut self) { *self=Self::default(); }
 fn show<V:View>(&self,found:&StreamHeader,place:Place<'_>,view:&mut V) {
 fictionet_codec::view::laid_out::<StreamHeader,V>(found,Name::Is("stream header"),place,view);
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
    out:Option<Result<Fed<Priority>,Error>>,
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

impl SM<u8> for ReadPriority {
 fn step<I:Source<u8>>(&mut self,now:Time,inputs:&mut I)->Option<Time> {
 if matches!(self.at,DictAt::Done) { return None; }
 let mut did=false;
 while let Some(byte)=inputs.next() {
 did=true;
 let result=self.used.checked_add(1).filter(|used| *used<=MAX_PRIORITY_BYTES).ok_or(Error::Limit)
 .and_then(|used| { self.used=used;self.byte(byte) });
 if let Err(error)=result { self.at=DictAt::Done;self.out=Some(Err(error));break; }
 }
 if did { Some(now) } else { None }
 }
}
impl Source<Result<Fed<Priority>,Error>> for ReadPriority {
 fn next(&mut self)->Option<Result<Fed<Priority>,Error>> { self.out.take() }
}
impl Parse for ReadPriority {
 type Out=Priority;type Error=Error;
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
        self.out=Some(Ok(Fed::Last(self.value)));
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
            out:None,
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


