//! Identification and banner lines, cleartext packets, DISCONNECT, IGNORE,
//! UNIMPLEMENTED, DEBUG, SERVICE_REQUEST, SERVICE_ACCEPT, KEXINIT and NEWKEYS.
//! RFC 4253 sections 4 through 7, 10 and 11; its field encodings are the
//! SSH architecture data types referenced by that specification.
//!
//! Layout payload spans count from the outer message's first byte. Readers
//! retain no payload; the caller retains the input if it needs those bytes.
//! Packet padding and cookies are supplied by the caller, which is
//! responsible for randomness.
//! Packet framing here is for the initial unencrypted, uncompressed phase.

use fictionet_codec::emit::{PutArray, PutBytes, room};
use fictionet_codec::layout::{Layout, span_at};
use fictionet_codec::parse::Bytewise;
use fictionet_codec::parse::Span;
use fictionet_codec::view::{Name, Place, Value, View};
use fictionet_codec::{Emit, Fed, Flaw, Parse, layout};
use fictionet_core::Piece;
use fictionet_core::{SM, Source, Time};

pub mod authentication;
pub mod exchange;

pub const PORT: u16 = 22;
pub const MAX_VERSION_LINE: usize = 255;
pub const MAX_BANNER_LINE: usize = 1024;
pub const MAX_BANNER_LINES: usize = 1024;
pub const BLOCK: usize = 8;
pub const MIN_PADDING: u8 = 4;
pub const MAX_PACKET: usize = 35000;
pub const MAX_PACKET_LENGTH: u32 = (MAX_PACKET - 4) as u32;
pub const MAX_PAYLOAD: usize = 32768;
pub const MIN_PACKET: usize = 16;
pub const MAX_NAME: usize = 64;
pub const MAX_NAME_LIST: usize = MAX_PAYLOAD - KEXINIT_FIXED;
pub const MAX_TEXT: usize = MAX_PAYLOAD - DEBUG_FIXED;
const KEXINIT_FIXED: usize = 1 + 16 + 10 * 4 + 1 + 4;
const DEBUG_FIXED: usize = 1 + 1 + 4 + 4;
const DISCONNECT_FIXED: usize = 1 + 4 + 4 + 4;
pub const MAX_DATA: usize = MAX_PAYLOAD - 5;

pub mod msg {
    pub const DISCONNECT: u8 = 1;
    pub const IGNORE: u8 = 2;
    pub const UNIMPLEMENTED: u8 = 3;
    pub const DEBUG: u8 = 4;
    pub const SERVICE_REQUEST: u8 = 5;
    pub const SERVICE_ACCEPT: u8 = 6;
    pub const KEXINIT: u8 = 20;
    pub const NEWKEYS: u8 = 21;
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    Shape(Flaw),
    Length,
    Padding,
    Version,
    Line,
    Utf8,
    Name,
    Mpint,
    Reserved,
}

impl From<Flaw> for Error {
    fn from(flaw: Flaw) -> Self {
        Self::Shape(flaw)
    }
}

impl core::fmt::Display for Error {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            Self::Shape(_) => "incomplete or malformed SSH field",
            Self::Length => "SSH length outside its limit",
            Self::Padding => "invalid SSH padding",
            Self::Version => "invalid SSH identification",
            Self::Line => "invalid SSH line",
            Self::Utf8 => "invalid UTF-8",
            Self::Name => "invalid SSH name",
            Self::Mpint => "nonminimal SSH integer",
            Self::Reserved => "nonzero reserved field",
        })
    }
}

impl core::error::Error for Error {}

/// The content rules of a length-prefixed SSH field.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Content {
    Binary,
    Utf8,
    Name,
    Names,
    Language,
    Languages,
    Mpint,
}

/// Incremental content validation, including characters cut inside UTF-8.
#[derive(Clone, Copy, Debug)]
struct ContentState {
    result: Result<(), Error>,
    kind: Content,
    count: usize,
    name_len: usize,
    at: bool,
    last: u8,
    first: u8,
    subtag: bool,
    part_len: u8,
    continuation: u8,
    low: u8,
    high: u8,
}

impl ContentState {
    fn new(kind: Content) -> Self {
        Self {
            result: Ok(()),
            kind,
            count: 0,
            name_len: 0,
            at: false,
            last: 0,
            first: 0,
            subtag: false,
            part_len: 0,
            continuation: 0,
            low: 0x80,
            high: 0xbf,
        }
    }

    fn finish_name(&self) -> Result<(), Error> {
        if self.name_len == 0
            || (matches!(self.kind, Content::Language | Content::Languages) && self.part_len == 0)
            || (matches!(self.kind, Content::Name | Content::Names) && self.last == b'@')
        {
            Err(Error::Name)
        } else {
            Ok(())
        }
    }

    fn finish(&self) -> Result<(), Error> {
        match self.kind {
            Content::Utf8 if self.continuation != 0 => Err(Error::Utf8),
            Content::Name => self.finish_name(),
            Content::Names | Content::Language | Content::Languages if self.count != 0 => {
                self.finish_name()
            }
            Content::Mpint if self.count == 1 && self.first == 0 => Err(Error::Mpint),
            _ => Ok(()),
        }
    }
}

/// A string reader holds a length and validation state, never its content.
#[derive(Clone, Copy, Debug)]
pub struct ReadOctets {
    state: ContentState,
    length: u32,
    header: u8,
    limit: usize,
    done: bool,
    out: Option<Result<Fed<Span>, Error>>,
}

impl ReadOctets {
    fn new(kind: Content, limit: usize) -> Self {
        Self {
            state: ContentState::new(kind),
            length: 0,
            header: 0,
            limit,
            done: false,
            out: None,
        }
    }

    fn advance_byte(&mut self, byte: u8) -> Result<(), Error> {
        if self.header < 4 {
            self.length = (self.length << 8) | u32::from(byte);
            self.header = self.header.saturating_add(1);
            if self.header < 4 {
                return Ok(());
            }
            if usize::try_from(self.length).map_err(|_| Error::Length)? > self.limit {
                return Err(Error::Length);
            }
        } else {
            self.state.step(Time(0), &mut Piece::new([byte]));
            self.state.result?;
        }
        let length = usize::try_from(self.length).map_err(|_| Error::Length)?;
        if self.state.count == length {
            self.state.finish()?;
            let end = length.checked_add(4).ok_or(Error::Length)?;
            self.done = true;
            self.out = Some(Ok(Fed::Last(Span { start: 4, end })));
        }
        Ok(())
    }
}

impl Bytewise for ReadOctets {
    fn full(&self) -> bool {
        self.done || self.out.is_some()
    }

    fn byte(&mut self, byte: u8) {
        if self.full() {
            return;
        }
        if let Err(error) = self.advance_byte(byte) {
            self.done = true;
            self.out = Some(Err(error));
        }
    }

    fn run(&mut self, bytes: &[u8]) -> usize {
        if self.full() || self.header != 4 || self.state.kind != Content::Binary {
            return 0;
        }
        let Ok(length) = usize::try_from(self.length) else {
            return 0;
        };
        let count = bytes.len().min(length.saturating_sub(self.state.count));
        let Some(part) = bytes.get(..count) else {
            return 0;
        };
        let Some((last, before)) = part.split_last() else {
            return 0;
        };
        let skipped = before.len();
        self.state.count = self.state.count.saturating_add(skipped);
        self.byte(*last);
        count
    }
}
impl SM<u8> for ReadOctets {
    fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        fictionet_codec::parse::pull(self, now, inputs)
    }
}
impl Source<Result<Fed<Span>, Error>> for ReadOctets {
    fn next(&mut self) -> Option<Result<Fed<Span>, Error>> {
        self.out.take()
    }
}
impl Parse for ReadOctets {
    type Out = Span;
    type Error = Error;
    fn end(&mut self) -> Result<(), Error> {
        if self.done || self.header == 0 {
            Ok(())
        } else {
            Err(Flaw::Cut.into())
        }
    }
    fn reset(&mut self) {
        *self = Self::new(self.state.kind, self.limit);
    }
    fn show<V: View>(&self, found: &Span, place: Place<'_>, view: &mut V) {
        let start = place.at.end.saturating_sub(found.end);
        view.open(Name::Is("string"), span_at(start, found.end));
        view.field(
            Name::Is("length"),
            span_at(start, 4),
            Value::Number(found.len() as u128),
        );
        let data = span_at(start.saturating_add(4), found.len());
        view.field(Name::Is("data"), data, place.bytes(data));
        view.close();
    }
}

/// Writes a string's derived length followed by its borrowed content.
#[derive(Clone, Copy, Debug)]
pub struct PutOctets<'a> {
    length: PutArray<4>,
    data: PutBytes<'a>,
}

impl Emit for PutOctets<'_> {
    fn emit(&mut self, out: &mut [u8]) -> (usize, bool) {
        let (head, done) = self.length.emit(out);
        if !done {
            return (head, false);
        }
        let (data, done) = self.data.emit(room(out, head));
        (head.saturating_add(data), done)
    }
}

// Each field type is a codec layout, so the message declarations below use
// the same content rules on input and output.
macro_rules! string_type {
    ($name:ident, $kind:ident, $limit:expr) => {
        pub struct $name;
        impl<'a> Layout<'a> for $name {
            type Value = Span;
            type Error = Error;
            type Parser = ReadOctets;
            type Emitter = PutOctets<'a>;
            const EMPTY: Span = Span::EMPTY;
            fn parser() -> ReadOctets {
                ReadOctets::new(Content::$kind, $limit)
            }
            fn emitter(value: &Span, bytes: &'a [u8]) -> Result<PutOctets<'a>, Error> {
                let data = value.of(bytes).ok_or(Flaw::Short)?;
                if data.len() > $limit {
                    return Err(Error::Length);
                }
                let mut state = ContentState::new(Content::$kind);
                let mut at = 0usize;
                while at < data.len() && state.result.is_ok() {
                    let byte = data.get(at).copied();
                    state.result = match byte {
                        Some(byte) => state.advance_byte(byte),
                        None => Err(Flaw::Short.into()),
                    };
                    at = at.saturating_add(1);
                }
                state.result?;
                state.finish()?;
                let length = u32::try_from(data.len()).map_err(|_| Error::Length)?;
                Ok(PutOctets {
                    length: PutArray::new(length.to_be_bytes()),
                    data: PutBytes::new(data),
                })
            }
            fn size(value: &Span) -> usize {
                value.len().saturating_add(4)
            }
            fn shifted(value: Span, by: usize) -> Result<Span, Flaw> {
                value.shifted(by).ok_or(Flaw::Long)
            }
            fn show<V: View>(value: &Span, name: Name, at: usize, bytes: &[u8], view: &mut V) {
                view.open(name, span_at(at, Self::size(value)));
                view.field(
                    Name::Is("length"),
                    span_at(at, 4),
                    Value::Number(value.len() as u128),
                );
                let span = span_at(at.saturating_add(4), value.len());
                let place = Place {
                    input: bytes,
                    fed: 0,
                    at: span,
                };
                view.field(Name::Is("data"), span, place.bytes(*value));
                view.close();
            }
        }
    };
}

string_type!(Octets, Binary, MAX_PAYLOAD);
string_type!(Utf8, Utf8, MAX_TEXT);
string_type!(ServiceName, Name, MAX_NAME);
string_type!(NameList, Names, MAX_NAME_LIST);
string_type!(Language, Language, MAX_NAME_LIST);
string_type!(Languages, Languages, MAX_NAME_LIST);
string_type!(Mpint, Mpint, MAX_PAYLOAD);

layout! { pub struct Byte { value: u8, } }
// SSH booleans accept every nonzero byte as true. Retaining the byte also
// allows a packet view to show its original representation.
layout! { pub struct Boolean { value: u8, } }
layout! { pub struct Uint32 { value: u32 be, } }
layout! { pub struct Uint64 { value: u64 be, } }

layout! {
    pub enum DisconnectReason: u32 be {
        HostNotAllowedToConnect([u8; 0]) = 1,
        ProtocolError([u8; 0]) = 2,
        KeyExchangeFailed([u8; 0]) = 3,
        MacError([u8; 0]) = 5,
        CompressionError([u8; 0]) = 6,
        ServiceNotAvailable([u8; 0]) = 7,
        ProtocolVersionNotSupported([u8; 0]) = 8,
        HostKeyNotVerifiable([u8; 0]) = 9,
        ConnectionLost([u8; 0]) = 10,
        ByApplication([u8; 0]) = 11,
        TooManyConnections([u8; 0]) = 12,
        AuthCancelledByUser([u8; 0]) = 13,
        NoMoreAuthMethodsAvailable([u8; 0]) = 14,
        IllegalUserName([u8; 0]) = 15,
        _ => Other([u8; 0]),
    }
}

layout! {
    pub struct Unknown else Error {
        data: bytes where { data.len() < MAX_PAYLOAD, else Error::Length },
    }
}
layout! {
    pub struct Disconnect else Error {
        reason: DisconnectReason,
        description: Utf8,
        language: Language where {
            DISCONNECT_FIXED.saturating_add(description.len()).saturating_add(language.len()) <= MAX_PAYLOAD,
            else Error::Length
        },
    }
}
layout! {
    pub struct Ignore else Error {
        data: Octets where { data.len() <= MAX_DATA, else Error::Length },
    }
}
layout! { pub struct Unimplemented { sequence: u32 be, } }
layout! {
    pub struct Debug else Error {
        always_display: Boolean,
        message: Utf8,
        language: Language where {
            DEBUG_FIXED.saturating_add(message.len()).saturating_add(language.len()) <= MAX_PAYLOAD,
            else Error::Length
        },
    }
}
layout! { pub struct ServiceRequest else Error { name: ServiceName, } }
layout! { pub struct ServiceAccept else Error { name: ServiceName, } }
layout! {
    pub struct KexInit else Error {
        cookie: [u8; 16],
        kex_algorithms: NameList where { !kex_algorithms.is_empty(), else Error::Name },
        server_host_key_algorithms: NameList where { !server_host_key_algorithms.is_empty(), else Error::Name },
        encryption_client_to_server: NameList where { !encryption_client_to_server.is_empty(), else Error::Name },
        encryption_server_to_client: NameList where { !encryption_server_to_client.is_empty(), else Error::Name },
        mac_client_to_server: NameList where { !mac_client_to_server.is_empty(), else Error::Name },
        mac_server_to_client: NameList where { !mac_server_to_client.is_empty(), else Error::Name },
        compression_client_to_server: NameList where { !compression_client_to_server.is_empty(), else Error::Name },
        compression_server_to_client: NameList where { !compression_server_to_client.is_empty(), else Error::Name },
        languages_client_to_server: Languages,
        languages_server_to_client: Languages,
        first_kex_packet_follows: Boolean,
        reserved: u32 be where (0, else Error::Reserved) where {
            KEXINIT_FIXED
                .saturating_add(kex_algorithms.len())
                .saturating_add(server_host_key_algorithms.len())
                .saturating_add(encryption_client_to_server.len())
                .saturating_add(encryption_server_to_client.len())
                .saturating_add(mac_client_to_server.len())
                .saturating_add(mac_server_to_client.len())
                .saturating_add(compression_client_to_server.len())
                .saturating_add(compression_server_to_client.len())
                .saturating_add(languages_client_to_server.len())
                .saturating_add(languages_server_to_client.len()) <= MAX_PAYLOAD,
            else Error::Length
        },
    }
}
layout! {
    pub enum Message: u8 else Error {
        Disconnect(Disconnect) = 1,
        Ignore(Ignore) = 2,
        Unimplemented(Unimplemented) = 3,
        Debug(Debug) = 4,
        ServiceRequest(ServiceRequest) = 5,
        ServiceAccept(ServiceAccept) = 6,
        KexInit(KexInit) = 20,
        NewKeys([u8; 0]) = 21,
        _ => Other(Unknown),
    }
}

layout! {
    pub struct PacketHead else Error {
        length: u32 be where {
            length >= 12 && length <= MAX_PACKET_LENGTH && u64::from(length).saturating_add(4).is_multiple_of(BLOCK as u64),
            else Error::Length
        },
        padding: u8 where {
            padding >= MIN_PADDING && u32::from(padding).saturating_add(1) < length
                && length.saturating_sub(u32::from(padding)).saturating_sub(1) <= MAX_PAYLOAD as u32,
            else Error::Padding
        },
    }
}

/// A cleartext packet, including the caller's exact padding.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Packet {
    pub payload: Span,
    pub padding: Span,
}

pub struct ReadPacket {
    head: <PacketHead as Layout<'static>>::Parser,
    value: Option<Packet>,
    used: usize,
    done: bool,
    out: Option<Result<Fed<Packet>, Error>>,
}

impl Packet {
    pub fn parser() -> ReadPacket {
        ReadPacket {
            out: None,
            head: PacketHead::parser(),
            value: None,
            used: 0,
            done: false,
        }
    }

    pub fn emitter<'a>(&self, bytes: &'a [u8]) -> Result<PutPacket<'a>, Error> {
        let payload = self.payload.of(bytes).ok_or(Flaw::Short)?;
        let padding = self.padding.of(bytes).ok_or(Flaw::Short)?;
        if payload.is_empty() || payload.len() > MAX_PAYLOAD {
            return Err(Error::Length);
        }
        let pad = u8::try_from(padding.len()).map_err(|_| Error::Padding)?;
        let length = payload
            .len()
            .checked_add(padding.len())
            .and_then(|n| n.checked_add(1))
            .ok_or(Error::Length)?;
        let length = u32::try_from(length).map_err(|_| Error::Length)?;
        let head = PacketHead {
            length,
            padding: pad,
        };
        Ok(PutPacket {
            head: PacketHead::emitter(&head, &[])?,
            payload: PutBytes::new(payload),
            padding: PutBytes::new(padding),
        })
    }
}

impl ReadPacket {
    fn advance_byte(&mut self, byte: u8) -> Result<(), Error> {
        self.used = self.used.checked_add(1).ok_or(Error::Length)?;
        if self.value.is_none() {
            self.head.byte(byte);
            if let Some(found) = self.head.next() {
                let head = found?.found();
                let total = usize::try_from(head.length)
                    .map_err(|_| Error::Length)?
                    .checked_add(4)
                    .ok_or(Error::Length)?;
                let end = total
                    .checked_sub(usize::from(head.padding))
                    .ok_or(Error::Padding)?;
                self.value = Some(Packet {
                    payload: Span { start: 5, end },
                    padding: Span {
                        start: end,
                        end: total,
                    },
                });
            }
        }
        if let Some(value) = self.value {
            if self.used == value.padding.end {
                self.done = true;
                self.out = Some(Ok(Fed::Last(value)));
            }
        }
        Ok(())
    }
}
impl Bytewise for ReadPacket {
    fn full(&self) -> bool {
        self.done || self.out.is_some()
    }

    fn byte(&mut self, byte: u8) {
        if self.full() {
            return;
        }
        if let Err(error) = self.advance_byte(byte) {
            self.done = true;
            self.out = Some(Err(error));
        }
    }

    fn run(&mut self, bytes: &[u8]) -> usize {
        if self.full() {
            return 0;
        }
        let Some(value) = self.value else {
            return 0;
        };
        let count = bytes.len().min(value.padding.end.saturating_sub(self.used));
        let Some(part) = bytes.get(..count) else {
            return 0;
        };
        let Some((last, before)) = part.split_last() else {
            return 0;
        };
        let skipped = before.len();
        self.used = self.used.saturating_add(skipped);
        self.byte(*last);
        count
    }
}
impl SM<u8> for ReadPacket {
    fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        fictionet_codec::parse::pull(self, now, inputs)
    }
}
impl Source<Result<Fed<Packet>, Error>> for ReadPacket {
    fn next(&mut self) -> Option<Result<Fed<Packet>, Error>> {
        self.out.take()
    }
}
impl Parse for ReadPacket {
    type Out = Packet;
    type Error = Error;
    fn end(&mut self) -> Result<(), Error> {
        if self.done || self.used == 0 {
            Ok(())
        } else {
            Err(Flaw::Cut.into())
        }
    }
    fn reset(&mut self) {
        *self = Packet::parser();
    }

    fn show<V: View>(&self, found: &Packet, place: Place<'_>, view: &mut V) {
        let start = place.at.end.saturating_sub(found.padding.end);
        view.open(Name::Is("packet"), span_at(start, found.padding.end));
        view.field(
            Name::Is("length"),
            span_at(start, 4),
            Value::Number(found.padding.end.saturating_sub(4) as u128),
        );
        view.field(
            Name::Is("padding length"),
            span_at(start.saturating_add(4), 1),
            Value::Number(found.padding.len() as u128),
        );
        let payload = span_at(
            start.saturating_add(found.payload.start),
            found.payload.len(),
        );
        view.field(Name::Is("payload"), payload, place.bytes(payload));
        let padding = span_at(
            start.saturating_add(found.padding.start),
            found.padding.len(),
        );
        view.field(Name::Is("padding"), padding, place.bytes(padding));
        view.close();
    }
}

pub struct PutPacket<'a> {
    head: <PacketHead as Layout<'a>>::Emitter,
    payload: PutBytes<'a>,
    padding: PutBytes<'a>,
}

impl Emit for PutPacket<'_> {
    fn emit(&mut self, out: &mut [u8]) -> (usize, bool) {
        let (head, done) = self.head.emit(out);
        if !done {
            return (head, false);
        }
        let (payload, done) = self.payload.emit(room(out, head));
        let used = head.saturating_add(payload);
        if !done {
            return (used, false);
        }
        let (padding, done) = self.padding.emit(room(out, used));
        (used.saturating_add(padding), done)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Identification {
    pub protocol: Span,
    pub software: Span,
    pub comments: Option<Span>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Line {
    Banner(Span),
    Version(Identification),
}

/// One line. Reset explicitly for another; version exchange policy belongs
/// to the caller. LF alone is accepted for compatibility with old peers.
pub struct Lines {
    used: usize,
    identification: bool,
    protocol: Span,
    software: Span,
    comments: Option<Span>,
    protocol_matches: u8,
    carriage: bool,
    done: bool,
    out: Option<Result<Fed<Line>, Error>>,
}

fn version_part(bytes: &[u8]) -> bool {
    let mut at = 0usize;
    let mut valid = !bytes.is_empty();
    while at < bytes.len() && valid {
        let byte = bytes.get(at).copied();
        valid = matches!(byte, Some(0x21..=0x7e)) && byte != Some(b'-');
        at = at.saturating_add(1);
    }
    valid
}

fn line_text(bytes: &[u8]) -> bool {
    let mut at = 0usize;
    let mut valid = true;
    while at < bytes.len() && valid {
        let byte = bytes.get(at).copied();
        valid = !matches!(byte, None | Some(0 | b'\r' | b'\n'));
        at = at.saturating_add(1);
    }
    valid
}

impl Default for Lines {
    fn default() -> Self {
        Self::new()
    }
}

impl Lines {
    pub const fn new() -> Self {
        Self {
            used: 0,
            identification: true,
            protocol: Span::EMPTY,
            software: Span::EMPTY,
            comments: None,
            protocol_matches: 3,
            carriage: false,
            done: false,
            out: None,
        }
    }

    pub fn emitter<'a>(value: &Line, input: &'a [u8]) -> Result<PutLine<'a>, Error> {
        let (protocol, software, comments, prefix_len, separator_len, space_len, skip) = match value
        {
            Line::Banner(span) => {
                let text = span.of(input).ok_or(Flaw::Short)?;
                if text.starts_with(b"SSH-")
                    || text.len().saturating_add(1) > MAX_BANNER_LINE
                    || !line_text(text)
                {
                    return Err(Error::Line);
                }
                let skip = usize::from(text.len().saturating_add(2) > MAX_BANNER_LINE);
                (*span, Span::EMPTY, Span::EMPTY, 0, 0, 0, skip)
            }
            Line::Version(id) => {
                let proto = id.protocol.of(input).ok_or(Flaw::Short)?;
                let software = id.software.of(input).ok_or(Flaw::Short)?;
                if !(proto == b"2.0" || proto == b"1.99") || !version_part(software) {
                    return Err(Error::Version);
                }
                let span = match id.comments {
                    Some(span) => span,
                    None => Span::EMPTY,
                };
                let comments = span.of(input).ok_or(Flaw::Short)?;
                if !line_text(comments) {
                    return Err(Error::Version);
                }
                let space_len = usize::from(id.comments.is_some());
                let size = 4usize
                    .saturating_add(proto.len())
                    .saturating_add(1)
                    .saturating_add(software.len())
                    .saturating_add(space_len)
                    .saturating_add(comments.len())
                    .saturating_add(2);
                if size.saturating_sub(1) > MAX_VERSION_LINE {
                    return Err(Error::Length);
                }
                let skip = usize::from(size > MAX_VERSION_LINE);
                (id.protocol, id.software, span, 4, 1, space_len, skip)
            }
        };
        Ok(PutLine {
            input,
            protocol,
            software,
            comments,
            prefix_len,
            separator_len,
            space_len,
            skip,
            at: 0,
            offset: 0,
        })
    }
}

impl Lines {
    fn advance_byte(&mut self, byte: u8) -> Result<(), Error> {
        let at = self.used;
        self.used = self.used.checked_add(1).ok_or(Error::Length)?;
        if self.used > MAX_BANNER_LINE
            || (at >= 4 && self.identification && self.used > MAX_VERSION_LINE)
        {
            return Err(Error::Length);
        }
        if byte == b'\n' {
            let end = at
                .checked_sub(usize::from(self.carriage))
                .ok_or(Error::Line)?;
            let value = if self.identification && at >= 4 {
                if self.protocol.is_empty() || self.software.start >= end {
                    return Err(Error::Version);
                }
                let software_end = self
                    .comments
                    .map_or(end, |span| span.start.saturating_sub(1));
                if software_end <= self.software.start {
                    return Err(Error::Version);
                }
                Line::Version(Identification {
                    protocol: self.protocol,
                    software: Span {
                        start: self.software.start,
                        end: software_end,
                    },
                    comments: self.comments.map(|span| Span {
                        start: span.start,
                        end,
                    }),
                })
            } else {
                Line::Banner(Span { start: 0, end })
            };
            self.done = true;
            self.out = Some(Ok(Fed::Last(value)));
            return Ok(());
        }
        if self.carriage || byte == 0 {
            return Err(Error::Line);
        }
        if byte == b'\r' {
            self.identification &= at >= 4;
            self.carriage = true;
            return Ok(());
        }
        if at < 4 {
            self.identification &= b"SSH-".get(at).copied() == Some(byte);
        } else if self.identification {
            if self.protocol.is_empty() {
                let offset = at.checked_sub(4).ok_or(Error::Version)?;
                if byte == b'-' {
                    let matched = (self.protocol_matches & 1 != 0 && offset == 3)
                        || (self.protocol_matches & 2 != 0 && offset == 4);
                    if !matched {
                        return Err(Error::Version);
                    }
                    self.protocol = Span { start: 4, end: at };
                    self.software.start = self.used;
                } else {
                    if b"2.0".get(offset).copied() != Some(byte) {
                        self.protocol_matches &= !1;
                    }
                    if b"1.99".get(offset).copied() != Some(byte) {
                        self.protocol_matches &= !2;
                    }
                    if self.protocol_matches == 0 {
                        return Err(Error::Version);
                    }
                }
            } else if self.comments.is_none() {
                if byte == b' ' {
                    if at == self.software.start {
                        return Err(Error::Version);
                    }
                    self.comments = Some(Span {
                        start: self.used,
                        end: self.used,
                    });
                } else if byte < 0x21 || byte > 0x7e || byte == b'-' {
                    return Err(Error::Version);
                }
            }
        }
        Ok(())
    }
}
impl Bytewise for Lines {
    fn full(&self) -> bool {
        self.done || self.out.is_some()
    }

    fn byte(&mut self, byte: u8) {
        if self.full() {
            return;
        }
        if let Err(error) = self.advance_byte(byte) {
            self.done = true;
            self.out = Some(Err(error));
        }
    }
}
impl SM<u8> for Lines {
    fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        fictionet_codec::parse::pull(self, now, inputs)
    }
}
impl Source<Result<Fed<Line>, Error>> for Lines {
    fn next(&mut self) -> Option<Result<Fed<Line>, Error>> {
        self.out.take()
    }
}
impl Parse for Lines {
    type Out = Line;
    type Error = Error;
    fn end(&mut self) -> Result<(), Error> {
        if self.done || self.used == 0 {
            Ok(())
        } else {
            Err(Flaw::Cut.into())
        }
    }
    fn reset(&mut self) {
        *self = Self::new();
    }
    fn show<V: View>(&self, found: &Line, place: Place<'_>, view: &mut V) {
        view.open(Name::Is("SSH line"), place.at);
        match found {
            Line::Banner(span) => {
                let at = span_at(place.at.start.saturating_add(span.start), span.len());
                view.field(Name::Is("banner"), at, place.bytes(at));
                view.close();
            }
            Line::Version(id) => {
                let protocol = span_at(
                    place.at.start.saturating_add(id.protocol.start),
                    id.protocol.len(),
                );
                let software = span_at(
                    place.at.start.saturating_add(id.software.start),
                    id.software.len(),
                );
                match id.comments {
                    Some(span) => {
                        let comments =
                            span_at(place.at.start.saturating_add(span.start), span.len());
                        view.field(Name::Is("protocol"), protocol, place.bytes(protocol));
                        view.field(Name::Is("software"), software, place.bytes(software));
                        view.field(Name::Is("comments"), comments, place.bytes(comments));
                        view.close();
                    }
                    None => {
                        view.field(Name::Is("protocol"), protocol, place.bytes(protocol));
                        view.field(Name::Is("software"), software, place.bytes(software));
                        view.close();
                    }
                }
            }
        }
    }
}

pub struct PutLine<'a> {
    input: &'a [u8],
    protocol: Span,
    software: Span,
    comments: Span,
    prefix_len: usize,
    separator_len: usize,
    space_len: usize,
    skip: usize,
    at: usize,
    offset: usize,
}

impl Emit for PutLine<'_> {
    fn emit(&mut self, out: &mut [u8]) -> (usize, bool) {
        let mut used = 0usize;
        let mut stopped = false;
        while self.at < 7 && !stopped {
            let (span, literal) = match self.at {
                0 => (
                    Span {
                        start: 0,
                        end: self.prefix_len,
                    },
                    true,
                ),
                1 => (self.protocol, false),
                2 => (
                    Span {
                        start: 4,
                        end: 4usize.saturating_add(self.separator_len),
                    },
                    true,
                ),
                3 => (self.software, false),
                4 => (
                    Span {
                        start: 5,
                        end: 5usize.saturating_add(self.space_len),
                    },
                    true,
                ),
                5 => (self.comments, false),
                _ => (
                    Span {
                        start: 6usize.saturating_add(self.skip),
                        end: 8,
                    },
                    true,
                ),
            };
            let remaining = Span {
                start: span.start.saturating_add(self.offset),
                end: span.end,
            };
            let (count, done) = if literal {
                match remaining.of(b"SSH-- \r\n") {
                    Some(bytes) => PutBytes::new(bytes).emit(room(out, used)),
                    None => (0, true),
                }
            } else {
                match remaining.of(self.input) {
                    Some(bytes) => PutBytes::new(bytes).emit(room(out, used)),
                    None => (0, true),
                }
            };
            used = used.saturating_add(count);
            if done {
                self.at = self.at.saturating_add(1);
                self.offset = 0;
            } else {
                self.offset = self.offset.saturating_add(count);
                stopped = true;
            }
        }
        (used, self.at >= 7)
    }
}

impl ContentState {
    fn advance_byte(&mut self, byte: u8) -> Result<(), Error> {
        match self.kind {
            Content::Binary => {}
            Content::Utf8 => {
                if self.continuation > 0 {
                    if !(self.low..=self.high).contains(&byte) {
                        return Err(Error::Utf8);
                    }
                    self.continuation = self.continuation.saturating_sub(1);
                    self.low = 0x80;
                    self.high = 0xbf;
                } else {
                    let (left, low, high) = match byte {
                        0..=0x7f => (0, 0x80, 0xbf),
                        0xc2..=0xdf => (1, 0x80, 0xbf),
                        0xe0 => (2, 0xa0, 0xbf),
                        0xe1..=0xec | 0xee..=0xef => (2, 0x80, 0xbf),
                        0xed => (2, 0x80, 0x9f),
                        0xf0 => (3, 0x90, 0xbf),
                        0xf1..=0xf3 => (3, 0x80, 0xbf),
                        0xf4 => (3, 0x80, 0x8f),
                        _ => return Err(Error::Utf8),
                    };
                    self.continuation = left;
                    self.low = low;
                    self.high = high;
                }
            }
            Content::Name | Content::Names | Content::Language | Content::Languages => {
                if byte == b',' && matches!(self.kind, Content::Names | Content::Languages) {
                    self.finish_name()?;
                    self.name_len = 0;
                    self.at = false;
                    self.subtag = false;
                    self.part_len = 0;
                } else {
                    if !(0x21..=0x7e).contains(&byte) || byte == b',' {
                        return Err(Error::Name);
                    }
                    if matches!(self.kind, Content::Language | Content::Languages) {
                        if byte == b'-' {
                            if self.part_len == 0 {
                                return Err(Error::Name);
                            }
                            self.part_len = 0;
                            self.subtag = true;
                        } else {
                            if !(byte.is_ascii_alphabetic()
                                || (self.subtag && byte.is_ascii_digit()))
                            {
                                return Err(Error::Name);
                            }
                            self.part_len = self.part_len.saturating_add(1);
                            if self.part_len > 8 {
                                return Err(Error::Name);
                            }
                        }
                    } else if byte == b'@' {
                        if self.at || self.name_len == 0 {
                            return Err(Error::Name);
                        }
                        self.at = true;
                    }
                    self.name_len = self.name_len.checked_add(1).ok_or(Error::Length)?;
                    if matches!(self.kind, Content::Name | Content::Names)
                        && self.name_len > MAX_NAME
                    {
                        return Err(Error::Name);
                    }
                }
            }
            Content::Mpint => {
                if self.count == 0 {
                    self.first = byte;
                } else if self.count == 1
                    && ((self.first == 0 && byte < 0x80) || (self.first == 0xff && byte >= 0x80))
                {
                    return Err(Error::Mpint);
                }
            }
        }
        self.last = byte;
        self.count = self.count.checked_add(1).ok_or(Error::Length)?;
        Ok(())
    }
}

impl SM<u8> for ContentState {
    fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        let mut did = false;
        while self.result.is_ok() {
            let Some(byte) = inputs.next() else {
                break;
            };
            self.result = self.advance_byte(byte);
            did = true;
        }
        if did { Some(now) } else { None }
    }
}

#[cfg(test)]
pub(crate) mod tests {
    use super::*;
    use crate::drive::{self, Kept, Tree};
    use fictionet_codec::layout::Layout;
    use std::vec::Vec;

    #[test]
    fn transport_messages_agree_with_independent_ssh_encodings() -> Result<(), Error> {
        use ssh_packet::binrw::{BinRead, BinWrite};
        use ssh_packet::trans;
        use std::io::Cursor;
        macro_rules! agreement {
            ($ty:ty, $wire:expr, $message:expr) => {{
                let mut input = Cursor::new(&$wire);
                let other = <$ty>::read_be(&mut input).map_err(|_| Flaw::Tag)?;
                assert_eq!(
                    input.position() as usize,
                    $wire.len(),
                    "independent decoding consumes the message"
                );
                let mut output = Cursor::new(Vec::new());
                other.write_be(&mut output).map_err(|_| Flaw::Tag)?;
                assert_eq!(
                    read(Message::parser(), &output.into_inner())?,
                    $message,
                    "independent encoding preserves application values"
                );
            }};
        }
        for (message, source) in messages() {
            let wire = drive::emit_in(Message::emitter(&message, &source)?, 7);
            match message {
                Message::Disconnect(_) => agreement!(trans::Disconnect<'_>, wire, message),
                Message::Ignore(_) => agreement!(trans::Ignore<'_>, wire, message),
                Message::Unimplemented(_) => agreement!(trans::Unimplemented, wire, message),
                Message::Debug(_) => agreement!(trans::Debug<'_>, wire, message),
                Message::ServiceRequest(_) => agreement!(trans::ServiceRequest<'_>, wire, message),
                Message::ServiceAccept(_) => agreement!(trans::ServiceAccept<'_>, wire, message),
                Message::KexInit(_) => agreement!(trans::KexInit<'_>, wire, message),
                Message::NewKeys(_) => agreement!(trans::NewKeys, wire, message),
                Message::Other(_, _) => {}
            }
        }
        Ok(())
    }

    pub(crate) fn read<P: Parse>(mut parser: P, bytes: &[u8]) -> Result<P::Out, P::Error>
    where
        P::Error: From<Flaw>,
    {
        let mut piece = Piece::new(bytes);
        parser.step(Time(0), &mut piece);
        parser.end()?;
        if !piece.is_empty() {
            return Err(Flaw::Spare.into());
        }
        match parser.next() {
            Some(Ok(Fed::Last(value))) => Ok(value),
            Some(Err(error)) => Err(error),
            _ => Err(Flaw::Cut.into()),
        }
    }

    pub(crate) fn property<'wire, L>(
        value: &L::Value,
        source: &'wire [u8],
    ) -> Result<Vec<u8>, L::Error>
    where
        L: Layout<'wire>,
        L::Value: core::fmt::Debug + PartialEq,
        L::Error: core::fmt::Debug,
        <L::Parser as Parse>::Error: core::fmt::Debug + PartialEq,
    {
        let wire = drive::emit_in(L::emitter(value, source)?, 4096);
        for size in [1, 2, 7] {
            assert_eq!(
                drive::emit_in(L::emitter(value, source)?, size),
                wire,
                "emission is independent of output room"
            );
        }
        let whole = drive::run(L::parser(), &[&wire]).map_err(|error| Into::into(error))?;
        assert_eq!(
            whole,
            [Fed::Last(*value)],
            "encoding preserves message values and positions"
        );
        for cut in 0..=wire.len() {
            let (first, second) = wire.split_at(cut);
            assert_eq!(
                drive::run(L::parser(), &[first, second]),
                Ok(whole.clone()),
                "parsing is independent of input boundaries"
            );
        }
        let chunks: Vec<&[u8]> = wire.chunks(1).collect();
        assert_eq!(drive::run(L::parser(), &chunks), Ok(whole));
        let mut tree = Tree::default();
        fictionet_codec::view::read(&mut L::parser(), &wire, 0, &mut tree)
            .map_err(|error| Into::into(error))?;
        tree.closed();
        assert!(
            tree.leaves
                .iter()
                .all(|leaf| !matches!(leaf.value, Kept::Missing))
        );
        Ok(wire)
    }

    pub(crate) fn string(bytes: &[u8]) -> Vec<u8> {
        let mut wire = (bytes.len() as u32).to_be_bytes().to_vec();
        wire.extend_from_slice(bytes);
        wire
    }
    fn field(source: &mut Vec<u8>, gap: usize, content: &[u8]) -> Span {
        source.resize(source.len().saturating_add(gap), 0);
        let start = source.len();
        source.extend_from_slice(content);
        Span {
            start,
            end: source.len(),
        }
    }

    fn messages() -> Vec<(Message, Vec<u8>)> {
        let mut all = Vec::new();
        for (text, language) in [("", ""), ("ready", "en"), ("π🙂", "zh-Hant")] {
            let mut source = Vec::new();
            let description = field(&mut source, 9, text.as_bytes());
            let language = field(&mut source, 4, language.as_bytes());
            all.push((
                Message::Disconnect(Disconnect {
                    reason: DisconnectReason::ByApplication([]),
                    description,
                    language,
                }),
                source,
            ));
        }
        for content in [&b""[..], &b"arbitrary\0data"[..], &[0xff, 0x80, 0][..]] {
            let mut source = Vec::new();
            let data = field(&mut source, 5, content);
            all.push((Message::Ignore(Ignore { data }), source));
        }
        for sequence in [0, 27, u32::MAX] {
            all.push((
                Message::Unimplemented(Unimplemented { sequence }),
                Vec::new(),
            ));
        }
        for (flag, text, tag) in [(0, "", ""), (1, "trace", "en-US"), (1, "λ🙂", "x-private")] {
            let mut source = Vec::new();
            let message = field(&mut source, 6, text.as_bytes());
            let language = field(&mut source, 4, tag.as_bytes());
            all.push((
                Message::Debug(Debug {
                    always_display: Boolean { value: flag },
                    message,
                    language,
                }),
                source,
            ));
        }
        for name in ["ssh-userauth", "ssh-connection", "service@example.com"] {
            let mut source = Vec::new();
            let name = field(&mut source, 5, name.as_bytes());
            all.push((
                Message::ServiceRequest(ServiceRequest { name }),
                source.clone(),
            ));
            all.push((Message::ServiceAccept(ServiceAccept { name }), source));
        }
        for (cookie, names, languages, follows) in [
            ([0; 16], "none", "", 0),
            ([0xa5; 16], "first,second@example.com", "en-US,fr", 1),
            ([0xff; 16], "a", "x-private", 0),
        ] {
            let mut source = vec![0; 17];
            let kex_algorithms = field(&mut source, 4, names.as_bytes());
            let server_host_key_algorithms = field(&mut source, 4, names.as_bytes());
            let encryption_client_to_server = field(&mut source, 4, names.as_bytes());
            let encryption_server_to_client = field(&mut source, 4, names.as_bytes());
            let mac_client_to_server = field(&mut source, 4, names.as_bytes());
            let mac_server_to_client = field(&mut source, 4, names.as_bytes());
            let compression_client_to_server = field(&mut source, 4, names.as_bytes());
            let compression_server_to_client = field(&mut source, 4, names.as_bytes());
            let languages_client_to_server = field(&mut source, 4, languages.as_bytes());
            let languages_server_to_client = field(&mut source, 4, languages.as_bytes());
            all.push((
                Message::KexInit(KexInit {
                    cookie,
                    kex_algorithms,
                    server_host_key_algorithms,
                    encryption_client_to_server,
                    encryption_server_to_client,
                    mac_client_to_server,
                    mac_server_to_client,
                    compression_client_to_server,
                    compression_server_to_client,
                    languages_client_to_server,
                    languages_server_to_client,
                    first_kex_packet_follows: Boolean { value: follows },
                    reserved: 0,
                }),
                source,
            ));
        }
        all.push((Message::NewKeys([]), Vec::new()));
        for number in [0, 30, 255] {
            let mut source = Vec::new();
            let data = field(&mut source, 1, b"opaque");
            all.push((Message::Other(number, Unknown { data }), source));
        }
        all
    }

    fn invalid_field<'wire, L: Layout<'wire, Error = Error>>(data: &[u8], error: Error)
    where
        L::Value: core::fmt::Debug + PartialEq,
    {
        let wire = string(data);
        for cut in 0..=wire.len() {
            let (first, second) = wire.split_at(cut);
            assert_eq!(
                drive::run(L::parser(), &[first, second]).map_err(|error| Into::into(error)),
                Err::<Vec<Fed<L::Value>>, Error>(error),
                "invalid content is rejected however it is cut"
            );
        }
    }

    #[test]
    fn messages_preserve_values_spans_and_views_across_boundaries() -> Result<(), Error> {
        for (message, source) in messages() {
            property::<Message>(&message, &source)?;
        }
        Ok(())
    }
    #[test]
    fn names_are_printable_nonempty_and_have_one_complete_extension_domain() {
        for data in [
            &b""[..],
            b"two names",
            b"a,b",
            b"@domain",
            b"a@",
            b"a@b@c",
            b"\x7f",
            b"\xff",
        ] {
            invalid_field::<ServiceName>(data, Error::Name);
        }
        invalid_field::<ServiceName>(&[b'a'; MAX_NAME + 1], Error::Length);
        for data in [
            &b",a"[..],
            b"a,",
            b"a,,b",
            b"a,\0",
            b"a,@b",
            b"a,b@",
            b"a,b@c@d",
        ] {
            invalid_field::<NameList>(data, Error::Name);
        }
        invalid_field::<NameList>(&[b'a'; MAX_NAME + 1], Error::Name);
    }

    #[test]
    fn language_tags_follow_the_referenced_language_tag_grammar() {
        for data in [
            &b"en,fr"[..],
            b"1a",
            b"en_Us",
            b"-en",
            b"en-",
            b"en--US",
            b"abcdefghi",
            b"en-123456789",
        ] {
            invalid_field::<Language>(data, Error::Name);
        }
        for data in [&b",en"[..], b"en,", b"en,,fr", b"en,1"] {
            invalid_field::<Languages>(data, Error::Name);
        }
    }

    #[test]
    fn utf8_refuses_overlong_surrogate_out_of_range_and_incomplete_sequences() {
        for data in [
            &b"\xc0\x80"[..],
            b"\x80",
            b"\xed\xa0\x80",
            b"\xf4\x90\x80\x80",
            b"\xf5\x80\x80\x80",
            b"\xe2\x82",
            b"\xe0\x80\x80",
        ] {
            invalid_field::<Utf8>(data, Error::Utf8);
        }
    }

    #[test]
    fn mpints_are_minimal_twos_complement_and_zero_has_no_content() {
        for data in [&b"\0"[..], b"\0\x7f", b"\xff\x80", b"\0\0", b"\xff\xff"] {
            invalid_field::<Mpint>(data, Error::Mpint);
        }
    }

    #[test]
    fn key_exchange_requires_algorithms_and_zero_reserved_fields() -> Result<(), Error> {
        for (message, source) in messages() {
            if let Message::KexInit(mut value) = message {
                let mut wire = drive::emit_in(Message::emitter(&message, &source)?, 7);
                if let Some(last) = wire.last_mut() {
                    *last = 1;
                }
                assert!(matches!(
                    read(Message::parser(), &wire),
                    Err(Error::Reserved)
                ));
                value.reserved = 1;
                assert!(Message::emitter(&Message::KexInit(value), &source).is_err());
                value.reserved = 0;
                for list in [
                    &mut value.kex_algorithms,
                    &mut value.server_host_key_algorithms,
                    &mut value.encryption_client_to_server,
                    &mut value.encryption_server_to_client,
                    &mut value.mac_client_to_server,
                    &mut value.mac_server_to_client,
                    &mut value.compression_client_to_server,
                    &mut value.compression_server_to_client,
                ] {
                    *list = Span::EMPTY;
                }
                assert!(Message::emitter(&Message::KexInit(value), &source).is_err());
                let mut empty = vec![msg::KEXINIT];
                empty.extend_from_slice(&value.cookie);
                empty.extend_from_slice(&0u32.to_be_bytes());
                assert!(matches!(read(Message::parser(), &empty), Err(Error::Name)));
            }
        }
        Ok(())
    }

    #[test]
    fn debug_payload_limit_counts_both_strings() {
        let source = vec![b'a'; MAX_TEXT];
        for extra in [0, 1] {
            let value = Message::Debug(Debug {
                always_display: Boolean { value: 0 },
                message: Span {
                    start: 0,
                    end: source.len(),
                },
                language: Span {
                    start: 0,
                    end: extra,
                },
            });
            assert_eq!(Message::emitter(&value, &source).is_ok(), extra == 0);
            let mut wire = vec![msg::DEBUG, 0];
            wire.extend_from_slice(&string(&source));
            wire.extend_from_slice(&(extra as u32).to_be_bytes());
            wire.extend(source.iter().take(extra));
            assert_eq!(read(Message::parser(), &wire).is_ok(), extra == 0);
        }
    }

    #[test]
    fn packet_spans_partition_payload_and_padding_and_stop_before_the_next_packet()
    -> Result<(), Error> {
        for payload_len in [1usize, 7, 8, 127, 255] {
            let padding_len = BLOCK
                .saturating_sub(payload_len.saturating_add(5) % BLOCK)
                .saturating_add(BLOCK);
            let mut source = vec![0x80; payload_len];
            source.extend(core::iter::repeat_n(0x55, padding_len));
            let packet = Packet {
                payload: Span {
                    start: 0,
                    end: payload_len,
                },
                padding: Span {
                    start: payload_len,
                    end: source.len(),
                },
            };
            let wire = drive::emit_in(packet.emitter(&source)?, 7);
            for cut in 0..=wire.len() {
                let (first, second) = wire.split_at(cut);
                let mut parser = Packet::parser();
                parser.step(Time(0), &mut Piece::new(first));
                let mut piece = Piece::new(second);
                parser.step(Time(0), &mut piece);
                parser.end()?;
                let value = parser.next().ok_or(Flaw::Cut)??.found();
                assert_eq!(value.payload.of(&wire), packet.payload.of(&source));
                assert_eq!(value.padding.of(&wire), packet.padding.of(&source));
                assert!(piece.is_empty());
                assert!(parser.step(Time(0), &mut Piece::new(&wire)).is_none());
                assert!(parser.next().is_none());
                parser.reset();
                assert!(read(parser, &wire).is_ok());
            }
            for cut in [1, 4, 5, wire.len().saturating_sub(1)] {
                let mut parser = Packet::parser();
                parser.step(Time(0), &mut Piece::new(wire.get(..cut).ok_or(Flaw::Span)?));
                assert!(parser.end().is_err());
            }
        }
        Ok(())
    }

    #[test]
    fn packet_header_enforces_alignment_padding_and_payload_limits() {
        for length in [0u32, 11, 12, 20, 28, MAX_PACKET_LENGTH, u32::MAX] {
            for padding in [0u8, 3, 4, 8, 255] {
                let mut wire = length.to_be_bytes().to_vec();
                wire.push(padding);
                let allowed_length = (12..=MAX_PACKET_LENGTH).contains(&length)
                    && u64::from(length)
                        .saturating_add(4)
                        .is_multiple_of(BLOCK as u64);
                let allowed_padding = padding >= MIN_PADDING
                    && u32::from(padding).saturating_add(1) < length
                    && length.saturating_sub(u32::from(padding)).saturating_sub(1)
                        <= MAX_PAYLOAD as u32;
                assert_eq!(
                    read(PacketHead::parser(), &wire).is_ok(),
                    allowed_length && allowed_padding
                );
            }
        }
    }

    #[test]
    fn lines_preserve_positions_without_retaining_text() -> Result<(), Error> {
        for wire in [
            &b"SSH-2.0-example comment\r\n"[..],
            b"SSH-1.99-example\n",
            b"SSH-2.0-example \n",
            b"welcome\r\n",
            b"\n",
            b"SSH\n",
        ] {
            let whole = drive::same_however_cut(Lines::new, wire)?;
            let value = whole.first().ok_or(Flaw::Cut)?.clone().found();
            let emitted = drive::emit_in(Lines::emitter(&value, wire)?, 1);
            let round = read(Lines::new(), &emitted)?;
            match (value, round) {
                (Line::Banner(a), Line::Banner(b)) => assert_eq!(a.of(wire), b.of(&emitted)),
                (Line::Version(a), Line::Version(b)) => {
                    assert_eq!(a.protocol.of(wire), b.protocol.of(&emitted));
                    assert_eq!(a.software.of(wire), b.software.of(&emitted));
                    assert_eq!(
                        a.comments.and_then(|span| span.of(wire)),
                        b.comments.and_then(|span| span.of(&emitted))
                    );
                }
                _ => assert!(false, "emission preserves the line kind"),
            }
            for cut in 0..wire.len() {
                let (first, second) = wire.split_at(cut);
                let mut parser = Lines::new();
                parser.step(Time(0), &mut Piece::new(first));
                parser.step(Time(0), &mut Piece::new(second));
                let found = parser.next().ok_or(Flaw::Cut)??.found();
                let mut tree = Tree::default();
                parser.show(
                    &found,
                    Place {
                        input: wire,
                        fed: 0,
                        at: Span {
                            start: 0,
                            end: wire.len(),
                        },
                    },
                    &mut tree,
                );
                tree.closed();
                assert!(
                    tree.leaves
                        .iter()
                        .all(|leaf| !matches!(leaf.value, Kept::Missing))
                );
            }
        }
        Ok(())
    }

    #[test]
    fn line_grammar_limits_and_incomplete_input_are_checked() {
        for wire in [
            &b"SSH-2.0-\r\n"[..],
            b"SSH-3.0-example\r\n",
            b"SSH-2.0-soft-ware\r\n",
            b"SSH-2.0-\xff\r\n",
            b"SSH-2.0-a\0b\r\n",
            b"SSH-2.0-a\rb\n",
            b"SSH-2.0-a\r",
            b"banner\0\n",
            b"banner\rb\n",
        ] {
            assert!(read(Lines::new(), wire).is_err());
        }
        for limit in [MAX_VERSION_LINE, MAX_BANNER_LINE] {
            for extra in [0usize, 1] {
                let mut wire = if limit == MAX_VERSION_LINE {
                    b"SSH-2.0-".to_vec()
                } else {
                    b"banner".to_vec()
                };
                wire.resize(limit.saturating_sub(2).saturating_add(extra), b'a');
                wire.extend_from_slice(b"\r\n");
                assert_eq!(read(Lines::new(), &wire).is_ok(), extra == 0);
            }
        }
    }

    #[test]
    fn bounded_messages_reject_truncation_and_concatenated_messages_are_preserved()
    -> Result<(), Error> {
        for (message, source) in messages() {
            if matches!(message, Message::Other(_, _)) {
                continue;
            }
            let wire = drive::emit_in(Message::emitter(&message, &source)?, 7);
            for cut in 1..wire.len() {
                assert!(read(Message::parser(), wire.get(..cut).ok_or(Flaw::Span)?).is_err());
            }
            let mut joined = wire.clone();
            joined.extend_from_slice(&wire);
            let found = drive::run(Message::parser(), &[&joined])?;
            assert_eq!(
                found,
                [Fed::Last(message), Fed::Last(message)],
                "a completed parser leaves the next message for reset"
            );
        }
        Ok(())
    }
}
