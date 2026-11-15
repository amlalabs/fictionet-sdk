//! Identification and banner lines, cleartext packets, DISCONNECT, IGNORE,
//! UNIMPLEMENTED, DEBUG, SERVICE_REQUEST, SERVICE_ACCEPT, KEXINIT and NEWKEYS.
//! RFC 4253 sections 4 through 7, 10 and 11; its field encodings are the
//! SSH architecture data types referenced by that specification.
//!
//! Layout payload spans count from the outer message's first byte. Readers
//! retain no payload; the caller retains the input if it needs those bytes.
//! Only cut identification lines need fixed scratch. Packet padding and
//! cookies are supplied by the caller, which is responsible for randomness.
//! Packet framing here is for the initial unencrypted, uncompressed phase.

use fictionet_codec::emit::{PutArray, PutBytes, room};
use fictionet_codec::layout::{Layout, span_at};
use fictionet_codec::parse::{LineError, Span, Until, rest};
use fictionet_codec::view::{Name, Place, Show, Value, View};
use fictionet_codec::{Emit, Fed, Flaw, Parse, Text, layout};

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

    fn push(&mut self, byte: u8) -> Result<(), Error> {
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
    used: usize,
    limit: usize,
    done: bool,
}

impl ReadOctets {
    fn new(kind: Content, limit: usize) -> Self {
        Self {
            state: ContentState::new(kind),
            length: 0,
            header: 0,
            used: 0,
            limit,
            done: false,
        }
    }
}

impl Parse for ReadOctets {
    type Out<'a> = Span;
    type Error = Error;

    fn feed(&mut self, input: &[u8]) -> Result<(usize, Fed<Span>), Error> {
        if self.done {
            return Ok((0, Fed::Nothing));
        }
        let mut used = 0usize;
        while self.header < 4 {
            let Some(&byte) = input.get(used) else {
                return Ok((used, Fed::Nothing));
            };
            self.length = (self.length << 8) | u32::from(byte);
            self.header = self.header.saturating_add(1);
            used = used.saturating_add(1);
        }
        let length = usize::try_from(self.length).map_err(|_| Error::Length)?;
        if length > self.limit {
            return Err(Error::Length);
        }
        let take = length
            .saturating_sub(self.used)
            .min(rest(input, used).len());
        for &byte in rest(input, used).iter().take(take) {
            self.state.push(byte)?;
        }
        self.used = self.used.checked_add(take).ok_or(Error::Length)?;
        used = used.checked_add(take).ok_or(Error::Length)?;
        if self.used == length {
            self.state.finish()?;
            self.done = true;
            Ok((
                used,
                Fed::Last(Span {
                    start: 4,
                    end: length.checked_add(4).ok_or(Error::Length)?,
                }),
            ))
        } else {
            Ok((used, Fed::Nothing))
        }
    }

    fn end(&mut self) -> Result<Option<Span>, Error> {
        if self.done || self.header == 0 {
            Ok(None)
        } else {
            Err(Flaw::Cut.into())
        }
    }

    fn reset(&mut self) {
        *self = Self::new(self.state.kind, self.limit);
    }
}

impl Show for ReadOctets {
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
        impl Layout for $name {
            type Value = Span;
            type Error = Error;
            type Parser = ReadOctets;
            type Emitter<'a> = PutOctets<'a>;
            const EMPTY: Span = Span::EMPTY;
            fn parser() -> ReadOctets {
                ReadOctets::new(Content::$kind, $limit)
            }
            fn emitter<'a>(value: &Span, bytes: &'a [u8]) -> Result<PutOctets<'a>, Error> {
                let data = value.of(bytes).ok_or(Flaw::Short)?;
                if data.len() > $limit {
                    return Err(Error::Length);
                }
                let mut state = ContentState::new(Content::$kind);
                for &byte in data {
                    state.push(byte)?;
                }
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
                let content = match value.of(bytes) {
                    Some(data) => Value::Bytes(data),
                    None => Value::Missing,
                };
                view.field(
                    Name::Is("data"),
                    span_at(at.saturating_add(4), value.len()),
                    content,
                );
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
            [kex_algorithms, server_host_key_algorithms, encryption_client_to_server,
             encryption_server_to_client, mac_client_to_server, mac_server_to_client,
             compression_client_to_server, compression_server_to_client,
             languages_client_to_server, languages_server_to_client]
                .iter().fold(KEXINIT_FIXED, |total, list| total.saturating_add(list.len())) <= MAX_PAYLOAD,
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
            (12..=MAX_PACKET_LENGTH).contains(&length) && (u64::from(length) + 4).is_multiple_of(BLOCK as u64),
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
    head: <PacketHead as Layout>::Parser,
    value: Option<Packet>,
    used: usize,
    done: bool,
}

impl Packet {
    pub fn parser() -> ReadPacket {
        ReadPacket {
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

impl Parse for ReadPacket {
    type Out<'a> = Packet;
    type Error = Error;
    fn feed(&mut self, input: &[u8]) -> Result<(usize, Fed<Packet>), Error> {
        if self.done {
            return Ok((0, Fed::Nothing));
        }
        let mut used = 0usize;
        if self.value.is_none() {
            let (count, found) = self.head.feed(input)?;
            used = count;
            self.used = self.used.checked_add(count).ok_or(Error::Length)?;
            let Fed::Last(head) = found else {
                return Ok((used, Fed::Nothing));
            };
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
        let value = self.value.ok_or(Flaw::Cut)?;
        let count = value
            .padding
            .end
            .saturating_sub(self.used)
            .min(rest(input, used).len());
        self.used = self.used.checked_add(count).ok_or(Error::Length)?;
        used = used.checked_add(count).ok_or(Error::Length)?;
        self.done = self.used == value.padding.end;
        Ok((
            used,
            if self.done {
                Fed::Last(value)
            } else {
                Fed::Nothing
            },
        ))
    }
    fn end(&mut self) -> Result<Option<Packet>, Error> {
        if self.done || self.used == 0 {
            Ok(None)
        } else {
            Err(Flaw::Cut.into())
        }
    }
    fn reset(&mut self) {
        *self = Packet::parser();
    }
}

impl Show for ReadPacket {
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
        for (name, span) in [("payload", found.payload), ("padding", found.padding)] {
            let span = span_at(start.saturating_add(span.start), span.len());
            view.field(Name::Is(name), span, place.bytes(span));
        }
        view.close();
    }
}

pub struct PutPacket<'a> {
    head: <PacketHead as Layout>::Emitter<'a>,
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
    pub protocol: Text,
    pub software: Text,
    pub comments: Option<Text>,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Line {
    Banner(Text),
    Version(Identification),
}

/// One line. Reset explicitly for another; version exchange policy belongs
/// to the caller. LF alone is accepted for compatibility with old peers.
pub struct Lines {
    line: Until<b'\n', MAX_BANNER_LINE>,
    done: bool,
}

fn version_part(bytes: &[u8]) -> bool {
    !bytes.is_empty()
        && bytes
            .iter()
            .all(|&byte| (0x21..=0x7e).contains(&byte) && byte != b'-')
}

impl Default for Lines {
    fn default() -> Self {
        Self::new()
    }
}

impl Lines {
    pub const fn new() -> Self {
        Self {
            line: Until::new(),
            done: false,
        }
    }
    pub fn held(&self) -> &[u8] {
        self.line.held()
    }

    pub fn emitter<'a>(
        value: &Line,
        held: &'a [u8],
        input: &'a [u8],
    ) -> Result<PutLine<'a>, Error> {
        let parts = match value {
            Line::Banner(text) => {
                let text = text.of(held, input).ok_or(Flaw::Short)?;
                if text.starts_with(b"SSH-")
                    || text.len().saturating_add(1) > MAX_BANNER_LINE
                    || text.iter().any(|byte| matches!(byte, 0 | b'\r' | b'\n'))
                {
                    return Err(Error::Line);
                }
                let ending: &[u8] = if text.len().saturating_add(2) > MAX_BANNER_LINE {
                    b"\n"
                } else {
                    b"\r\n"
                };
                [text, b"", b"", b"", b"", b"", ending]
            }
            Line::Version(id) => {
                let proto = id.protocol.of(held, input).ok_or(Flaw::Short)?;
                let software = id.software.of(held, input).ok_or(Flaw::Short)?;
                if !matches!(proto, b"2.0" | b"1.99") || !version_part(software) {
                    return Err(Error::Version);
                }
                let (space, comments): (&[u8], &[u8]) = match id.comments {
                    Some(text) => (b" ", text.of(held, input).ok_or(Flaw::Short)?),
                    None => (b"", b""),
                };
                if comments
                    .iter()
                    .any(|byte| matches!(byte, 0 | b'\r' | b'\n'))
                {
                    return Err(Error::Version);
                }
                let mut parts: [&[u8]; 7] =
                    [b"SSH-", proto, b"-", software, space, comments, b"\r\n"];
                let size = parts
                    .iter()
                    .fold(0usize, |n, part| n.saturating_add(part.len()));
                if size > MAX_VERSION_LINE {
                    if size.saturating_sub(1) > MAX_VERSION_LINE {
                        return Err(Error::Length);
                    }
                    if let Some(ending) = parts.last_mut() {
                        *ending = b"\n";
                    }
                }
                parts
            }
        };
        Ok(PutLine {
            parts: parts.map(PutBytes::new),
            at: 0,
        })
    }
}

impl Parse for Lines {
    type Out<'a> = Line;
    type Error = Error;
    fn feed(&mut self, input: &[u8]) -> Result<(usize, Fed<Line>), Error> {
        if self.done {
            return Ok((0, Fed::Nothing));
        }
        let (used, found) = self.line.feed(input).map_err(|error| match error {
            LineError::Long => Error::Length,
            LineError::Cut => Flaw::Cut.into(),
        })?;
        let Fed::Last(text) = found else {
            return Ok((used, Fed::Nothing));
        };
        let raw = text.of(self.held(), input).ok_or(Flaw::Short)?;
        if raw.len().saturating_add(1) > MAX_BANNER_LINE {
            return Err(Error::Length);
        }
        let bytes = match raw.strip_suffix(b"\r") {
            Some(bytes) => bytes,
            None => raw,
        };
        if bytes.iter().any(|byte| matches!(byte, 0 | b'\r')) {
            return Err(Error::Line);
        }
        let text = text.part(0, bytes.len());
        let value = match bytes.strip_prefix(b"SSH-") {
            None => Line::Banner(text),
            Some(after) => {
                if raw.len().saturating_add(1) > MAX_VERSION_LINE {
                    return Err(Error::Length);
                }
                let dash = after
                    .iter()
                    .position(|&byte| byte == b'-')
                    .ok_or(Error::Version)?;
                let proto = after.get(..dash).ok_or(Error::Version)?;
                if !matches!(proto, b"2.0" | b"1.99") {
                    return Err(Error::Version);
                }
                let software_at = dash.checked_add(5).ok_or(Error::Length)?;
                let after = rest(bytes, software_at);
                let end = after
                    .iter()
                    .position(|&byte| byte == b' ')
                    .map_or(bytes.len(), |n| software_at.saturating_add(n));
                if !version_part(bytes.get(software_at..end).ok_or(Error::Version)?) {
                    return Err(Error::Version);
                }
                Line::Version(Identification {
                    protocol: text.part(4, software_at.saturating_sub(1)),
                    software: text.part(software_at, end),
                    comments: if end < bytes.len() {
                        Some(text.part(end.saturating_add(1), bytes.len()))
                    } else {
                        None
                    },
                })
            }
        };
        self.done = true;
        Ok((used, Fed::Last(value)))
    }
    fn end(&mut self) -> Result<Option<Line>, Error> {
        self.line.end().map_err(|_| Flaw::Cut)?;
        Ok(None)
    }
    fn reset(&mut self) {
        *self = Self::new();
    }
}

impl Show for Lines {
    fn show<V: View>(&self, found: &Line, place: Place<'_>, view: &mut V) {
        view.open(Name::Is("SSH line"), place.at);
        match found {
            Line::Banner(text) => {
                let (span, value) = place.text(*text, self.held());
                view.field(Name::Is("banner"), span, value);
            }
            Line::Version(id) => {
                for (name, text) in [
                    ("protocol", Some(id.protocol)),
                    ("software", Some(id.software)),
                    ("comments", id.comments),
                ] {
                    if let Some(text) = text {
                        let (span, value) = place.text(text, self.held());
                        view.field(Name::Is(name), span, value);
                    }
                }
            }
        }
        view.close();
    }
}

pub struct PutLine<'a> {
    parts: [PutBytes<'a>; 7],
    at: usize,
}

impl Emit for PutLine<'_> {
    fn emit(&mut self, out: &mut [u8]) -> (usize, bool) {
        let mut used = 0usize;
        while let Some(part) = self.parts.get_mut(self.at) {
            let (count, done) = part.emit(room(out, used));
            used = used.saturating_add(count);
            if !done {
                return (used, false);
            }
            self.at = self.at.saturating_add(1);
        }
        (used, true)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::drive::{self, Kept, Token, Tree};
    use ssh_packet::binrw::{BinRead, BinWrite};
    use ssh_packet::{arch, trans};
    use std::io::Cursor;
    use std::vec::Vec;

    fn parse<L: Layout>(wire: &[u8]) -> Result<L::Value, L::Error> {
        let mut reader = L::parser();
        let (used, found) = reader.feed(wire).map_err(Into::into)?;
        assert_eq!(used, wire.len());
        match found {
            Fed::Last(value) => Ok(value),
            _ => reader.end().map_err(Into::into)?.ok_or(Flaw::Cut.into()),
        }
    }

    fn field(source: &mut Vec<u8>, gap: usize, content: &[u8]) -> Span {
        source.resize(source.len() + gap, 0);
        let start = source.len();
        source.extend_from_slice(content);
        Span {
            start,
            end: source.len(),
        }
    }

    fn property<L>(value: &L::Value, source: &[u8]) -> Result<Vec<u8>, L::Error>
    where
        L: Layout,
        L::Value: core::fmt::Debug + PartialEq,
        L::Error: core::fmt::Debug,
        <L::Parser as Parse>::Error: core::fmt::Debug + PartialEq,
    {
        let wire = drive::emit_in(L::emitter(value, source)?, 4096);
        for size in [1, 2, 7, 4096] {
            assert_eq!(drive::emit_in(L::emitter(value, source)?, size), wire);
        }
        assert_eq!(parse::<L>(&wire)?, *value);
        drive::same_however_cut(L::parser, &wire, |_, _, found, last, notes| {
            assert!(last);
            notes.push(Token::Mark(format!("{found:?}")));
        })
        .map_err(Into::into)?;
        let mut tree = Tree::default();
        L::show(value, Name::Is("value"), 0, source, &mut tree);
        tree.closed();
        for pair in tree.leaves.windows(2) {
            if pair[0].path.last() == Some(&Name::Is("length"))
                && let (Kept::Number(length), Kept::Bytes(data)) = (&pair[0].value, &pair[1].value)
            {
                assert_eq!(*length, data.len() as u128);
            }
        }
        Ok(wire)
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

    #[test]
    fn transport_messages_roundtrip_and_ignore_input_and_output_boundaries() -> Result<(), Error> {
        for (message, source) in messages() {
            property::<Message>(&message, &source)?;
        }
        Ok(())
    }

    #[test]
    fn transport_fields_agree_with_an_independent_implementation() -> Result<(), Error> {
        macro_rules! independent {
            ($ty:ty, $wire:expr, $message:expr, $check:expr) => {{
                let mut cursor = Cursor::new($wire.as_slice());
                let Ok(other) = <$ty>::read_be(&mut cursor) else {
                    panic!("independent reader refused valid transport message");
                };
                assert_eq!(cursor.position() as usize, $wire.len());
                $check(&other);
                let mut output = Cursor::new(Vec::new());
                assert!(other.write_be(&mut output).is_ok());
                assert_eq!(parse::<Message>(&output.into_inner())?, $message);
            }};
        }
        for (message, source) in messages() {
            let wire = drive::emit_in(Message::emitter(&message, &source)?, 7);
            match message {
                Message::Disconnect(value) => {
                    independent!(
                        trans::Disconnect<'_>,
                        wire,
                        message,
                        |other: &trans::Disconnect<'_>| {
                            assert_eq!(
                                other.description.as_bytes(),
                                value.description.of(&source).unwrap()
                            );
                            assert_eq!(
                                other.language.as_bytes(),
                                value.language.of(&source).unwrap()
                            );
                            assert!(matches!(
                                other.reason,
                                trans::DisconnectReason::ByApplication
                            ));
                        }
                    );
                }
                Message::Ignore(value) => {
                    independent!(trans::Ignore<'_>, wire, message, |other: &trans::Ignore<
                        '_,
                    >| {
                        assert_eq!(other.data.as_ref(), value.data.of(&source).unwrap());
                    });
                }
                Message::Unimplemented(value) => {
                    independent!(
                        trans::Unimplemented,
                        wire,
                        message,
                        |other: &trans::Unimplemented| {
                            assert_eq!(other.seq, value.sequence);
                        }
                    );
                }
                Message::Debug(value) => {
                    independent!(trans::Debug<'_>, wire, message, |other: &trans::Debug<
                        '_,
                    >| {
                        assert_eq!(other.always_display.0, value.always_display.value != 0);
                        assert_eq!(other.message.as_bytes(), value.message.of(&source).unwrap());
                        assert_eq!(
                            other.language.as_bytes(),
                            value.language.of(&source).unwrap()
                        );
                    });
                }
                Message::ServiceRequest(value) => {
                    independent!(
                        trans::ServiceRequest<'_>,
                        wire,
                        message,
                        |other: &trans::ServiceRequest<'_>| {
                            assert_eq!(
                                other.service_name.as_bytes(),
                                value.name.of(&source).unwrap()
                            );
                        }
                    );
                }
                Message::ServiceAccept(value) => {
                    independent!(
                        trans::ServiceAccept<'_>,
                        wire,
                        message,
                        |other: &trans::ServiceAccept<'_>| {
                            assert_eq!(
                                other.service_name.as_bytes(),
                                value.name.of(&source).unwrap()
                            );
                        }
                    );
                }
                Message::KexInit(value) => {
                    independent!(
                        trans::KexInit<'_>,
                        wire,
                        message,
                        |other: &trans::KexInit<'_>| {
                            assert_eq!(other.cookie, value.cookie);
                            assert_eq!(
                                other.first_kex_packet_follows.0,
                                value.first_kex_packet_follows.value != 0
                            );
                            for (independent, ours) in [
                                (&other.kex_algorithms, value.kex_algorithms),
                                (
                                    &other.server_host_key_algorithms,
                                    value.server_host_key_algorithms,
                                ),
                                (
                                    &other.encryption_algorithms_client_to_server,
                                    value.encryption_client_to_server,
                                ),
                                (
                                    &other.encryption_algorithms_server_to_client,
                                    value.encryption_server_to_client,
                                ),
                                (
                                    &other.mac_algorithms_client_to_server,
                                    value.mac_client_to_server,
                                ),
                                (
                                    &other.mac_algorithms_server_to_client,
                                    value.mac_server_to_client,
                                ),
                                (
                                    &other.compression_algorithms_client_to_server,
                                    value.compression_client_to_server,
                                ),
                                (
                                    &other.compression_algorithms_server_to_client,
                                    value.compression_server_to_client,
                                ),
                                (
                                    &other.languages_client_to_server,
                                    value.languages_client_to_server,
                                ),
                                (
                                    &other.languages_server_to_client,
                                    value.languages_server_to_client,
                                ),
                            ] {
                                let expected: Vec<&[u8]> = ours
                                    .of(&source)
                                    .unwrap()
                                    .split(|&byte| byte == b',')
                                    .filter(|name| !name.is_empty())
                                    .collect();
                                let actual: Vec<arch::Ascii<'_>> =
                                    independent.into_iter().collect();
                                assert!(actual.iter().map(|name| name.as_bytes()).eq(expected));
                            }
                        }
                    );
                }
                Message::NewKeys(_) => {
                    independent!(trans::NewKeys, wire, message, |_: &trans::NewKeys| {});
                }
                Message::Other(_, _) => {}
            }
        }
        Ok(())
    }

    #[test]
    fn string_lengths_describe_content_and_all_field_types_roundtrip() -> Result<(), Error> {
        for data in [&b""[..], &b"\0\xff\x80"[..], &b"text"[..]] {
            let mut source = Vec::new();
            let span = field(&mut source, 4, data);
            let wire = property::<Octets>(&span, &source)?;
            let mut cursor = Cursor::new(&wire);
            let Ok(other) = arch::Bytes::read_be(&mut cursor) else {
                panic!("independent string reader");
            };
            assert_eq!(other.as_ref(), data);
            let prefix = u32::from_be_bytes(wire[..4].try_into().unwrap()) as usize;
            assert_eq!(prefix, wire.len() - 4);
        }
        for text in ["", "hello", "λ🙂"] {
            let mut source = Vec::new();
            let value = field(&mut source, 4, text.as_bytes());
            property::<Utf8>(&value, &source)?;
        }
        for names in ["", "a", "first,private@example.com"] {
            let mut source = Vec::new();
            let value = field(&mut source, 4, names.as_bytes());
            property::<NameList>(&value, &source)?;
        }
        for language in ["", "en", "zh-Hant"] {
            let mut source = Vec::new();
            let value = field(&mut source, 4, language.as_bytes());
            property::<Language>(&value, &source)?;
        }
        for languages in ["", "en", "zh-Hant,en-US"] {
            let mut source = Vec::new();
            let value = field(&mut source, 4, languages.as_bytes());
            property::<Languages>(&value, &source)?;
        }
        for name in ["ssh-userauth", "ssh-connection", "s@domain"] {
            let mut source = Vec::new();
            let value = field(&mut source, 4, name.as_bytes());
            property::<ServiceName>(&value, &source)?;
        }
        for content in [
            &b""[..],
            &[0x7f][..],
            &[0, 0x80][..],
            &[0x80][..],
            &[0xff][..],
            &[0xff, 0x7f][..],
        ] {
            let mut source = Vec::new();
            let value = field(&mut source, 4, content);
            property::<Mpint>(&value, &source)?;
        }
        for value in [0, 1, u8::MAX] {
            property::<Byte>(&Byte { value }, &[])?;
            let wire = property::<Boolean>(&Boolean { value }, &[])?;
            let mut cursor = Cursor::new(&wire);
            let Ok(other) = arch::Bool::read_be(&mut cursor) else {
                panic!("independent boolean reader");
            };
            assert_eq!(other.0, value != 0);
        }
        for value in [0, 1, u32::MAX] {
            property::<Uint32>(&Uint32 { value }, &[])?;
        }
        for value in [0, 1, u64::MAX] {
            property::<Uint64>(&Uint64 { value }, &[])?;
        }
        Ok(())
    }

    fn invalid_field<L: Layout<Error = Error>>(data: &[u8], error: Error) {
        let mut source = Vec::new();
        source.extend_from_slice(&(data.len() as u32).to_be_bytes());
        source.extend_from_slice(data);
        for cut in 0..=source.len() {
            let mut parser = L::parser();
            let first = parser.feed(&source[..cut]);
            let result = match first {
                Err(error) => Err(error.into()),
                Ok(_) => parser.feed(&source[cut..]).map_err(Into::into).map(|_| ()),
            };
            assert_eq!(result, Err(error));
        }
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
    fn kex_reserved_field_is_zero_in_both_directions() -> Result<(), Error> {
        for (message, source) in messages() {
            if let Message::KexInit(mut value) = message {
                let mut wire = drive::emit_in(Message::emitter(&message, &source)?, 4096);
                let last = wire.last_mut().unwrap();
                *last = 1;
                assert_eq!(parse::<Message>(&wire), Err(Error::Reserved));
                value.reserved = 1;
                assert!(matches!(
                    Message::emitter(&Message::KexInit(value), &source),
                    Err(Error::Reserved)
                ));
            }
        }
        Ok(())
    }

    #[test]
    fn kex_algorithm_lists_have_at_least_one_name_but_languages_may_be_empty() -> Result<(), Error>
    {
        let (message, source) = messages()
            .into_iter()
            .find(|(message, _)| matches!(message, Message::KexInit(_)))
            .unwrap();
        let Message::KexInit(value) = message else {
            panic!("key exchange fixture");
        };
        for index in 0..8 {
            let mut value = value;
            let lists = [
                &mut value.kex_algorithms,
                &mut value.server_host_key_algorithms,
                &mut value.encryption_client_to_server,
                &mut value.encryption_server_to_client,
                &mut value.mac_client_to_server,
                &mut value.mac_server_to_client,
                &mut value.compression_client_to_server,
                &mut value.compression_server_to_client,
            ];
            let old = *lists[index];
            *lists[index] = Span {
                start: old.start,
                end: old.start,
            };
            assert!(matches!(
                Message::emitter(&Message::KexInit(value), &source),
                Err(Error::Name)
            ));
            let mut wire = drive::emit_in(Message::emitter(&message, &source)?, 7);
            wire.drain(old.start..old.end);
            wire[old.start - 4..old.start].fill(0);
            assert_eq!(parse::<Message>(&wire), Err(Error::Name));
        }
        Ok(())
    }

    #[test]
    fn payload_limit_applies_to_the_sum_of_message_fields() {
        let source = vec![b'a'; MAX_TEXT];
        let all = Span {
            start: 0,
            end: source.len(),
        };
        let value = Message::Debug(Debug {
            always_display: Boolean { value: 0 },
            message: all,
            language: Span::EMPTY,
        });
        assert!(Message::emitter(&value, &source).is_ok());
        let value = Message::Debug(Debug {
            always_display: Boolean { value: 0 },
            message: all,
            language: Span { start: 0, end: 1 },
        });
        assert!(matches!(
            Message::emitter(&value, &source),
            Err(Error::Length)
        ));
        let mut wire = Vec::new();
        wire.extend_from_slice(&[msg::DEBUG, 0]);
        wire.extend_from_slice(&(MAX_TEXT as u32).to_be_bytes());
        wire.extend_from_slice(&source);
        wire.extend_from_slice(&1u32.to_be_bytes());
        wire.push(b'a');
        assert_eq!(parse::<Message>(&wire), Err(Error::Length));
    }

    #[test]
    fn incomplete_message_fields_are_errors_and_finished_readers_stay_finished() -> Result<(), Error>
    {
        for (message, source) in messages() {
            if matches!(message, Message::Other(_, _)) {
                continue;
            }
            let wire = drive::emit_in(Message::emitter(&message, &source)?, 4096);
            for cut in 1..wire.len() {
                let mut parser = Message::parser();
                assert!(!parser.feed(&wire[..cut])?.1.is_last());
                assert!(parser.end().is_err());
            }
            let mut parser = Message::parser();
            assert!(parser.feed(&wire)?.1.is_last());
            assert_eq!(parser.feed(&wire)?, (0, Fed::Nothing));
            assert_eq!(parser.end()?, None);
            parser.reset();
            assert_eq!(parser.feed(&wire)?.1, Fed::Last(message));
        }
        Ok(())
    }

    #[test]
    fn packet_lengths_cover_payload_and_padding_and_packet_readers_ignore_boundaries()
    -> Result<(), Error> {
        for length in [1, 2, 7, 8, 255, MAX_PAYLOAD] {
            let padding = usize::from(MIN_PADDING)
                + (BLOCK - (5 + length + usize::from(MIN_PADDING)) % BLOCK) % BLOCK;
            let mut source = vec![0; 5];
            let payload = field(&mut source, 0, &vec![0xa5; length]);
            let padding = field(&mut source, 0, &vec![0x3c; padding]);
            let value = Packet { payload, padding };
            let wire = drive::emit_in(value.emitter(&source)?, 4096);
            for size in [1, 2, 7, 4096] {
                assert_eq!(drive::emit_in(value.emitter(&source)?, size), wire);
            }
            assert_eq!(
                Packet::parser().feed(&wire)?,
                (wire.len(), Fed::Last(value))
            );
            let total = u32::from_be_bytes(wire[..4].try_into().unwrap()) as usize;
            assert_eq!(total, wire.len() - 4);
            assert_eq!(usize::from(wire[4]), value.padding.len());
            assert!(wire.len().is_multiple_of(BLOCK));
            assert_eq!(wire.len(), 5 + value.payload.len() + value.padding.len());
            assert_eq!(value.payload.of(&wire), value.payload.of(&source));
            assert_eq!(value.padding.of(&wire), value.padding.of(&source));
            drive::same_however_cut(Packet::parser, &wire, |_, _, packet, last, notes| {
                assert!(last);
                notes.push(Token::Mark(format!("{packet:?}")));
            })?;
            let mut tree = Tree::default();
            fictionet_codec::view::read(&mut Packet::parser(), &wire, 0, &mut tree)?;
            tree.closed();
            assert!(
                tree.leaves
                    .iter()
                    .all(|leaf| !matches!(leaf.value, Kept::Missing))
            );
        }
        Ok(())
    }

    #[test]
    fn packet_padding_is_at_least_four_at_most_a_byte_and_keeps_a_payload() {
        for length in [0, 4, 11, MAX_PACKET_LENGTH + 1, u32::MAX] {
            let bytes = length.to_be_bytes();
            assert!(Packet::parser().feed(&bytes).is_err());
        }
        for padding in [0, 1, 2, 3, 11, 12, 255] {
            let mut bytes = 12u32.to_be_bytes().to_vec();
            bytes.push(padding);
            assert!(matches!(Packet::parser().feed(&bytes), Err(Error::Padding)));
        }
        let bytes = [0u8; 300];
        for padding in [Span { start: 0, end: 3 }, Span { start: 0, end: 256 }] {
            let value = Packet {
                payload: Span { start: 0, end: 1 },
                padding,
            };
            assert!(value.emitter(&bytes).is_err());
        }
        let value = Packet {
            payload: Span::EMPTY,
            padding: Span { start: 0, end: 11 },
        };
        assert!(value.emitter(&bytes).is_err());
    }

    #[test]
    fn truncated_packets_cannot_complete() -> Result<(), Error> {
        let source = vec![0; 16];
        let packet = Packet {
            payload: Span { start: 5, end: 6 },
            padding: Span { start: 6, end: 16 },
        };
        let wire = drive::emit_in(packet.emitter(&source)?, 7);
        for cut in 1..wire.len() {
            let mut parser = Packet::parser();
            assert!(!parser.feed(&wire[..cut])?.1.is_last());
            assert!(parser.end().is_err());
        }
        Ok(())
    }

    fn note_line(parser: &Lines, input: &[u8], value: Line, last: bool, notes: &mut Vec<Token>) {
        assert!(last);
        match value {
            Line::Banner(text) => {
                notes.push(Token::Mark("banner".into()));
                notes.push(Token::Data(text.of(parser.held(), input).unwrap().to_vec()));
            }
            Line::Version(id) => {
                notes.push(Token::Mark("version".into()));
                for text in [Some(id.protocol), Some(id.software), id.comments] {
                    notes.push(Token::Mark(format!("{}", text.is_some())));
                    if let Some(text) = text {
                        notes.push(Token::Data(text.of(parser.held(), input).unwrap().to_vec()));
                    }
                }
            }
        }
    }

    #[test]
    fn identification_and_banner_lines_roundtrip_across_boundaries() -> Result<(), Error> {
        for software in ["example", "a_1.2", "long.version"] {
            for (protocol, comment) in [
                ("2.0", None),
                ("1.99", Some("")),
                ("2.0", Some("π comments")),
            ] {
                let mut source = Vec::new();
                let protocol = Text::input(field(&mut source, 0, protocol.as_bytes()));
                let software = Text::input(field(&mut source, 0, software.as_bytes()));
                let comments =
                    comment.map(|text| Text::input(field(&mut source, 0, text.as_bytes())));
                let value = Line::Version(Identification {
                    protocol,
                    software,
                    comments,
                });
                let wire = drive::emit_in(Lines::emitter(&value, &[], &source)?, 4096);
                for size in [1, 2, 7, 4096] {
                    assert_eq!(
                        drive::emit_in(Lines::emitter(&value, &[], &source)?, size),
                        wire
                    );
                }
                let found = drive::same_however_cut(Lines::new, &wire, note_line)?;
                let mut expected = Vec::new();
                note_line(&Lines::new(), &source, value, true, &mut expected);
                expected.retain(|token| !matches!(token, Token::Data(data) if data.is_empty()));
                assert_eq!(found, expected);
                let text = core::str::from_utf8(&wire[..wire.len() - 2]).unwrap();
                let independent: arch::id::Id = text.parse().unwrap();
                assert_eq!(
                    independent.protoversion.as_bytes(),
                    protocol.of(&[], &source).unwrap()
                );
                assert_eq!(
                    independent.softwareversion.as_bytes(),
                    software.of(&[], &source).unwrap()
                );
                assert_eq!(
                    independent.comments.as_ref().map(|text| text.as_bytes()),
                    comments.map(|text| text.of(&[], &source).unwrap())
                );
            }
        }
        for text in [&b""[..], &b"welcome"[..], &b"server text"[..]] {
            let value = Line::Banner(Text::input(Span {
                start: 0,
                end: text.len(),
            }));
            let wire = drive::emit_in(Lines::emitter(&value, &[], text)?, 7);
            drive::same_however_cut(Lines::new, &wire, note_line)?;
        }
        Ok(())
    }

    #[test]
    fn identification_limits_and_version_components_follow_the_specification() {
        for line in [
            &b"SSH-2.0-\r\n"[..],
            b"SSH-3.0-example\r\n",
            b"SSH-2.0-soft-ware\r\n",
            b"SSH-2.0-\xff\r\n",
            b"SSH-2.0-a\0b\r\n",
            b"SSH-2.0-a\rb\n",
        ] {
            assert!(Lines::new().feed(line).is_err());
        }
        for version in [&b"SSH-2.0-example\n"[..], &b"SSH-1.99-example\n"[..]] {
            assert!(matches!(
                Lines::new().feed(version),
                Ok((_, Fed::Last(Line::Version(_))))
            ));
        }
        let mut line = b"SSH-2.0-".to_vec();
        line.resize(MAX_VERSION_LINE - 2, b'a');
        line.extend_from_slice(b"\r\n");
        assert!(Lines::new().feed(&line).is_ok());
        line.insert(8, b'a');
        assert!(Lines::new().feed(&line).is_err());
    }

    #[test]
    fn views_expose_transport_fields_and_cut_line_fields() -> Result<(), Error> {
        for (message, source) in messages() {
            let wire = drive::emit_in(Message::emitter(&message, &source)?, 7);
            let mut tree = Tree::default();
            fictionet_codec::view::read(&mut Message::parser(), &wire, 0, &mut tree)?;
            tree.closed();
            assert!(
                tree.leaves
                    .iter()
                    .all(|leaf| !matches!(leaf.value, Kept::Missing))
            );
        }
        let line = b"SSH-2.0-example comments\r\n";
        for cut in 0..line.len() {
            let mut parser = Lines::new();
            parser.feed(&line[..cut])?;
            let (_, Fed::Last(value)) = parser.feed(&line[cut..])? else {
                panic!("line ends in second input");
            };
            let mut tree = Tree::default();
            parser.show(
                &value,
                Place {
                    input: line,
                    fed: cut,
                    at: Span {
                        start: 0,
                        end: line.len(),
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
        Ok(())
    }
}
