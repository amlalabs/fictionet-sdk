//! SSH identification, banners, and transport messages.
//!
//! Includes DISCONNECT, IGNORE,
//! UNIMPLEMENTED, DEBUG, `SERVICE_REQUEST`, `SERVICE_ACCEPT`, KEXINIT and NEWKEYS.
//! RFC 4253 sections 4 through 7, 10 and 11; its field encodings are the
//! SSH architecture data types referenced by that specification.
//!
//! Layout payload spans count from the outer message's first byte. Readers
//! retain no payload; the caller retains the input if it needs those bytes.
//! Cookies are supplied by the caller, which is
//! responsible for randomness.

use core::marker::PhantomData;

use fictionet_codec::emit::{PutArray, PutBytes, PutUint, room};
use fictionet_codec::layout::{Layout, span_at};
use fictionet_codec::parse::Span;
use fictionet_codec::parse::{Be, Bytewise, Uint, UintError};
use fictionet_codec::view::{Name, Place, Value, View};
use fictionet_codec::{Emit, Fed, Flaw, Parse, layout};
use fictionet_core::Piece;
use fictionet_core::{SM, Source, Time};

pub mod authentication;
pub mod exchange;

/// Default TCP port for SSH.
pub const PORT: u16 = 22;
/// Maximum identification line length in bytes, including its terminator.
pub const MAX_VERSION_LINE: usize = 255;
/// Maximum banner line length in bytes.
pub const MAX_BANNER_LINE: usize = 1024;
/// Maximum number of banner lines accepted during version exchange.
pub const MAX_BANNER_LINES: usize = 1024;
/// Minimum packet alignment in bytes.
pub const BLOCK: usize = 8;
/// Minimum number of padding bytes in a binary packet.
pub const MIN_PADDING: u8 = 4;
/// Maximum supported unencrypted packet length in bytes.
pub const MAX_PACKET: usize = 35000;
/// Maximum packet length field value, excluding that field itself.
pub const MAX_PACKET_LENGTH: u32 = (MAX_PACKET - 4) as u32;
/// Maximum supported payload length in bytes.
pub const MAX_PAYLOAD: usize = 32768;
/// Minimum unencrypted packet length in bytes.
pub const MIN_PACKET: usize = 16;
/// Maximum byte length of one protocol name.
pub const MAX_NAME: usize = 64;
/// Maximum byte length of a name list in key exchange.
pub const MAX_NAME_LIST: usize = MAX_PAYLOAD - KEXINIT_FIXED;
/// Maximum byte length of diagnostic text in a packet.
pub const MAX_TEXT: usize = MAX_PAYLOAD - DEBUG_FIXED;
const KEXINIT_FIXED: usize = 1 + 16 + 10 * 4 + 1 + 4;
const DEBUG_FIXED: usize = 1 + 1 + 4 + 4;
const DISCONNECT_FIXED: usize = 1 + 4 + 4 + 4;
/// Maximum byte length of an ignore message's data field.
pub const MAX_DATA: usize = MAX_PAYLOAD - 5;

/// SSH transport message numbers.
pub mod msg {
    /// Ends the connection with a reason.
    pub const DISCONNECT: u8 = 1;
    /// Carries bytes the receiver discards.
    pub const IGNORE: u8 = 2;
    /// Rejects an unrecognized message by sequence number.
    pub const UNIMPLEMENTED: u8 = 3;
    /// Carries diagnostic text.
    pub const DEBUG: u8 = 4;
    /// Requests a named service.
    pub const SERVICE_REQUEST: u8 = 5;
    /// Accepts the requested service.
    pub const SERVICE_ACCEPT: u8 = 6;
    /// Starts algorithm negotiation.
    pub const KEXINIT: u8 = 20;
    /// Signals that subsequent packets use the new keys.
    pub const NEWKEYS: u8 = 21;
}

/// Failures reading or writing SSH wire structures.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// A field could not be parsed or emitted.
    Shape(Flaw),
    /// A packet or field has an invalid length.
    Length,
    /// The packet padding is invalid.
    Padding,
    /// An identification line has an invalid version or software string.
    Version,
    /// A line contains an invalid character or line ending.
    Line,
    /// A string contains invalid UTF-8.
    Utf8,
    /// A protocol name, name list, or language tag is invalid.
    Name,
    /// A multiple-precision integer has an invalid encoding or value.
    Mpint,
    /// A reserved field to be written has a value other than the one a
    /// sender must write.
    Reserved,
}

impl From<Flaw> for Error {
    fn from(flaw: Flaw) -> Self {
        Self::Shape(flaw)
    }
}

impl From<UintError> for Error {
    fn from(error: UintError) -> Self {
        Self::Shape(error.into())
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
    const fn new(kind: Content) -> Self {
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

    const fn finish_name(&self) -> Result<(), Error> {
        if self.name_len == 0
            || (matches!(self.kind, Content::Language | Content::Languages) && self.part_len == 0)
            || (matches!(self.kind, Content::Name | Content::Names) && self.last == b'@')
        {
            Err(Error::Name)
        } else {
            Ok(())
        }
    }

    const fn finish(&self) -> Result<(), Error> {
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
    const fn new(kind: Content, limit: usize) -> Self {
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
        self.finish_byte()
    }

    fn finish_byte(&mut self) -> Result<(), Error> {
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

    /// Takes the content octets in `bytes` up to the end of the string at
    /// once: binary content is counted, and every other kind is checked
    /// with the rules `byte` applies, a plain run
    /// (`ContentState::plain_run`) or an octet at a time. The last octet
    /// goes through `byte`, which ends the string when it is the last one.
    fn run(&mut self, bytes: &[u8]) -> usize {
        if self.full() || self.header != 4 {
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
        if self.state.kind == Content::Binary {
            self.state.count = self.state.count.saturating_add(before.len());
        } else {
            let mut at = 0usize;
            while at < before.len() {
                let Some(rest) = before.get(at..) else {
                    break;
                };
                at = at.saturating_add(self.state.plain_run(rest));
                let Some(&byte) = before.get(at) else {
                    break;
                };
                at = at.saturating_add(1);
                if let Err(error) = self.state.advance_byte(byte) {
                    self.state.result = Err(error);
                    self.done = true;
                    self.out = Some(Err(error));
                    return at;
                }
            }
        }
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
    ($description:literal, $name:ident, $kind:ident, $limit:expr) => {
        #[doc = $description]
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

string_type!(
    "Length-prefixed binary string.",
    Octets,
    Binary,
    MAX_PAYLOAD
);
string_type!("Length-prefixed UTF-8 string.", Utf8, Utf8, MAX_TEXT);
string_type!(
    "Length-prefixed protocol name.",
    ServiceName,
    Name,
    MAX_NAME
);
string_type!(
    "Length-prefixed list of comma-separated protocol names.",
    NameList,
    Names,
    MAX_NAME_LIST
);
string_type!(
    "Length-prefixed language tag.",
    Language,
    Language,
    MAX_NAME_LIST
);
string_type!(
    "Length-prefixed list of comma-separated language tags.",
    Languages,
    Languages,
    MAX_NAME_LIST
);
string_type!(
    "Length-prefixed signed multiple-precision integer.",
    Mpint,
    Mpint,
    MAX_PAYLOAD
);

/// The KEXINIT reserved uint32 (RFC 4253 section 7.1).
///
/// The field is "0 (reserved for future extension)". A sender writes 0; a
/// receiver takes any value and keeps it, so the parser is a plain uint32
/// and only the emitter refuses a nonzero word.
pub struct Reserved;

impl<'a> Layout<'a> for Reserved {
    type Value = u32;
    type Error = Error;
    type Parser = Uint<4, Be, u32>;
    type Emitter = PutUint<4, Be>;
    const EMPTY: u32 = 0;
    fn parser() -> Self::Parser {
        Uint::new()
    }
    fn emitter(value: &u32, _: &'a [u8]) -> Result<Self::Emitter, Error> {
        if *value != 0 {
            return Err(Error::Reserved);
        }
        Ok(PutUint::new(0))
    }
    fn size(_: &u32) -> usize {
        4
    }
    fn shifted(value: u32, _: usize) -> Result<u32, Flaw> {
        Ok(value)
    }
    fn show<V: View>(value: &u32, name: Name, at: usize, _: &[u8], view: &mut V) {
        view.field(name, span_at(at, 4), Value::Number(u128::from(*value)));
    }
    #[inline]
    fn read(bytes: &[u8]) -> Option<(u32, usize)> {
        Uint::<4, Be, u32>::read(bytes)
    }
}

layout! {
    /// One SSH byte.
    pub struct Byte {
        /// Unsigned octet.
        value: u8,
    }
}
// SSH booleans accept every nonzero byte as true. Retaining the byte also
// allows a packet view to show its original representation.
layout! {
    /// Wire boolean retaining its original byte.
    pub struct Boolean {
        /// Zero is false and any nonzero value is true.
        value: u8,
    }
}
layout! {
    /// Four-byte unsigned SSH integer.
    pub struct Uint32 {
        /// Decoded integer value.
        value: u32 be,
    }
}
layout! {
    /// Eight-byte unsigned SSH integer.
    pub struct Uint64 {
        /// Decoded integer value.
        value: u64 be,
    }
}

layout! {
    /// Reason code carried by a disconnect message.
    pub enum DisconnectReason: u32 be {
        /// The remote host is denied access.
        HostNotAllowedToConnect([u8; 0]) = 1,
        /// The peer violated the protocol.
        ProtocolError([u8; 0]) = 2,
        /// Key exchange failed.
        KeyExchangeFailed([u8; 0]) = 3,
        /// Message authentication failed.
        MacError([u8; 0]) = 5,
        /// Decompression failed.
        CompressionError([u8; 0]) = 6,
        /// The requested service is unavailable.
        ServiceNotAvailable([u8; 0]) = 7,
        /// The protocol version is unsupported.
        ProtocolVersionNotSupported([u8; 0]) = 8,
        /// The server host key could not be verified.
        HostKeyNotVerifiable([u8; 0]) = 9,
        /// The connection was lost.
        ConnectionLost([u8; 0]) = 10,
        /// The application closed the connection.
        ByApplication([u8; 0]) = 11,
        /// The server cannot accept another connection.
        TooManyConnections([u8; 0]) = 12,
        /// The user canceled authentication.
        AuthCancelledByUser([u8; 0]) = 13,
        /// No authentication method remains available.
        NoMoreAuthMethodsAvailable([u8; 0]) = 14,
        /// The server rejects the supplied user name.
        IllegalUserName([u8; 0]) = 15,
        _ => Other([u8; 0]),
    }
}

layout! {
    /// Opaque body of an unrecognized message.
    pub struct Unknown else Error {
        /// Remaining bytes after the message tag.
        data: bytes where { data.len() < MAX_PAYLOAD, else Error::Length },
    }
}
layout! {
    /// Ends the connection with a reason and diagnostic text.
    pub struct Disconnect else Error {
        /// Protocol disconnect reason code.
        reason: DisconnectReason,
        /// Human-readable diagnostic text.
        description: Utf8,
        /// Language tag for the description.
        language: Language where {
            DISCONNECT_FIXED.saturating_add(description.len()).saturating_add(language.len()) <= MAX_PAYLOAD,
            else Error::Length
        },
    }
}
layout! {
    /// Message carrying bytes that the receiver discards.
    pub struct Ignore else Error {
        /// Opaque bytes to ignore.
        data: Octets where { data.len() <= MAX_DATA, else Error::Length },
    }
}
layout! {
    /// Response to an unrecognized SSH message.
    pub struct Unimplemented {
        /// Sequence number of the unrecognized packet.
        sequence: u32 be,
    }
}
layout! {
    /// Diagnostic message from the peer.
    pub struct Debug else Error {
        /// Whether the recipient should display the message.
        always_display: Boolean,
        /// Diagnostic text.
        message: Utf8,
        /// Language tag for the message.
        language: Language where {
            DEBUG_FIXED.saturating_add(message.len()).saturating_add(language.len()) <= MAX_PAYLOAD,
            else Error::Length
        },
    }
}
layout! {
    /// Requests that the peer start a named service.
    pub struct ServiceRequest else Error {
        /// SSH service to start.
        name: ServiceName,
    }
}
layout! {
    /// Confirms that the requested service can start.
    pub struct ServiceAccept else Error {
        /// Name of the accepted service.
        name: ServiceName,
    }
}
layout! {
    /// Preferences used to negotiate algorithms for a key exchange.
    pub struct KexInit else Error {
        /// Random cookie.
        cookie: [u8; 16],
        /// Key exchange algorithms in preference order.
        kex_algorithms: NameList where { !kex_algorithms.is_empty(), else Error::Name },
        /// Server host-key algorithms in preference order.
        server_host_key_algorithms: NameList where { !server_host_key_algorithms.is_empty(), else Error::Name },
        /// Client-to-server ciphers.
        encryption_client_to_server: NameList where { !encryption_client_to_server.is_empty(), else Error::Name },
        /// Server-to-client ciphers.
        encryption_server_to_client: NameList where { !encryption_server_to_client.is_empty(), else Error::Name },
        /// Client-to-server MAC algorithms.
        mac_client_to_server: NameList where { !mac_client_to_server.is_empty(), else Error::Name },
        /// Server-to-client MAC algorithms.
        mac_server_to_client: NameList where { !mac_server_to_client.is_empty(), else Error::Name },
        /// Client-to-server compression algorithms.
        compression_client_to_server: NameList where { !compression_client_to_server.is_empty(), else Error::Name },
        /// Server-to-client compression algorithms.
        compression_server_to_client: NameList where { !compression_server_to_client.is_empty(), else Error::Name },
        /// Client-to-server language preferences.
        languages_client_to_server: Languages,
        /// Server-to-client language preferences.
        languages_server_to_client: Languages,
        /// Whether the sender followed with a guessed first key exchange packet.
        first_kex_packet_follows: Boolean,
        /// Reserved word: read whatever the sender wrote, written only as zero.
        reserved: Reserved where {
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
/// The wire type `L`, with its parser built when the parser is first used.
/// `Message` holds a parser for each message and reads one of them, so the
/// parsers of the others are never built.
pub struct Later<L>(PhantomData<L>);

/// The parser of [`Later`], over `L`'s parser `P`. `Waiting` stands for
/// `P` as `Layout::parser` gives it: each method on it builds that parser
/// and does what the built parser does.
pub enum LaterParser<L, P> {
    /// Not built yet.
    Waiting(PhantomData<L>),
    /// Built, and reading.
    Reading(P),
}

impl<L, P> Bytewise for LaterParser<L, P>
where
    L: Layout<'static, Parser = P>,
    P: Parse<Out = L::Value> + Bytewise,
{
    fn full(&self) -> bool {
        match self {
            Self::Waiting(_) => L::parser().full(),
            Self::Reading(parser) => parser.full(),
        }
    }
    fn byte(&mut self, byte: u8) {
        match self {
            Self::Reading(parser) => parser.byte(byte),
            Self::Waiting(_) => {
                let mut parser = L::parser();
                parser.byte(byte);
                *self = Self::Reading(parser);
            }
        }
    }
    fn run(&mut self, bytes: &[u8]) -> usize {
        match self {
            Self::Reading(parser) => parser.run(bytes),
            Self::Waiting(_) => {
                let mut parser = L::parser();
                let taken = parser.run(bytes);
                *self = Self::Reading(parser);
                taken
            }
        }
    }
}
impl<L, P> SM<u8> for LaterParser<L, P>
where
    L: Layout<'static, Parser = P>,
    P: Parse<Out = L::Value> + Bytewise,
{
    fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        fictionet_codec::parse::pull(self, now, inputs)
    }
}
impl<L, P> Source<Result<Fed<L::Value>, P::Error>> for LaterParser<L, P>
where
    L: Layout<'static, Parser = P>,
    P: Parse<Out = L::Value> + Bytewise,
{
    fn next(&mut self) -> Option<Result<Fed<L::Value>, P::Error>> {
        match self {
            Self::Reading(parser) => parser.next(),
            Self::Waiting(_) => {
                let mut parser = L::parser();
                let out = parser.next();
                *self = Self::Reading(parser);
                out
            }
        }
    }
}
impl<L, P> Parse for LaterParser<L, P>
where
    L: Layout<'static, Parser = P>,
    P: Parse<Out = L::Value> + Bytewise,
{
    type Out = L::Value;
    type Error = P::Error;
    fn end(&mut self) -> Result<(), P::Error> {
        match self {
            Self::Reading(parser) => parser.end(),
            Self::Waiting(_) => {
                let mut parser = L::parser();
                let ended = parser.end();
                *self = Self::Reading(parser);
                ended
            }
        }
    }
    fn reset(&mut self) {
        *self = Self::Waiting(PhantomData);
    }
    fn show<V: View>(&self, found: &L::Value, place: Place<'_>, view: &mut V) {
        match self {
            Self::Waiting(_) => L::parser().show(found, place, view),
            Self::Reading(parser) => parser.show(found, place, view),
        }
    }
}

impl<'a, L> Layout<'a> for Later<L>
where
    L: Copy + for<'b> Layout<'b, Value = L, Error = Error>,
{
    type Value = L;
    type Error = Error;
    type Parser = LaterParser<L, <L as Layout<'static>>::Parser>;
    type Emitter = <L as Layout<'a>>::Emitter;
    const EMPTY: L = <L as Layout<'static>>::EMPTY;
    fn parser() -> Self::Parser {
        LaterParser::Waiting(PhantomData)
    }
    fn emitter(value: &L, bytes: &'a [u8]) -> Result<Self::Emitter, Error> {
        <L as Layout<'a>>::emitter(value, bytes)
    }
    fn size(value: &L) -> usize {
        <L as Layout<'static>>::size(value)
    }
    fn shifted(value: L, by: usize) -> Result<L, Flaw> {
        <L as Layout<'static>>::shifted(value, by)
    }
    fn show<V: View>(value: &L, name: Name, at: usize, bytes: &[u8], view: &mut V) {
        <L as Layout<'static>>::show(value, name, at, bytes, view);
    }
    #[inline]
    fn read(bytes: &[u8]) -> Option<(L, usize)> {
        <L as Layout<'static>>::read(bytes)
    }
}

layout! {
    /// Transport messages identified by their first octet.
    pub enum Message: u8 else Error {
        /// Ends the connection with a reason.
        Disconnect(Later<Disconnect>) = 1,
        /// Carries opaque bytes for the receiver to ignore.
        Ignore(Later<Ignore>) = 2,
        /// Indicates that the receiver did not implement a message.
        Unimplemented(Unimplemented) = 3,
        /// Carries diagnostic text.
        Debug(Later<Debug>) = 4,
        /// Requests a named service.
        ServiceRequest(Later<ServiceRequest>) = 5,
        /// Accepts a named service.
        ServiceAccept(Later<ServiceAccept>) = 6,
        /// Starts algorithm negotiation.
        KexInit(Later<KexInit>) = 20,
        /// Signals the switch to the negotiated keys.
        NewKeys([u8; 0]) = 21,
        _ => Other(Later<Unknown>),
    }
}

/// The spans making up the identification line.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Identification {
    /// Version of the SSH protocol.
    pub protocol: Span,
    /// The peer's software version string.
    pub software: Span,
    /// Optional trailing text, excluding its leading space.
    pub comments: Option<Span>,
}

/// One line preceding the SSH binary packet stream.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Line {
    /// Server banner bytes excluding the line terminator.
    Banner(Span),
    /// Protocol identification with its field spans.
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
    /// Starts an incremental reader for one line.
    #[must_use]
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

    /// Creates an emitter for a banner or identification line.
    ///
    /// # Errors
    ///
    /// Returns an error if a span falls outside `input`, a field is invalid,
    /// or the line exceeds its length limit.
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
                let (span, space_len) = Self::comment_span(id.comments);
                let comments = span.of(input).ok_or(Flaw::Short)?;
                if !line_text(comments) {
                    return Err(Error::Version);
                }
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
    const fn comment_span(comments: Option<Span>) -> (Span, usize) {
        match comments {
            Some(span) => (span, 1usize),
            None => (Span::EMPTY, 0usize),
        }
    }

    const fn check_length(&self, at: usize) -> Result<(), Error> {
        if self.used > MAX_BANNER_LINE
            || (at >= 4 && self.identification && self.used > MAX_VERSION_LINE)
        {
            return Err(Error::Length);
        }
        Ok(())
    }

    fn finish_line(&mut self, at: usize) -> Result<(), Error> {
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
        Ok(())
    }

    fn advance_byte(&mut self, byte: u8) -> Result<(), Error> {
        let at = self.used;
        self.used = self.used.checked_add(1).ok_or(Error::Length)?;
        self.check_length(at)?;
        if byte == b'\n' {
            return self.finish_line(at);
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
                } else if !crate::ident::version_character(byte) {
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
                view.field(Name::Is("protocol"), protocol, place.bytes(protocol));
                view.field(Name::Is("software"), software, place.bytes(software));
                show_line_comments(id.comments, place, view);
                view.close();
            }
        }
    }
}

fn show_line_comments<V: View>(comments: Option<Span>, place: Place<'_>, view: &mut V) {
    if let Some(span) = comments {
        let at = span_at(place.at.start.saturating_add(span.start), span.len());
        view.field(Name::Is("comments"), at, place.bytes(at));
    }
}

/// Incremental emitter for a banner or identification line.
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
    /// Takes the octets at the start of `bytes` that `advance_byte` takes
    /// without an error, for the kinds whose octets need no lookahead:
    /// ASCII outside a UTF-8 character, and every octet of a protocol name
    /// or name-list. It stops before an octet `advance_byte` would refuse or
    /// that this run does not take, and leaves the state `advance_byte`
    /// leaves after the octets it took.
    fn plain_run(&mut self, bytes: &[u8]) -> usize {
        let mut at = 0usize;
        match self.kind {
            Content::Utf8 if self.continuation == 0 => {
                while at < bytes.len() {
                    let Some(&byte) = bytes.get(at) else {
                        break;
                    };
                    if byte >= 0x80 {
                        break;
                    }
                    at = at.saturating_add(1);
                }
            }
            Content::Name | Content::Names => {
                let mut name_len = self.name_len;
                let mut domain = self.at;
                let mut last = self.last;
                while at < bytes.len() {
                    let Some(&byte) = bytes.get(at) else {
                        break;
                    };
                    if byte == b',' {
                        if self.kind != Content::Names || name_len == 0 || last == b'@' {
                            break;
                        }
                        name_len = 0;
                        domain = false;
                    } else {
                        if !(0x21..=0x7e).contains(&byte) || name_len >= MAX_NAME {
                            break;
                        }
                        if byte == b'@' {
                            if domain || name_len == 0 {
                                break;
                            }
                            domain = true;
                        }
                        name_len = name_len.saturating_add(1);
                    }
                    last = byte;
                    at = at.saturating_add(1);
                }
                self.name_len = name_len;
                self.at = domain;
                self.last = last;
            }
            _ => {}
        }
        match bytes.get(at.saturating_sub(1)) {
            Some(&last) if at != 0 => {
                self.last = last;
                self.count = self.count.saturating_add(at);
            }
            _ => {}
        }
        at
    }

    fn utf8_byte(&mut self, byte: u8) -> Result<(), Error> {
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
        Ok(())
    }

    fn advance_byte(&mut self, byte: u8) -> Result<(), Error> {
        match self.kind {
            Content::Binary => {}
            Content::Utf8 => self.utf8_byte(byte)?,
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
        self.finish_byte(byte)
    }

    fn finish_byte(&mut self, byte: u8) -> Result<(), Error> {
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
                    usize::try_from(input.position()).expect("test offset fits usize"),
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

    pub use crate::drive::{property, read};

    pub fn string(bytes: &[u8]) -> Vec<u8> {
        let mut wire = (u32::try_from(bytes.len()).expect("test string length fits u32"))
            .to_be_bytes()
            .to_vec();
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
        add_kex_messages(&mut all);
        all.push((Message::NewKeys([]), Vec::new()));
        for number in [0, 30, 255] {
            let mut source = Vec::new();
            let data = field(&mut source, 1, b"opaque");
            all.push((Message::Other(number, Unknown { data }), source));
        }
        all
    }

    fn add_kex_messages(all: &mut Vec<(Message, Vec<u8>)>) {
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
    }

    fn invalid_field<'wire, L: Layout<'wire, Error = Error>>(data: &[u8], error: Error)
    where
        L::Value: core::fmt::Debug + PartialEq,
    {
        let wire = string(data);
        for cut in 0..=wire.len() {
            let chunks: [&[u8]; 2] = wire.split_at(cut).into();
            assert_eq!(
                drive::run(L::parser(), &chunks).map_err(Into::into),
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

    /// `ReadOctets::run` takes a string's content in runs; fed one octet at a
    /// time the same parser takes it through `byte`. Both give the same
    /// result for every content kind, valid or not.
    fn reads_alike<'wire, L: Layout<'wire, Error = Error>>(data: &[u8])
    where
        L::Value: core::fmt::Debug + PartialEq,
    {
        let wire = string(data);
        let octets: Vec<&[u8]> = wire.chunks(1).collect();
        assert_eq!(
            drive::run(L::parser(), &[&wire]).map_err(Into::<Error>::into),
            drive::run(L::parser(), &octets).map_err(Into::<Error>::into),
            "a string reads the same whole and an octet at a time"
        );
    }

    #[test]
    fn strings_read_alike_whole_and_an_octet_at_a_time() {
        let long_name = [b'a'; MAX_NAME];
        let longer_name = [b'a'; MAX_NAME + 1];
        let mut listed = long_name.to_vec();
        listed.push(b',');
        listed.extend_from_slice(&longer_name);
        let contents: [&[u8]; 22] = [
            b"",
            b"plain text",
            "caf\u{e9} \u{2603} \u{1f600}".as_bytes(),
            b"ascii then \xc3\xa9 then ascii",
            b"\xc3",
            b"\xe0\x80\x80",
            b"\xed\xa0\x80",
            b"\xf4\x90\x80\x80",
            b"text\x80",
            b"a",
            b"a,b",
            b"a@b.example,c",
            b"a@b@c",
            b"a,,b",
            b"@a",
            b"a@",
            b"a,",
            b"two names",
            b"\x7f",
            &long_name,
            &longer_name,
            &listed,
        ];
        for data in contents {
            reads_alike::<Octets>(data);
            reads_alike::<Utf8>(data);
            reads_alike::<ServiceName>(data);
            reads_alike::<NameList>(data);
            reads_alike::<Language>(data);
            reads_alike::<Languages>(data);
            reads_alike::<Mpint>(data);
        }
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
    fn key_exchange_requires_algorithms_and_sends_a_zero_reserved_word() -> Result<(), Error> {
        for (message, source) in messages() {
            if let Message::KexInit(mut value) = message {
                let mut wire = drive::emit_in(Message::emitter(&message, &source)?, 7);
                if let Some(last) = wire.last_mut() {
                    *last = 1;
                }
                assert!(matches!(
                    read(Message::parser(), &wire),
                    Ok(Message::KexInit(KexInit { reserved: 1, .. }))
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
            wire.extend_from_slice(
                &(u32::try_from(extra).expect("test case length fits u32")).to_be_bytes(),
            );
            wire.extend(source.iter().take(extra));
            assert_eq!(read(Message::parser(), &wire).is_ok(), extra == 0);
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
            let value = (*whole.first().ok_or(Flaw::Cut)?).found();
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
                _ => panic!("emission preserves the line kind"),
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
