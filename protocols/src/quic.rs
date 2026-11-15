//! QUIC integers, packet headers, frames, transport parameters and opaque
//! address tokens: RFC 8999, RFC 9000 sections 16 to 20, and RFC 9369.
//! Header protection and payload protection are removed before parsing.
//! Payload spans refer to the complete message, as in declared layouts.

use fictionet_codec::emit::{PutArray, PutBytes, PutUint};
use fictionet_codec::layout::{Layout, List, ListOf, span_at};
use fictionet_codec::parse::{Be, Seq, Span, rest};
use fictionet_codec::view::{Name, Place, Show, Value, View};
use fictionet_codec::{Emit, Fed, Flaw, Parse, layout};

pub const PORT: u16 = 443;
pub const VERSION_1: u32 = 0x0000_0001;
pub const VERSION_2: u32 = 0x6b33_43cf;
pub const VERSION_NEGOTIATION: u32 = 0;
pub const MAX_VARINT: u64 = (1 << 62) - 1;
pub const MAX_CID_LEN: usize = 20;
pub const MAX_ANY_CID_LEN: usize = 255;
pub const MAX_DATAGRAM: usize = 65_527;
pub const MAX_PAYLOAD: usize = MAX_DATAGRAM;
pub const MAX_FRAMES: usize = 1024;
pub const MAX_ACK_RANGES: usize = 1024;
pub const MAX_COALESCED: usize = 16;
pub const MAX_STREAM_COUNT: u64 = 1 << 60;
pub const RESET_TOKEN_LEN: usize = 16;
pub const RETRY_TAG_LEN: usize = 16;
pub const MAX_REASSEMBLY: usize = 65_536;

pub mod frame_type {
    pub const PADDING: u64 = 0x00;
    pub const PING: u64 = 0x01;
    pub const ACK: u64 = 0x02;
    pub const ACK_ECN: u64 = 0x03;
    pub const RESET_STREAM: u64 = 0x04;
    pub const STOP_SENDING: u64 = 0x05;
    pub const CRYPTO: u64 = 0x06;
    pub const NEW_TOKEN: u64 = 0x07;
    pub const STREAM: u64 = 0x08;
    pub const STREAM_OFF: u64 = 0x04;
    pub const STREAM_LEN: u64 = 0x02;
    pub const STREAM_FIN: u64 = 0x01;
    pub const MAX_DATA: u64 = 0x10;
    pub const MAX_STREAM_DATA: u64 = 0x11;
    pub const MAX_STREAMS_BIDI: u64 = 0x12;
    pub const MAX_STREAMS_UNI: u64 = 0x13;
    pub const DATA_BLOCKED: u64 = 0x14;
    pub const STREAM_DATA_BLOCKED: u64 = 0x15;
    pub const STREAMS_BLOCKED_BIDI: u64 = 0x16;
    pub const STREAMS_BLOCKED_UNI: u64 = 0x17;
    pub const NEW_CONNECTION_ID: u64 = 0x18;
    pub const RETIRE_CONNECTION_ID: u64 = 0x19;
    pub const PATH_CHALLENGE: u64 = 0x1a;
    pub const PATH_RESPONSE: u64 = 0x1b;
    pub const CONNECTION_CLOSE: u64 = 0x1c;
    pub const CONNECTION_CLOSE_APP: u64 = 0x1d;
    pub const HANDSHAKE_DONE: u64 = 0x1e;
}

pub mod error_code {
    pub const NO_ERROR: u64 = 0x00;
    pub const INTERNAL_ERROR: u64 = 0x01;
    pub const CONNECTION_REFUSED: u64 = 0x02;
    pub const FLOW_CONTROL_ERROR: u64 = 0x03;
    pub const STREAM_LIMIT_ERROR: u64 = 0x04;
    pub const STREAM_STATE_ERROR: u64 = 0x05;
    pub const FINAL_SIZE_ERROR: u64 = 0x06;
    pub const FRAME_ENCODING_ERROR: u64 = 0x07;
    pub const TRANSPORT_PARAMETER_ERROR: u64 = 0x08;
    pub const CONNECTION_ID_LIMIT_ERROR: u64 = 0x09;
    pub const PROTOCOL_VIOLATION: u64 = 0x0a;
    pub const INVALID_TOKEN: u64 = 0x0b;
    pub const APPLICATION_ERROR: u64 = 0x0c;
    pub const CRYPTO_BUFFER_EXCEEDED: u64 = 0x0d;
    pub const KEY_UPDATE_ERROR: u64 = 0x0e;
    pub const AEAD_LIMIT_REACHED: u64 = 0x0f;
    pub const NO_VIABLE_PATH: u64 = 0x10;
    pub const CRYPTO_ERROR: u64 = 0x0100;
}

pub use self::varint::{Integer, PutInteger, VarInt, varint_len};

/// The variable-length integer of RFC 9000 section 16: one, two, four or
/// eight bytes, the top two bits of the first saying which.
mod varint {
    use super::MAX_VARINT;
    use fictionet_codec::layout::{Layout, span_at};
    use fictionet_codec::view::{Name, Place, Show, Value, View};
    use fictionet_codec::{Emit, Fed, Flaw, Parse};

    /// An integer retains its width because all four encodings are legal,
    /// including longer encodings of small values. Views retain their places.
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub struct VarInt {
        pub value: u64,
        pub width: u8,
    }

    pub const fn varint_len(value: u64) -> Option<usize> {
        match value {
            0..=0x3f => Some(1),
            0x40..=0x3fff => Some(2),
            0x4000..=0x3fff_ffff => Some(4),
            0x4000_0000..=MAX_VARINT => Some(8),
            _ => None,
        }
    }

    impl VarInt {
        /// The integer in the shortest width that holds `value`.
        pub fn new(value: u64) -> Result<Self, Flaw> {
            Ok(Self {
                value,
                width: varint_len(value).ok_or(Flaw::Size)? as u8,
            })
        }

        /// Whether the width is one of the four RFC 9000 has, and holds the
        /// value under the two bits that say the width.
        pub(super) fn valid(self) -> bool {
            match self.width {
                1 => self.value < 1 << 6,
                2 => self.value < 1 << 14,
                4 => self.value < 1 << 30,
                8 => self.value < 1 << 62,
                _ => false,
            }
        }
    }

    impl TryFrom<VarInt> for usize {
        type Error = Flaw;
        fn try_from(value: VarInt) -> Result<Self, Flaw> {
            usize::try_from(value.value).map_err(|_| Flaw::Size)
        }
    }

    /// Reads one integer: the top two bits of its first byte say how many
    /// bytes it has.
    #[derive(Clone, Copy, Debug, Default)]
    pub struct Integer {
        value: u64,
        have: u8,
        width: u8,
        given: bool,
    }

    impl Integer {
        /// Takes the next byte of the integer. Gives the integer if the byte
        /// ends it.
        #[inline]
        fn take(&mut self, byte: u8) -> Option<VarInt> {
            if self.have == 0 {
                self.width = 1 << (byte >> 6);
                self.value = u64::from(byte & 0x3f);
            } else {
                self.value = (self.value << 8) | u64::from(byte);
            }
            self.have = self.have.saturating_add(1);
            if self.have != self.width {
                return None;
            }
            self.given = true;
            Some(VarInt {
                value: self.value,
                width: self.width,
            })
        }

        /// Reads from the start of `input`, up to the byte that ends the
        /// integer.
        #[inline]
        fn read(&mut self, input: &[u8]) -> (usize, Fed<VarInt>) {
            if self.given {
                return (0, Fed::Nothing);
            }
            let mut used = 0usize;
            for &byte in input {
                used = used.saturating_add(1);
                if let Some(found) = self.take(byte) {
                    return (used, Fed::Last(found));
                }
            }
            (used, Fed::Nothing)
        }
    }

    impl Parse for Integer {
        type Out<'a> = VarInt;
        type Error = Flaw;
        fn feed(&mut self, input: &[u8]) -> Result<(usize, Fed<VarInt>), Flaw> {
            Ok(self.read(input))
        }
        fn end(&mut self) -> Result<Option<VarInt>, Flaw> {
            if self.have == 0 || self.given {
                Ok(None)
            } else {
                Err(Flaw::Cut)
            }
        }
        fn reset(&mut self) {
            *self = Self::default();
        }
    }

    impl Show for Integer {
        fn show<V: View>(&self, found: &VarInt, place: Place<'_>, view: &mut V) {
            view.field(
                Name::Is("integer"),
                place.at,
                Value::Number(u128::from(found.value)),
            );
        }
    }

    /// Writes one integer in the width it carries.
    pub struct PutInteger {
        /// The bytes still to write, the next one at the top.
        bytes: u64,
        /// How many bytes are still to write.
        left: u8,
    }

    impl PutInteger {
        /// An emitter with all of `value` left to write, under the two bits
        /// that say its width.
        fn new(value: VarInt) -> Result<Self, Flaw> {
            if !value.valid() {
                return Err(Flaw::Size);
            }
            let bytes = match value.width {
                1 => value.value << 56,
                2 => (value.value | 0x4000) << 48,
                4 => (value.value | 0x8000_0000) << 32,
                _ => value.value | 0xc000_0000_0000_0000,
            };
            Ok(PutInteger {
                bytes,
                left: value.width,
            })
        }

        /// The next byte to write, if any is left.
        #[inline]
        fn next(&mut self) -> Option<u8> {
            if self.left == 0 {
                return None;
            }
            self.left = self.left.saturating_sub(1);
            let byte = (self.bytes >> 56) as u8;
            self.bytes <<= 8;
            Some(byte)
        }

        /// Writes into `out` from its start. Gives the count of bytes written
        /// and whether the integer is all written.
        #[inline]
        fn write(&mut self, out: &mut [u8]) -> (usize, bool) {
            let mut written = 0usize;
            while written < out.len() {
                let Some(byte) = self.next() else {
                    break;
                };
                out[written] = byte;
                written = written.saturating_add(1);
            }
            (written, self.left == 0)
        }
    }

    impl Emit for PutInteger {
        fn emit(&mut self, out: &mut [u8]) -> (usize, bool) {
            self.write(out)
        }
    }

    impl Layout for VarInt {
        type Value = Self;
        type Error = Flaw;
        type Parser = Integer;
        type Emitter<'a> = PutInteger;
        const EMPTY: Self = Self { value: 0, width: 1 };
        fn parser() -> Integer {
            Integer::default()
        }
        fn emitter(value: &Self, _: &[u8]) -> Result<PutInteger, Flaw> {
            PutInteger::new(*value)
        }
        fn size(value: &Self) -> usize {
            usize::from(value.width)
        }
        fn shifted(value: Self, _: usize) -> Result<Self, Flaw> {
            Ok(value)
        }
        fn show<V: View>(value: &Self, name: Name, at: usize, _: &[u8], view: &mut V) {
            view.field(
                name,
                span_at(at, Self::size(value)),
                Value::Number(u128::from(value.value)),
            );
        }
    }
}

/// A QUIC integer length followed by bytes. The length value is derived
/// from the span; its original width is retained for a faithful view.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Octets {
    pub data: Span,
    pub width: u8,
}

#[derive(Default)]
pub struct ReadOctets {
    integer: Integer,
    length: Option<VarInt>,
    left: usize,
    used: usize,
    done: bool,
}

impl Parse for ReadOctets {
    type Out<'a> = Octets;
    type Error = Flaw;
    fn feed(&mut self, input: &[u8]) -> Result<(usize, Fed<Octets>), Flaw> {
        if self.done {
            return Ok((0, Fed::Nothing));
        }
        let mut used = 0usize;
        if self.length.is_none() {
            let (n, fed) = self.integer.feed(input)?;
            used = n;
            self.used = self.used.checked_add(n).ok_or(Flaw::Long)?;
            let Fed::Last(length) = fed else {
                return Ok((used, Fed::Nothing));
            };
            self.left = usize::try_from(length)?;
            self.length = Some(length);
        }
        let n = self.left.min(rest(input, used).len());
        self.left = self.left.saturating_sub(n);
        self.used = self.used.checked_add(n).ok_or(Flaw::Long)?;
        used = used.checked_add(n).ok_or(Flaw::Long)?;
        if self.left != 0 {
            return Ok((used, Fed::Nothing));
        }
        let length = self.length.ok_or(Flaw::Short)?;
        self.done = true;
        Ok((
            used,
            Fed::Last(Octets {
                data: Span {
                    start: usize::from(length.width),
                    end: self.used,
                },
                width: length.width,
            }),
        ))
    }
    fn end(&mut self) -> Result<Option<Octets>, Flaw> {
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

impl Show for ReadOctets {
    fn show<V: View>(&self, found: &Octets, place: Place<'_>, view: &mut V) {
        fictionet_codec::view::laid_out::<Octets, V>(found, Name::Is("octets"), place, view);
    }
}

impl Layout for Octets {
    type Value = Self;
    type Error = Flaw;
    type Parser = ReadOctets;
    type Emitter<'a> = Seq<PutInteger, PutBytes<'a>>;
    const EMPTY: Self = Self {
        data: Span::EMPTY,
        width: 1,
    };
    fn parser() -> ReadOctets {
        ReadOctets::default()
    }
    fn emitter<'a>(value: &Self, bytes: &'a [u8]) -> Result<Self::Emitter<'a>, Flaw> {
        let data = value.data.of(bytes).ok_or(Flaw::Span)?;
        let length = VarInt {
            value: u64::try_from(data.len()).map_err(|_| Flaw::Size)?,
            width: value.width,
        };
        Ok(Seq::new(
            VarInt::emitter(&length, &[])?,
            PutBytes::new(data),
        ))
    }
    fn size(value: &Self) -> usize {
        usize::from(value.width).saturating_add(value.data.len())
    }
    fn shifted(value: Self, by: usize) -> Result<Self, Flaw> {
        Ok(Self {
            data: value.data.shifted(by).ok_or(Flaw::Long)?,
            ..value
        })
    }
    fn show<V: View>(value: &Self, name: Name, at: usize, bytes: &[u8], view: &mut V) {
        view.open(name, span_at(at, Self::size(value)));
        view.field(
            Name::Is("length"),
            span_at(at, usize::from(value.width)),
            Value::Number(value.data.len() as u128),
        );
        view.field(
            Name::Is("bytes"),
            span_at(
                at.saturating_add(usize::from(value.width)),
                value.data.len(),
            ),
            value.data.of(bytes).map_or(Value::Missing, Value::Bytes),
        );
        view.close();
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    Shape(Flaw),
    Range,
    EmptyToken,
    StreamCount,
    ConnectionId,
    ReservedBits,
    FixedBit,
    Version,
    PacketNumber,
    Length,
    Parameter,
}
impl From<Flaw> for Error {
    fn from(error: Flaw) -> Self {
        Self::Shape(error)
    }
}

layout! { pub struct AckRange { gap: VarInt, len: VarInt, } }
layout! { pub struct EcnCounts { ect0: VarInt, ect1: VarInt, ce: VarInt, } }
layout! {
    pub struct AckHead else Error {
        largest: VarInt,
        delay: VarInt,
        count: VarInt where { count.value <= MAX_ACK_RANGES as u64, else Error::Range },
        first_range: VarInt where { first_range.value <= largest.value, else Error::Range },
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Ack {
    pub head: AckHead,
    pub ranges: List<AckRange>,
}

pub struct ReadAck {
    header: <AckHead as Layout>::Parser,
    range: <AckRange as Layout>::Parser,
    head: Option<AckHead>,
    used: usize,
    start: usize,
    count: usize,
    low: u64,
    done: bool,
}

fn range_low(low: u64, range: AckRange) -> Result<u64, Error> {
    low.checked_sub(range.gap.value)
        .and_then(|n| n.checked_sub(2))
        .and_then(|n| n.checked_sub(range.len.value))
        .ok_or(Error::Range)
}

impl Parse for ReadAck {
    type Out<'a> = Ack;
    type Error = Error;
    fn feed(&mut self, input: &[u8]) -> Result<(usize, Fed<Ack>), Error> {
        if self.done {
            return Ok((0, Fed::Nothing));
        }
        let mut used = 0usize;
        if self.head.is_none() {
            let (n, fed) = self.header.feed(input)?;
            used = n;
            self.used = self.used.checked_add(n).ok_or(Flaw::Long)?;
            let Fed::Last(head) = fed else {
                return Ok((used, Fed::Nothing));
            };
            self.start = self.used;
            self.low = head
                .largest
                .value
                .checked_sub(head.first_range.value)
                .ok_or(Error::Range)?;
            self.head = Some(head);
        }
        let head = self.head.ok_or(Flaw::Short)?;
        let count = usize::try_from(head.count)?;
        while self.count < count {
            let (n, fed) = self.range.feed(rest(input, used))?;
            used = used.checked_add(n).ok_or(Flaw::Long)?;
            self.used = self.used.checked_add(n).ok_or(Flaw::Long)?;
            let Fed::Last(range) = fed else {
                return Ok((used, Fed::Nothing));
            };
            self.low = range_low(self.low, range)?;
            self.count = self.count.checked_add(1).ok_or(Flaw::Long)?;
            self.range.reset();
        }
        self.done = true;
        Ok((
            used,
            Fed::Last(Ack {
                head,
                ranges: List::new(
                    Span {
                        start: self.start,
                        end: self.used,
                    },
                    count,
                ),
            }),
        ))
    }
    fn end(&mut self) -> Result<Option<Ack>, Error> {
        if self.done || self.used == 0 {
            Ok(None)
        } else {
            Err(Flaw::Cut.into())
        }
    }
    fn reset(&mut self) {
        *self = Ack::parser();
    }
}

impl Show for ReadAck {
    fn show<V: View>(&self, found: &Ack, place: Place<'_>, view: &mut V) {
        fictionet_codec::view::laid_out::<Ack, V>(found, Name::Is("acknowledgment"), place, view);
    }
}

impl Layout for Ack {
    type Value = Self;
    type Error = Error;
    type Parser = ReadAck;
    type Emitter<'a> = Seq<<AckHead as Layout>::Emitter<'a>, PutBytes<'a>>;
    const EMPTY: Self = Self {
        head: AckHead::EMPTY,
        ranges: List::EMPTY,
    };
    fn parser() -> ReadAck {
        ReadAck {
            header: AckHead::parser(),
            range: AckRange::parser(),
            head: None,
            used: 0,
            start: 0,
            count: 0,
            low: 0,
            done: false,
        }
    }
    fn emitter<'a>(value: &Self, bytes: &'a [u8]) -> Result<Self::Emitter<'a>, Error> {
        let header = AckHead::emitter(&value.head, bytes)?;
        if value.head.count.value != value.ranges.count as u64 {
            return Err(Error::Range);
        }
        let ranges = ListOf::<AckRange>::emitter(&value.ranges, bytes)?;
        let mut low = value
            .head
            .largest
            .value
            .checked_sub(value.head.first_range.value)
            .ok_or(Error::Range)?;
        for range in value.ranges.items(bytes) {
            low = range_low(low, range)?;
        }
        Ok(Seq::new(header, ranges))
    }
    fn size(value: &Self) -> usize {
        AckHead::size(&value.head).saturating_add(value.ranges.span.len())
    }
    fn shifted(value: Self, by: usize) -> Result<Self, Flaw> {
        Ok(Self {
            ranges: List::new(
                value.ranges.span.shifted(by).ok_or(Flaw::Long)?,
                value.ranges.count,
            ),
            ..value
        })
    }
    fn show<V: View>(value: &Self, name: Name, at: usize, bytes: &[u8], view: &mut V) {
        view.open(name, span_at(at, Self::size(value)));
        AckHead::show(&value.head, Name::Is("header"), at, bytes, view);
        ListOf::<AckRange>::show(
            &value.ranges,
            Name::Is("ranges"),
            at.saturating_add(AckHead::size(&value.head)),
            bytes,
            view,
        );
        view.close();
    }
}

layout! { pub struct AckEcn else Error { ack: Ack, counts: EcnCounts, } }
layout! { pub struct ResetStream { stream: VarInt, error_code: VarInt, final_size: VarInt, } }
layout! { pub struct StopSending { stream: VarInt, error_code: VarInt, } }
layout! {
    pub struct Crypto else Error {
        offset: VarInt,
        data: Octets where { end_fits(offset.value, data.data.len()), else Error::Range },
    }
}
layout! { pub struct NewToken else Error { token: Octets where { !token.data.is_empty(), else Error::EmptyToken }, } }
layout! { pub struct Stream else Error { id: VarInt, data: bytes where { end_fits(0, data.len()), else Error::Range }, } }
layout! {
    pub struct StreamOffset else Error {
        id: VarInt,
        offset: VarInt,
        data: bytes where { end_fits(offset.value, data.len()), else Error::Range },
    }
}
layout! { pub struct StreamLength else Error { id: VarInt, data: Octets where { end_fits(0, data.data.len()), else Error::Range }, } }
layout! {
    pub struct StreamOffsetLength else Error {
        id: VarInt,
        offset: VarInt,
        data: Octets where { end_fits(offset.value, data.data.len()), else Error::Range },
    }
}
layout! { pub struct Limit { value: VarInt, } }
layout! { pub struct StreamLimit { stream: VarInt, value: VarInt, } }
layout! { pub struct StreamCount else Error { value: VarInt where { value.value <= MAX_STREAM_COUNT, else Error::StreamCount }, } }
layout! {
    pub struct NewConnectionId else Error {
        sequence: VarInt,
        retire_prior_to: VarInt where { retire_prior_to.value <= sequence.value, else Error::ConnectionId },
        id: bytes(u8) where { !id.is_empty() && id.len() <= MAX_CID_LEN, else Error::ConnectionId },
        reset_token: [u8; RESET_TOKEN_LEN],
    }
}
layout! { pub struct PathData { data: [u8; 8], } }
layout! { pub struct ConnectionClose { error_code: VarInt, frame_type: VarInt, reason: Octets, } }
layout! { pub struct ApplicationClose { error_code: VarInt, reason: Octets, } }

layout! {
    /// Base frame tags must use their shortest encoding, one byte.
    /// Repeated feeding reads a padding run as individual padding frames.
    pub enum Frame: u8 else Error {
        Padding([u8; 0]) = 0x00,
        Ping([u8; 0]) = 0x01,
        Ack(Ack) = 0x02,
        AckEcn(AckEcn) = 0x03,
        ResetStream(ResetStream) = 0x04,
        StopSending(StopSending) = 0x05,
        Crypto(Crypto) = 0x06,
        NewToken(NewToken) = 0x07,
        Stream(Stream) = 0x08,
        StreamFin(Stream) = 0x09,
        StreamLength(StreamLength) = 0x0a,
        StreamLengthFin(StreamLength) = 0x0b,
        StreamOffset(StreamOffset) = 0x0c,
        StreamOffsetFin(StreamOffset) = 0x0d,
        StreamOffsetLength(StreamOffsetLength) = 0x0e,
        StreamOffsetLengthFin(StreamOffsetLength) = 0x0f,
        MaxData(Limit) = 0x10,
        MaxStreamData(StreamLimit) = 0x11,
        MaxStreamsBidi(StreamCount) = 0x12,
        MaxStreamsUni(StreamCount) = 0x13,
        DataBlocked(Limit) = 0x14,
        StreamDataBlocked(StreamLimit) = 0x15,
        StreamsBlockedBidi(StreamCount) = 0x16,
        StreamsBlockedUni(StreamCount) = 0x17,
        NewConnectionId(NewConnectionId) = 0x18,
        RetireConnectionId(Limit) = 0x19,
        PathChallenge(PathData) = 0x1a,
        PathResponse(PathData) = 0x1b,
        ConnectionClose(ConnectionClose) = 0x1c,
        ApplicationClose(ApplicationClose) = 0x1d,
        HandshakeDone([u8; 0]) = 0x1e,
    }
}

fn end_fits(offset: u64, length: usize) -> bool {
    u64::try_from(length)
        .ok()
        .and_then(|n| offset.checked_add(n))
        .is_some_and(|n| n <= MAX_VARINT)
}

layout! {
    pub struct LongFields else Error {
        version: u32 be,
        dcid: bytes(u8) where { !matches!(version, VERSION_1 | VERSION_2) || dcid.len() <= MAX_CID_LEN, else Error::ConnectionId },
        scid: bytes(u8) where { !matches!(version, VERSION_1 | VERSION_2) || scid.len() <= MAX_CID_LEN, else Error::ConnectionId },
    }
}
layout! { pub struct Version { value: u32 be, } }

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PacketNumber {
    pub value: u32,
    pub len: u8,
}

impl PacketNumber {
    fn valid(self) -> bool {
        (1..=4).contains(&self.len) && u64::from(self.value) < (1u64 << (u32::from(self.len) * 8))
    }
    pub fn parser(len: u8) -> Result<ReadPacketNumber, Error> {
        if !(1..=4).contains(&len) {
            return Err(Error::PacketNumber);
        }
        Ok(ReadPacketNumber {
            value: 0,
            have: 0,
            len,
        })
    }
    pub fn emitter(self) -> Result<PutPacketNumber, Error> {
        if !self.valid() {
            return Err(Error::PacketNumber);
        }
        Ok(PutPacketNumber { value: self, at: 0 })
    }
}

pub struct ReadPacketNumber {
    value: u32,
    have: u8,
    len: u8,
}
impl Parse for ReadPacketNumber {
    type Out<'a> = PacketNumber;
    type Error = Error;
    fn feed(&mut self, input: &[u8]) -> Result<(usize, Fed<PacketNumber>), Error> {
        if self.have == self.len {
            return Ok((0, Fed::Nothing));
        }
        let mut used = 0usize;
        for &byte in input {
            self.value = (self.value << 8) | u32::from(byte);
            self.have = self.have.saturating_add(1);
            used = used.saturating_add(1);
            if self.have == self.len {
                return Ok((
                    used,
                    Fed::Last(PacketNumber {
                        value: self.value,
                        len: self.len,
                    }),
                ));
            }
        }
        Ok((used, Fed::Nothing))
    }
    fn end(&mut self) -> Result<Option<PacketNumber>, Error> {
        if self.have == 0 || self.have == self.len {
            Ok(None)
        } else {
            Err(Flaw::Cut.into())
        }
    }
    fn reset(&mut self) {
        self.value = 0;
        self.have = 0;
    }
}
impl Show for ReadPacketNumber {
    fn show<V: View>(&self, found: &PacketNumber, place: Place<'_>, view: &mut V) {
        view.field(
            Name::Is("packet number"),
            place.at,
            Value::Number(u128::from(found.value)),
        );
    }
}
pub struct PutPacketNumber {
    value: PacketNumber,
    at: u8,
}
impl Emit for PutPacketNumber {
    fn emit(&mut self, out: &mut [u8]) -> (usize, bool) {
        let mut used = 0usize;
        for slot in out {
            if self.at >= self.value.len {
                break;
            }
            let shift = u32::from(self.value.len.saturating_sub(self.at).saturating_sub(1)) * 8;
            *slot = self.value.value.checked_shr(shift).map_or(0, |n| n as u8);
            self.at = self.at.saturating_add(1);
            used = used.saturating_add(1);
        }
        (used, self.at >= self.value.len)
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Packet {
    VersionNegotiation {
        unused: u8,
        header: LongFields,
        versions: List<Version>,
    },
    OtherVersion {
        bits: u8,
        header: LongFields,
        data: Span,
    },
    Retry {
        unused: u8,
        header: LongFields,
        token: Span,
        tag: Span,
    },
    Initial {
        header: LongFields,
        token: Octets,
        length: VarInt,
        number: PacketNumber,
        payload: Span,
    },
    ZeroRtt {
        header: LongFields,
        length: VarInt,
        number: PacketNumber,
        payload: Span,
    },
    Handshake {
        header: LongFields,
        length: VarInt,
        number: PacketNumber,
        payload: Span,
    },
    Short {
        spin: bool,
        key_phase: bool,
        dcid: Span,
        number: PacketNumber,
        payload: Span,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum PacketKind {
    Initial,
    ZeroRtt,
    Handshake,
    Retry,
    Negotiation,
    Other,
    Short,
}
fn long_kind(version: u32, first: u8) -> PacketKind {
    if version == 0 {
        return PacketKind::Negotiation;
    }
    if !matches!(version, VERSION_1 | VERSION_2) {
        return PacketKind::Other;
    }
    let bits = (first >> 4) & 3;
    match (version, bits) {
        (VERSION_1, 0) | (VERSION_2, 1) => PacketKind::Initial,
        (VERSION_1, 1) | (VERSION_2, 2) => PacketKind::ZeroRtt,
        (VERSION_1, 2) | (VERSION_2, 3) => PacketKind::Handshake,
        _ => PacketKind::Retry,
    }
}
fn first_long(header: &LongFields, kind: PacketKind, low: u8) -> Result<u8, Error> {
    let bits = match (header.version, kind) {
        (VERSION_1, PacketKind::Initial) | (VERSION_2, PacketKind::Retry) => 0,
        (VERSION_1, PacketKind::ZeroRtt) | (VERSION_2, PacketKind::Initial) => 1,
        (VERSION_1, PacketKind::Handshake) | (VERSION_2, PacketKind::ZeroRtt) => 2,
        (VERSION_1, PacketKind::Retry) | (VERSION_2, PacketKind::Handshake) => 3,
        _ => return Err(Error::Version),
    };
    Ok(0xc0 | bits << 4 | low)
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum PacketAt {
    First,
    Header,
    Destination,
    Token,
    Length,
    Number,
    Body,
    Done,
}
pub struct ReadPacket {
    at: PacketAt,
    kind: PacketKind,
    first: u8,
    short_len: usize,
    header_parser: <LongFields as Layout>::Parser,
    header: LongFields,
    token_parser: ReadOctets,
    token: Octets,
    integer: Integer,
    length: VarInt,
    number_parser: Option<ReadPacketNumber>,
    number: PacketNumber,
    used: usize,
    start: usize,
    body_start: usize,
    left: usize,
    dcid: Span,
}

impl ReadPacket {
    pub fn new(short_dcid_len: usize) -> Result<Self, Error> {
        if short_dcid_len > MAX_CID_LEN {
            return Err(Error::ConnectionId);
        }
        Ok(Self {
            at: PacketAt::First,
            kind: PacketKind::Other,
            first: 0,
            short_len: short_dcid_len,
            header_parser: LongFields::parser(),
            header: LongFields::EMPTY,
            token_parser: Octets::parser(),
            token: Octets::EMPTY,
            integer: VarInt::parser(),
            length: VarInt::EMPTY,
            number_parser: None,
            number: PacketNumber { value: 0, len: 0 },
            used: 0,
            start: 0,
            body_start: 0,
            left: 0,
            dcid: Span::EMPTY,
        })
    }
    fn spend(&mut self, n: usize) -> Result<(), Error> {
        self.used = self
            .used
            .checked_add(n)
            .filter(|n| *n <= MAX_DATAGRAM)
            .ok_or(Error::Length)?;
        Ok(())
    }
    fn finish(&mut self) -> Result<Packet, Error> {
        let payload = Span {
            start: self.body_start,
            end: self.used,
        };
        let packet = match self.kind {
            PacketKind::Initial => Packet::Initial {
                header: self.header,
                token: self.token,
                length: self.length,
                number: self.number,
                payload,
            },
            PacketKind::ZeroRtt => Packet::ZeroRtt {
                header: self.header,
                length: self.length,
                number: self.number,
                payload,
            },
            PacketKind::Handshake => Packet::Handshake {
                header: self.header,
                length: self.length,
                number: self.number,
                payload,
            },
            PacketKind::Short => Packet::Short {
                spin: self.first & 0x20 != 0,
                key_phase: self.first & 4 != 0,
                dcid: self.dcid,
                number: self.number,
                payload,
            },
            PacketKind::Other => Packet::OtherVersion {
                bits: self.first & 0x7f,
                header: self.header,
                data: payload,
            },
            PacketKind::Negotiation => {
                if payload.is_empty() || !payload.len().is_multiple_of(4) {
                    return Err(Error::Version);
                }
                Packet::VersionNegotiation {
                    unused: self.first & 0x7f,
                    header: self.header,
                    versions: List::new(payload, payload.len() / 4),
                }
            }
            PacketKind::Retry => {
                let split = self
                    .used
                    .checked_sub(RETRY_TAG_LEN)
                    .filter(|n| *n > self.body_start)
                    .ok_or(Error::EmptyToken)?;
                Packet::Retry {
                    unused: self.first & 0x0f,
                    header: self.header,
                    token: Span {
                        start: self.body_start,
                        end: split,
                    },
                    tag: Span {
                        start: split,
                        end: self.used,
                    },
                }
            }
        };
        self.at = PacketAt::Done;
        Ok(packet)
    }
}

impl Parse for ReadPacket {
    type Out<'a> = Packet;
    type Error = Error;
    fn feed(&mut self, input: &[u8]) -> Result<(usize, Fed<Packet>), Error> {
        let mut used = 0usize;
        loop {
            match self.at {
                PacketAt::Done => return Ok((used, Fed::Nothing)),
                PacketAt::First => {
                    let Some(&first) = rest(input, used).first() else {
                        return Ok((used, Fed::Nothing));
                    };
                    self.first = first;
                    self.spend(1)?;
                    used = used.checked_add(1).ok_or(Flaw::Long)?;
                    if first & 0x80 != 0 {
                        self.at = PacketAt::Header;
                    } else {
                        if first & 0x40 == 0 {
                            return Err(Error::FixedBit);
                        }
                        if first & 0x18 != 0 {
                            return Err(Error::ReservedBits);
                        }
                        self.kind = PacketKind::Short;
                        self.left = self.short_len;
                        self.start = self.used;
                        self.at = PacketAt::Destination;
                    }
                }
                PacketAt::Header => {
                    let (n, fed) = self.header_parser.feed(rest(input, used))?;
                    self.spend(n)?;
                    used = used.checked_add(n).ok_or(Flaw::Long)?;
                    let Fed::Last(header) = fed else {
                        return Ok((used, Fed::Nothing));
                    };
                    self.header = LongFields::shifted(header, 1)?;
                    self.kind = long_kind(header.version, self.first);
                    if !matches!(self.kind, PacketKind::Other | PacketKind::Negotiation)
                        && self.first & 0x40 == 0
                    {
                        return Err(Error::FixedBit);
                    }
                    if matches!(
                        self.kind,
                        PacketKind::Initial | PacketKind::ZeroRtt | PacketKind::Handshake
                    ) && self.first & 0x0c != 0
                    {
                        return Err(Error::ReservedBits);
                    }
                    self.start = self.used;
                    self.body_start = self.used;
                    self.at = match self.kind {
                        PacketKind::Initial => PacketAt::Token,
                        PacketKind::ZeroRtt | PacketKind::Handshake => PacketAt::Length,
                        _ => PacketAt::Body,
                    };
                }
                PacketAt::Destination => {
                    let n = self.left.min(rest(input, used).len());
                    self.spend(n)?;
                    self.left = self.left.saturating_sub(n);
                    used = used.checked_add(n).ok_or(Flaw::Long)?;
                    if self.left != 0 {
                        return Ok((used, Fed::Nothing));
                    }
                    self.dcid = Span {
                        start: self.start,
                        end: self.used,
                    };
                    self.number_parser = Some(PacketNumber::parser((self.first & 3) + 1)?);
                    self.at = PacketAt::Number;
                }
                PacketAt::Token => {
                    let (n, fed) = self.token_parser.feed(rest(input, used))?;
                    self.spend(n)?;
                    used = used.checked_add(n).ok_or(Flaw::Long)?;
                    let Fed::Last(token) = fed else {
                        return Ok((used, Fed::Nothing));
                    };
                    self.token = Octets::shifted(token, self.start)?;
                    self.at = PacketAt::Length;
                }
                PacketAt::Length => {
                    let (n, fed) = self.integer.feed(rest(input, used))?;
                    self.spend(n)?;
                    used = used.checked_add(n).ok_or(Flaw::Long)?;
                    let Fed::Last(length) = fed else {
                        return Ok((used, Fed::Nothing));
                    };
                    self.length = length;
                    let number_len = (self.first & 3) + 1;
                    self.left = usize::try_from(length)?
                        .checked_sub(usize::from(number_len))
                        .ok_or(Error::Length)?;
                    if self
                        .used
                        .checked_add(usize::try_from(length)?)
                        .is_none_or(|n| n > MAX_DATAGRAM)
                    {
                        return Err(Error::Length);
                    }
                    self.number_parser = Some(PacketNumber::parser(number_len)?);
                    self.at = PacketAt::Number;
                }
                PacketAt::Number => {
                    let parser = self.number_parser.as_mut().ok_or(Error::PacketNumber)?;
                    let (n, fed) = parser.feed(rest(input, used))?;
                    self.spend(n)?;
                    used = used.checked_add(n).ok_or(Flaw::Long)?;
                    let Fed::Last(number) = fed else {
                        return Ok((used, Fed::Nothing));
                    };
                    self.number = number;
                    self.body_start = self.used;
                    self.at = PacketAt::Body;
                }
                PacketAt::Body => {
                    let bounded = matches!(
                        self.kind,
                        PacketKind::Initial | PacketKind::ZeroRtt | PacketKind::Handshake
                    );
                    let n = if bounded {
                        self.left.min(rest(input, used).len())
                    } else {
                        rest(input, used).len()
                    };
                    self.spend(n)?;
                    used = used.checked_add(n).ok_or(Flaw::Long)?;
                    if bounded {
                        self.left = self.left.saturating_sub(n);
                        if self.left == 0 {
                            return Ok((used, Fed::Last(self.finish()?)));
                        }
                    }
                    return Ok((used, Fed::Nothing));
                }
            }
        }
    }
    fn end(&mut self) -> Result<Option<Packet>, Error> {
        if matches!(self.at, PacketAt::First | PacketAt::Done) {
            return Ok(None);
        }
        if self.at == PacketAt::Body
            && matches!(
                self.kind,
                PacketKind::Short | PacketKind::Retry | PacketKind::Other | PacketKind::Negotiation
            )
        {
            return self.finish().map(Some);
        }
        Err(Flaw::Cut.into())
    }
    fn reset(&mut self) {
        self.at = PacketAt::First;
        self.used = 0;
        self.header_parser.reset();
        self.token_parser.reset();
        self.integer.reset();
        self.number_parser = None;
    }
}

type LongWrite<'a> = Seq<PutArray<1>, <LongFields as Layout>::Emitter<'a>>;
type BodyWrite<'a> = Seq<PutInteger, Seq<PutPacketNumber, PutBytes<'a>>>;
pub enum PutPacket<'a> {
    Initial(Seq<LongWrite<'a>, Seq<<Octets as Layout>::Emitter<'a>, BodyWrite<'a>>>),
    Protected(Seq<LongWrite<'a>, BodyWrite<'a>>),
    Short(Seq<PutArray<1>, Seq<PutBytes<'a>, Seq<PutPacketNumber, PutBytes<'a>>>>),
    Unnumbered(Seq<LongWrite<'a>, PutBytes<'a>>),
    Retry(Seq<LongWrite<'a>, Seq<PutBytes<'a>, PutBytes<'a>>>),
}
impl Emit for PutPacket<'_> {
    fn emit(&mut self, out: &mut [u8]) -> (usize, bool) {
        match self {
            Self::Initial(value) => value.emit(out),
            Self::Protected(value) => value.emit(out),
            Self::Short(value) => value.emit(out),
            Self::Unnumbered(value) => value.emit(out),
            Self::Retry(value) => value.emit(out),
        }
    }
}

fn long_write<'a>(first: u8, header: &LongFields, bytes: &'a [u8]) -> Result<LongWrite<'a>, Error> {
    Ok(Seq::new(
        PutArray::new([first]),
        LongFields::emitter(header, bytes)?,
    ))
}
fn body_write<'a>(
    length: VarInt,
    number: PacketNumber,
    payload: Span,
    bytes: &'a [u8],
) -> Result<BodyWrite<'a>, Error> {
    let data = payload.of(bytes).ok_or(Flaw::Span)?;
    if length.value
        != (data.len() as u64)
            .checked_add(u64::from(number.len))
            .ok_or(Error::Length)?
    {
        return Err(Error::Length);
    }
    Ok(Seq::new(
        VarInt::emitter(&length, bytes)?,
        Seq::new(number.emitter()?, PutBytes::new(data)),
    ))
}

impl Packet {
    pub fn emitter<'a>(&self, bytes: &'a [u8]) -> Result<PutPacket<'a>, Error> {
        if self.size() > MAX_DATAGRAM {
            return Err(Error::Length);
        }
        match *self {
            Packet::Initial {
                header,
                token,
                length,
                number,
                payload,
            } => {
                let number_writer = body_write(length, number, payload, bytes)?;
                let first = first_long(&header, PacketKind::Initial, number.len.saturating_sub(1))?;
                Ok(PutPacket::Initial(Seq::new(
                    long_write(first, &header, bytes)?,
                    Seq::new(Octets::emitter(&token, bytes)?, number_writer),
                )))
            }
            Packet::ZeroRtt {
                header,
                length,
                number,
                payload,
            }
            | Packet::Handshake {
                header,
                length,
                number,
                payload,
            } => {
                let kind = if matches!(self, Packet::ZeroRtt { .. }) {
                    PacketKind::ZeroRtt
                } else {
                    PacketKind::Handshake
                };
                let body = body_write(length, number, payload, bytes)?;
                let first = first_long(&header, kind, number.len.saturating_sub(1))?;
                Ok(PutPacket::Protected(Seq::new(
                    long_write(first, &header, bytes)?,
                    body,
                )))
            }
            Packet::Short {
                spin,
                key_phase,
                dcid,
                number,
                payload,
            } => {
                if dcid.len() > MAX_CID_LEN {
                    return Err(Error::ConnectionId);
                }
                let pn = number.emitter()?;
                let first = 0x40
                    | u8::from(spin) << 5
                    | u8::from(key_phase) << 2
                    | number.len.saturating_sub(1);
                Ok(PutPacket::Short(Seq::new(
                    PutArray::new([first]),
                    Seq::new(
                        PutBytes::new(dcid.of(bytes).ok_or(Flaw::Span)?),
                        Seq::new(pn, PutBytes::new(payload.of(bytes).ok_or(Flaw::Span)?)),
                    ),
                )))
            }
            Packet::VersionNegotiation {
                unused,
                header,
                versions,
            } => {
                if header.version != 0 || unused > 0x7f || versions.count == 0 {
                    return Err(Error::Version);
                }
                let body = ListOf::<Version>::emitter(&versions, bytes)?;
                Ok(PutPacket::Unnumbered(Seq::new(
                    long_write(0x80 | unused, &header, bytes)?,
                    body,
                )))
            }
            Packet::OtherVersion { bits, header, data } => {
                if matches!(header.version, 0 | VERSION_1 | VERSION_2) || bits > 0x7f {
                    return Err(Error::Version);
                }
                Ok(PutPacket::Unnumbered(Seq::new(
                    long_write(0x80 | bits, &header, bytes)?,
                    PutBytes::new(data.of(bytes).ok_or(Flaw::Span)?),
                )))
            }
            Packet::Retry {
                unused,
                header,
                token,
                tag,
            } => {
                if unused > 0x0f || token.is_empty() || tag.len() != RETRY_TAG_LEN {
                    return Err(Error::EmptyToken);
                }
                let first = first_long(&header, PacketKind::Retry, unused)?;
                Ok(PutPacket::Retry(Seq::new(
                    long_write(first, &header, bytes)?,
                    Seq::new(
                        PutBytes::new(token.of(bytes).ok_or(Flaw::Span)?),
                        PutBytes::new(tag.of(bytes).ok_or(Flaw::Span)?),
                    ),
                )))
            }
        }
    }
    pub fn size(&self) -> usize {
        match self {
            Packet::Initial {
                header,
                token,
                length,
                number,
                payload,
            } => 1usize
                .saturating_add(LongFields::size(header))
                .saturating_add(Octets::size(token))
                .saturating_add(VarInt::size(length))
                .saturating_add(usize::from(number.len))
                .saturating_add(payload.len()),
            Packet::ZeroRtt {
                header,
                length,
                number,
                payload,
            }
            | Packet::Handshake {
                header,
                length,
                number,
                payload,
            } => 1usize
                .saturating_add(LongFields::size(header))
                .saturating_add(VarInt::size(length))
                .saturating_add(usize::from(number.len))
                .saturating_add(payload.len()),
            Packet::Short {
                dcid,
                number,
                payload,
                ..
            } => 1usize
                .saturating_add(dcid.len())
                .saturating_add(usize::from(number.len))
                .saturating_add(payload.len()),
            Packet::VersionNegotiation {
                header, versions, ..
            } => 1usize
                .saturating_add(LongFields::size(header))
                .saturating_add(versions.span.len()),
            Packet::OtherVersion { header, data, .. } => 1usize
                .saturating_add(LongFields::size(header))
                .saturating_add(data.len()),
            Packet::Retry {
                header, token, tag, ..
            } => 1usize
                .saturating_add(LongFields::size(header))
                .saturating_add(token.len())
                .saturating_add(tag.len()),
        }
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PreferredAddress {
    pub ipv4: [u8; 4],
    pub ipv4_port: u16,
    pub ipv6: [u8; 16],
    pub ipv6_port: u16,
    pub connection_id: Span,
    pub reset_token: [u8; RESET_TOKEN_LEN],
}

pub struct ReadPreferredAddress {
    value: PreferredAddress,
    have: usize,
    cid_len: usize,
    done: bool,
}

impl Parse for ReadPreferredAddress {
    type Out<'a> = PreferredAddress;
    type Error = Error;
    fn feed(&mut self, input: &[u8]) -> Result<(usize, Fed<PreferredAddress>), Error> {
        if self.done {
            return Ok((0, Fed::Nothing));
        }
        let mut used = 0usize;
        for &byte in input {
            match self.have {
                0..=3 => *self.value.ipv4.get_mut(self.have).ok_or(Flaw::Long)? = byte,
                4..=5 => self.value.ipv4_port = (self.value.ipv4_port << 8) | u16::from(byte),
                6..=21 => {
                    *self
                        .value
                        .ipv6
                        .get_mut(self.have.saturating_sub(6))
                        .ok_or(Flaw::Long)? = byte
                }
                22..=23 => self.value.ipv6_port = (self.value.ipv6_port << 8) | u16::from(byte),
                24 => {
                    self.cid_len = usize::from(byte);
                    if self.cid_len == 0 || self.cid_len > MAX_CID_LEN {
                        return Err(Error::ConnectionId);
                    }
                    self.value.connection_id = Span {
                        start: 25,
                        end: 25usize.checked_add(self.cid_len).ok_or(Flaw::Long)?,
                    };
                }
                _ => {
                    let token = 25usize.checked_add(self.cid_len).ok_or(Flaw::Long)?;
                    if self.have >= token {
                        *self
                            .value
                            .reset_token
                            .get_mut(self.have.saturating_sub(token))
                            .ok_or(Flaw::Long)? = byte;
                    }
                }
            }
            self.have = self.have.checked_add(1).ok_or(Flaw::Long)?;
            used = used.checked_add(1).ok_or(Flaw::Long)?;
            if self.have == 41usize.checked_add(self.cid_len).ok_or(Flaw::Long)? {
                self.done = true;
                return Ok((used, Fed::Last(self.value)));
            }
        }
        Ok((used, Fed::Nothing))
    }
    fn end(&mut self) -> Result<Option<PreferredAddress>, Error> {
        if self.done || self.have == 0 {
            Ok(None)
        } else {
            Err(Flaw::Cut.into())
        }
    }
    fn reset(&mut self) {
        *self = PreferredAddress::parser();
    }
}
impl Show for ReadPreferredAddress {
    fn show<V: View>(&self, found: &PreferredAddress, place: Place<'_>, view: &mut V) {
        fictionet_codec::view::laid_out::<PreferredAddress, V>(
            found,
            Name::Is("preferred address"),
            place,
            view,
        );
    }
}
type Address4Write = Seq<PutArray<4>, PutUint<2, Be>>;
type Address6Write = Seq<PutArray<16>, PutUint<2, Be>>;
impl Layout for PreferredAddress {
    type Value = Self;
    type Error = Error;
    type Parser = ReadPreferredAddress;
    type Emitter<'a> =
        Seq<Address4Write, Seq<Address6Write, Seq<PutArray<1>, Seq<PutBytes<'a>, PutArray<16>>>>>;
    const EMPTY: Self = Self {
        ipv4: [0; 4],
        ipv4_port: 0,
        ipv6: [0; 16],
        ipv6_port: 0,
        connection_id: Span::EMPTY,
        reset_token: [0; 16],
    };
    fn parser() -> ReadPreferredAddress {
        ReadPreferredAddress {
            value: Self::EMPTY,
            have: 0,
            cid_len: 0,
            done: false,
        }
    }
    fn emitter<'a>(value: &Self, bytes: &'a [u8]) -> Result<Self::Emitter<'a>, Error> {
        let cid = value.connection_id.of(bytes).ok_or(Flaw::Span)?;
        if cid.is_empty() || cid.len() > MAX_CID_LEN {
            return Err(Error::ConnectionId);
        }
        Ok(Seq::new(
            Seq::new(
                PutArray::new(value.ipv4),
                PutUint::new(u64::from(value.ipv4_port)),
            ),
            Seq::new(
                Seq::new(
                    PutArray::new(value.ipv6),
                    PutUint::new(u64::from(value.ipv6_port)),
                ),
                Seq::new(
                    PutArray::new([cid.len() as u8]),
                    Seq::new(PutBytes::new(cid), PutArray::new(value.reset_token)),
                ),
            ),
        ))
    }
    fn size(value: &Self) -> usize {
        41usize.saturating_add(value.connection_id.len())
    }
    fn shifted(value: Self, by: usize) -> Result<Self, Flaw> {
        Ok(Self {
            connection_id: value.connection_id.shifted(by).ok_or(Flaw::Long)?,
            ..value
        })
    }
    fn show<V: View>(value: &Self, name: Name, at: usize, bytes: &[u8], view: &mut V) {
        view.open(name, span_at(at, Self::size(value)));
        view.field(Name::Is("ipv4"), span_at(at, 4), Value::Bytes(&value.ipv4));
        view.field(
            Name::Is("ipv4 port"),
            span_at(at.saturating_add(4), 2),
            Value::Number(u128::from(value.ipv4_port)),
        );
        view.field(
            Name::Is("ipv6"),
            span_at(at.saturating_add(6), 16),
            Value::Bytes(&value.ipv6),
        );
        view.field(
            Name::Is("ipv6 port"),
            span_at(at.saturating_add(22), 2),
            Value::Number(u128::from(value.ipv6_port)),
        );
        view.field(
            Name::Is("connection id length"),
            span_at(at.saturating_add(24), 1),
            Value::Number(value.connection_id.len() as u128),
        );
        view.field(
            Name::Is("connection id"),
            span_at(at.saturating_add(25), value.connection_id.len()),
            value
                .connection_id
                .of(bytes)
                .map_or(Value::Missing, Value::Bytes),
        );
        view.field(
            Name::Is("reset token"),
            span_at(
                at.saturating_add(25)
                    .saturating_add(value.connection_id.len()),
                16,
            ),
            Value::Bytes(&value.reset_token),
        );
        view.close();
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ParameterValue {
    Number(VarInt),
    Preferred(PreferredAddress),
    Bytes(Span),
}
impl ParameterValue {
    fn size(&self) -> usize {
        match self {
            Self::Number(value) => VarInt::size(value),
            Self::Preferred(value) => PreferredAddress::size(value),
            Self::Bytes(value) => value.len(),
        }
    }
    fn shifted(self, by: usize) -> Result<Self, Flaw> {
        Ok(match self {
            Self::Number(value) => Self::Number(value),
            Self::Preferred(value) => Self::Preferred(PreferredAddress::shifted(value, by)?),
            Self::Bytes(value) => Self::Bytes(value.shifted(by).ok_or(Flaw::Long)?),
        })
    }
    fn valid(self, id: u64) -> bool {
        match (id, self) {
            (0x01 | 0x04..=0x07, Self::Number(n)) => n.valid(),
            (0x03, Self::Number(n)) => n.valid() && n.value >= 1200,
            (0x08 | 0x09, Self::Number(n)) => n.valid() && n.value <= MAX_STREAM_COUNT,
            (0x0a, Self::Number(n)) => n.valid() && n.value <= 20,
            (0x0b, Self::Number(n)) => n.valid() && n.value < 1 << 14,
            (0x0e, Self::Number(n)) => n.valid() && n.value >= 2,
            (0x0d, Self::Preferred(_)) => true,
            (0x00 | 0x0f | 0x10, Self::Bytes(data)) => data.len() <= MAX_CID_LEN,
            (0x02, Self::Bytes(data)) => data.len() == RESET_TOKEN_LEN,
            (0x0c, Self::Bytes(data)) => data.is_empty(),
            (0x00..=0x10, _) => false,
            (_, Self::Bytes(_)) => true,
            _ => false,
        }
    }
}

/// A single transport parameter. The engine checks duplicates, required
/// parameters, sender roles and consistency with the connection's IDs.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TransportParameter {
    pub id: VarInt,
    pub width: u8,
    pub value: ParameterValue,
}

enum ParameterBody {
    Number(Integer),
    Preferred(<PreferredAddress as Layout>::Parser),
    Bytes,
}
pub struct ReadTransportParameter {
    integer: Integer,
    id: Option<VarInt>,
    length: Option<VarInt>,
    body: ParameterBody,
    found: Option<ParameterValue>,
    used: usize,
    start: usize,
    left: usize,
    done: bool,
}
impl Parse for ReadTransportParameter {
    type Out<'a> = TransportParameter;
    type Error = Error;
    fn feed(&mut self, input: &[u8]) -> Result<(usize, Fed<TransportParameter>), Error> {
        if self.done {
            return Ok((0, Fed::Nothing));
        }
        let mut used = 0usize;
        if self.id.is_none() {
            let (n, fed) = self.integer.feed(input)?;
            used = n;
            self.used = self.used.checked_add(n).ok_or(Flaw::Long)?;
            let Fed::Last(id) = fed else {
                return Ok((used, Fed::Nothing));
            };
            self.id = Some(id);
            self.body = match id.value {
                0x01 | 0x03..=0x0b | 0x0e => ParameterBody::Number(Integer::default()),
                0x0d => ParameterBody::Preferred(PreferredAddress::parser()),
                _ => ParameterBody::Bytes,
            };
            self.integer.reset();
        }
        if self.length.is_none() {
            let (n, fed) = self.integer.feed(rest(input, used))?;
            used = used.checked_add(n).ok_or(Flaw::Long)?;
            self.used = self.used.checked_add(n).ok_or(Flaw::Long)?;
            let Fed::Last(length) = fed else {
                return Ok((used, Fed::Nothing));
            };
            self.left = usize::try_from(length)?;
            self.length = Some(length);
            self.start = self.used;
        }
        let remaining = rest(input, used);
        let window = remaining.get(..self.left).map_or(remaining, |bytes| bytes);
        let (n, found) = match &mut self.body {
            ParameterBody::Number(parser) => {
                let (n, found) = parser.feed(window)?;
                (n, found.found().map(ParameterValue::Number))
            }
            ParameterBody::Preferred(parser) => {
                let (n, found) = parser.feed(window)?;
                (n, found.found().map(ParameterValue::Preferred))
            }
            ParameterBody::Bytes => (window.len(), None),
        };
        self.left = self.left.checked_sub(n).ok_or(Flaw::Short)?;
        self.used = self.used.checked_add(n).ok_or(Flaw::Long)?;
        used = used.checked_add(n).ok_or(Flaw::Long)?;
        if let Some(found) = found {
            self.found = Some(found.shifted(self.start)?);
        }
        if self.left != 0 {
            if self.found.is_some() {
                return Err(Flaw::Spare.into());
            }
            return Ok((used, Fed::Nothing));
        }
        let value = match self.body {
            ParameterBody::Bytes => ParameterValue::Bytes(Span {
                start: self.start,
                end: self.used,
            }),
            _ => self.found.ok_or(Flaw::Cut)?,
        };
        let id = self.id.ok_or(Flaw::Short)?;
        if !value.valid(id.value) {
            return Err(Error::Parameter);
        }
        self.done = true;
        Ok((
            used,
            Fed::Last(TransportParameter {
                id,
                width: self.length.ok_or(Flaw::Short)?.width,
                value,
            }),
        ))
    }
    fn end(&mut self) -> Result<Option<TransportParameter>, Error> {
        if self.done || self.used == 0 {
            Ok(None)
        } else {
            Err(Flaw::Cut.into())
        }
    }
    fn reset(&mut self) {
        *self = TransportParameter::parser();
    }
}
impl Show for ReadTransportParameter {
    fn show<V: View>(&self, found: &TransportParameter, place: Place<'_>, view: &mut V) {
        fictionet_codec::view::laid_out::<TransportParameter, V>(
            found,
            Name::Is("transport parameter"),
            place,
            view,
        );
    }
}
pub enum PutParameterValue<'a> {
    Number(PutInteger),
    Preferred(<PreferredAddress as Layout>::Emitter<'a>),
    Bytes(PutBytes<'a>),
}
impl Emit for PutParameterValue<'_> {
    fn emit(&mut self, out: &mut [u8]) -> (usize, bool) {
        match self {
            Self::Number(value) => value.emit(out),
            Self::Preferred(value) => value.emit(out),
            Self::Bytes(value) => value.emit(out),
        }
    }
}
impl Layout for TransportParameter {
    type Value = Self;
    type Error = Error;
    type Parser = ReadTransportParameter;
    type Emitter<'a> = Seq<PutInteger, Seq<PutInteger, PutParameterValue<'a>>>;
    const EMPTY: Self = Self {
        id: VarInt::EMPTY,
        width: 1,
        value: ParameterValue::Bytes(Span::EMPTY),
    };
    fn parser() -> ReadTransportParameter {
        ReadTransportParameter {
            integer: Integer::default(),
            id: None,
            length: None,
            body: ParameterBody::Bytes,
            found: None,
            used: 0,
            start: 0,
            left: 0,
            done: false,
        }
    }
    fn emitter<'a>(value: &Self, bytes: &'a [u8]) -> Result<Self::Emitter<'a>, Error> {
        if !value.value.valid(value.id.value) {
            return Err(Error::Parameter);
        }
        let body = match value.value {
            ParameterValue::Number(n) => PutParameterValue::Number(VarInt::emitter(&n, bytes)?),
            ParameterValue::Preferred(p) => {
                PutParameterValue::Preferred(PreferredAddress::emitter(&p, bytes)?)
            }
            ParameterValue::Bytes(data) => {
                PutParameterValue::Bytes(PutBytes::new(data.of(bytes).ok_or(Flaw::Span)?))
            }
        };
        let length = VarInt {
            value: u64::try_from(value.value.size()).map_err(|_| Flaw::Long)?,
            width: value.width,
        };
        Ok(Seq::new(
            VarInt::emitter(&value.id, bytes)?,
            Seq::new(VarInt::emitter(&length, bytes)?, body),
        ))
    }
    fn size(value: &Self) -> usize {
        VarInt::size(&value.id)
            .saturating_add(usize::from(value.width))
            .saturating_add(value.value.size())
    }
    fn shifted(value: Self, by: usize) -> Result<Self, Flaw> {
        Ok(Self {
            value: value.value.shifted(by)?,
            ..value
        })
    }
    fn show<V: View>(value: &Self, name: Name, at: usize, bytes: &[u8], view: &mut V) {
        view.open(name, span_at(at, Self::size(value)));
        VarInt::show(&value.id, Name::Is("identifier"), at, bytes, view);
        let at = at.saturating_add(VarInt::size(&value.id));
        view.field(
            Name::Is("length"),
            span_at(at, usize::from(value.width)),
            Value::Number(value.value.size() as u128),
        );
        let at = at.saturating_add(usize::from(value.width));
        match &value.value {
            ParameterValue::Number(n) => VarInt::show(n, Name::Is("value"), at, bytes, view),
            ParameterValue::Preferred(p) => {
                PreferredAddress::show(p, Name::Is("preferred address"), at, bytes, view)
            }
            ParameterValue::Bytes(data) => view.field(
                Name::Is("value"),
                span_at(at, data.len()),
                data.of(bytes).map_or(Value::Missing, Value::Bytes),
            ),
        }
        view.close();
    }
}

impl Show for ReadPacket {
    fn show<V: View>(&self, found: &Packet, place: Place<'_>, view: &mut V) {
        let message = place.at.of(place.input).map_or(&[][..], |bytes| bytes);
        let mut moved = fictionet_codec::view::Moved::new(view, place.at.start);
        found.show(message, &mut moved);
    }
}

impl Packet {
    pub fn show<V: View>(&self, bytes: &[u8], view: &mut V) {
        view.open(Name::Is("packet"), span_at(0, self.size()));
        let (first, header, number, body, token, length) = match self {
            Self::Initial {
                header,
                token,
                length,
                number,
                payload,
            } => (
                first_long(header, PacketKind::Initial, number.len.saturating_sub(1)),
                Some(header),
                Some(number),
                *payload,
                Some(token),
                Some(length),
            ),
            Self::ZeroRtt {
                header,
                length,
                number,
                payload,
            } => (
                first_long(header, PacketKind::ZeroRtt, number.len.saturating_sub(1)),
                Some(header),
                Some(number),
                *payload,
                None,
                Some(length),
            ),
            Self::Handshake {
                header,
                length,
                number,
                payload,
            } => (
                first_long(header, PacketKind::Handshake, number.len.saturating_sub(1)),
                Some(header),
                Some(number),
                *payload,
                None,
                Some(length),
            ),
            Self::Short {
                spin,
                key_phase,
                dcid: _,
                number,
                payload,
            } => (
                Ok(0x40
                    | u8::from(*spin) << 5
                    | u8::from(*key_phase) << 2
                    | number.len.saturating_sub(1)),
                None,
                Some(number),
                *payload,
                None,
                None,
            ),
            Self::VersionNegotiation {
                unused,
                header,
                versions,
            } => (
                Ok(0x80 | unused),
                Some(header),
                None,
                versions.span,
                None,
                None,
            ),
            Self::OtherVersion { bits, header, data } => {
                (Ok(0x80 | bits), Some(header), None, *data, None, None)
            }
            Self::Retry {
                unused,
                header,
                token,
                tag,
            } => (
                first_long(header, PacketKind::Retry, *unused),
                Some(header),
                None,
                Span {
                    start: token.start,
                    end: tag.end,
                },
                None,
                None,
            ),
        };
        view.field(
            Name::Is("flags"),
            span_at(0, 1),
            first.map_or(Value::Missing, |n| Value::Number(u128::from(n))),
        );
        let mut at = 1usize;
        if let Some(header) = header {
            LongFields::show(header, Name::Is("header"), at, bytes, view);
            at = at.saturating_add(LongFields::size(header));
        } else if let Self::Short { dcid, .. } = self {
            view.field(
                Name::Is("destination connection id"),
                span_at(at, dcid.len()),
                dcid.of(bytes).map_or(Value::Missing, Value::Bytes),
            );
            at = at.saturating_add(dcid.len());
        }
        if let Some(token) = token {
            Octets::show(token, Name::Is("token"), at, bytes, view);
            at = at.saturating_add(Octets::size(token));
        }
        if let Some(length) = length {
            VarInt::show(length, Name::Is("length"), at, bytes, view);
            at = at.saturating_add(VarInt::size(length));
        }
        if let Some(number) = number {
            view.field(
                Name::Is("packet number"),
                span_at(at, usize::from(number.len)),
                Value::Number(u128::from(number.value)),
            );
            at = at.saturating_add(usize::from(number.len));
        }
        match self {
            Self::VersionNegotiation { versions, .. } => {
                ListOf::<Version>::show(versions, Name::Is("versions"), at, bytes, view)
            }
            Self::Retry { token, tag, .. } => {
                view.field(
                    Name::Is("token"),
                    span_at(at, token.len()),
                    token.of(bytes).map_or(Value::Missing, Value::Bytes),
                );
                view.field(
                    Name::Is("integrity tag"),
                    span_at(at.saturating_add(token.len()), tag.len()),
                    tag.of(bytes).map_or(Value::Missing, Value::Bytes),
                );
            }
            _ => view.field(
                Name::Is("payload"),
                span_at(at, body.len()),
                body.of(bytes).map_or(Value::Missing, Value::Bytes),
            ),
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
        Span {
            start: 0,
            end: bytes.len(),
        }
    }
    fn octets(bytes: &[u8]) -> Octets {
        Octets {
            data: span(bytes),
            width: varint_len(bytes.len() as u64).unwrap() as u8,
        }
    }
    fn shown<L: Layout>(value: &L::Value, source: &[u8]) -> Token {
        let mut tree = Tree::default();
        L::show(value, Name::Is("message"), 0, source, &mut tree);
        Token::Mark(format!("{:?}", (tree.groups, tree.leaves)))
    }
    fn check<L: Layout>(value: L::Value, source: &[u8]) -> Vec<u8>
    where
        L::Error: Debug + PartialEq,
        <L::Parser as Parse>::Error: Debug + PartialEq,
    {
        let wire = drive::emit_in(L::emitter(&value, source).unwrap(), 4096);
        for room in [1, 2, 7, 4096] {
            assert_eq!(
                drive::emit_in(L::emitter(&value, source).unwrap(), room),
                wire
            );
        }
        let found = drive::same_however_cut(L::parser, &wire, |_, _, found, _, tokens| {
            tokens.push(shown::<L>(&found, &wire));
        })
        .unwrap();
        assert_eq!(found, vec![shown::<L>(&value, source)]);
        wire
    }

    fn at_zero(value: Span) -> Span {
        Span {
            start: 0,
            end: value.len(),
        }
    }
    fn octets_at_zero(value: &mut Octets) {
        value.data = at_zero(value.data);
    }
    fn ack_at_zero(value: &mut Ack) {
        value.ranges.span = at_zero(value.ranges.span);
    }
    fn frame_at_zero(mut frame: Frame) -> Frame {
        match &mut frame {
            Frame::Ack(value) => ack_at_zero(value),
            Frame::AckEcn(value) => ack_at_zero(&mut value.ack),
            Frame::Crypto(value) => octets_at_zero(&mut value.data),
            Frame::NewToken(value) => octets_at_zero(&mut value.token),
            Frame::Stream(value) | Frame::StreamFin(value) => value.data = at_zero(value.data),
            Frame::StreamOffset(value) | Frame::StreamOffsetFin(value) => {
                value.data = at_zero(value.data)
            }
            Frame::StreamLength(value) | Frame::StreamLengthFin(value) => {
                octets_at_zero(&mut value.data)
            }
            Frame::StreamOffsetLength(value) | Frame::StreamOffsetLengthFin(value) => {
                octets_at_zero(&mut value.data)
            }
            Frame::NewConnectionId(value) => value.id = at_zero(value.id),
            Frame::ConnectionClose(value) => octets_at_zero(&mut value.reason),
            Frame::ApplicationClose(value) => octets_at_zero(&mut value.reason),
            _ => {}
        }
        frame
    }
    fn check_frame(frame: Frame, source: &[u8]) -> Vec<u8> {
        let wire = check::<Frame>(frame, source);
        let mut parser = Frame::parser();
        let (_, fed) = parser.feed(&wire).unwrap();
        let parsed = fed.found().or_else(|| parser.end().unwrap()).unwrap();
        assert_eq!(frame_at_zero(parsed), frame_at_zero(frame));
        wire
    }

    #[test]
    fn quic_integers_round_trip_at_each_width_boundary() {
        for n in [
            0,
            1,
            63,
            64,
            16383,
            16384,
            (1 << 30) - 1,
            1 << 30,
            MAX_VARINT,
        ] {
            let value = integer(n);
            let wire = check::<VarInt>(value, &[]);
            assert_eq!(wire.len(), usize::from(value.width));
            let independent = octets::Octets::with_slice(&wire).get_varint().unwrap();
            assert_eq!(independent, value.value);
            let mut buffer = [0; 8];
            let written = octets::OctetsMut::with_slice(&mut buffer)
                .put_varint(n)
                .unwrap()
                .len();
            let (_, Fed::Last(found)) = VarInt::parser().feed(&buffer[..written]).unwrap() else {
                panic!()
            };
            assert_eq!(found, value);
        }
    }

    #[test]
    fn quic_integers_allow_longer_encodings_but_reject_values_that_do_not_fit() {
        for width in [1, 2, 4, 8] {
            for value in [0, 3, 63] {
                check::<VarInt>(VarInt { value, width }, &[]);
            }
        }
        for width in 0..=255 {
            let value = VarInt { value: 0, width };
            assert_eq!(
                VarInt::emitter(&value, &[]).is_ok(),
                matches!(width, 1 | 2 | 4 | 8)
            );
        }
        for value in [MAX_VARINT + 1, u64::MAX] {
            assert!(VarInt::new(value).is_err());
        }
        for width in [1, 2, 4] {
            let value = VarInt {
                value: 1u64 << (u32::from(width) * 8 - 2),
                width,
            };
            assert!(VarInt::emitter(&value, &[]).is_err());
        }
    }

    #[test]
    fn quic_octet_lengths_describe_their_payloads() {
        for size in [0, 1, 63, 64, 257] {
            let data = vec![0xa5; size];
            for width in [1, 2, 4, 8]
                .into_iter()
                .filter(|w| usize::from(*w) >= varint_len(size as u64).unwrap())
            {
                let message = Octets {
                    data: span(&data),
                    width,
                };
                let wire = check::<Octets>(message, &data);
                let mut independent = octets::Octets::with_slice(&wire);
                let length = independent.get_varint().unwrap();
                assert_eq!(length, data.len() as u64);
                assert_eq!(independent.cap(), data.len());
            }
        }
    }

    #[test]
    fn quic_all_base_frames_round_trip() {
        for n in [0, 7, 16384] {
            let data = b"stream data";
            let id = integer(n);
            let limit = Limit { value: id };
            let stream_limit = StreamLimit {
                stream: id,
                value: integer(n + 1),
            };
            let count = StreamCount { value: id };
            let frames = [
                Frame::Padding([]),
                Frame::Ping([]),
                Frame::HandshakeDone([]),
                Frame::ResetStream(ResetStream {
                    stream: id,
                    error_code: integer(0),
                    final_size: integer(n + 20),
                }),
                Frame::StopSending(StopSending {
                    stream: id,
                    error_code: integer(5),
                }),
                Frame::Crypto(Crypto {
                    offset: id,
                    data: octets(data),
                }),
                Frame::NewToken(NewToken {
                    token: octets(data),
                }),
                Frame::Stream(Stream {
                    id,
                    data: span(data),
                }),
                Frame::StreamFin(Stream {
                    id,
                    data: span(data),
                }),
                Frame::StreamLength(StreamLength {
                    id,
                    data: octets(data),
                }),
                Frame::StreamLengthFin(StreamLength {
                    id,
                    data: octets(data),
                }),
                Frame::StreamOffset(StreamOffset {
                    id,
                    offset: id,
                    data: span(data),
                }),
                Frame::StreamOffsetFin(StreamOffset {
                    id,
                    offset: id,
                    data: span(data),
                }),
                Frame::StreamOffsetLength(StreamOffsetLength {
                    id,
                    offset: id,
                    data: octets(data),
                }),
                Frame::StreamOffsetLengthFin(StreamOffsetLength {
                    id,
                    offset: id,
                    data: octets(data),
                }),
                Frame::MaxData(limit),
                Frame::MaxStreamData(stream_limit),
                Frame::MaxStreamsBidi(count),
                Frame::MaxStreamsUni(count),
                Frame::DataBlocked(limit),
                Frame::StreamDataBlocked(stream_limit),
                Frame::StreamsBlockedBidi(count),
                Frame::StreamsBlockedUni(count),
                Frame::NewConnectionId(NewConnectionId {
                    sequence: id,
                    retire_prior_to: id,
                    id: span(data),
                    reset_token: [0xa5; 16],
                }),
                Frame::RetireConnectionId(limit),
                Frame::PathChallenge(PathData { data: [0x42; 8] }),
                Frame::PathResponse(PathData { data: [0x42; 8] }),
                Frame::ConnectionClose(ConnectionClose {
                    error_code: id,
                    frame_type: integer(4),
                    reason: octets(data),
                }),
                Frame::ApplicationClose(ApplicationClose {
                    error_code: id,
                    reason: octets(data),
                }),
            ];
            for frame in frames {
                check_frame(frame, data);
            }
        }
    }

    #[test]
    fn quic_ack_counts_match_ranges_and_ranges_stay_above_zero() {
        for count in [0, 1, 3] {
            let mut ranges = Vec::new();
            for n in 0..count {
                let range = AckRange {
                    gap: integer(n),
                    len: integer(n + 1),
                };
                ranges.extend(check::<AckRange>(range, &[]));
            }
            let head = AckHead {
                largest: integer(100),
                delay: integer(2),
                count: integer(count),
                first_range: integer(3),
            };
            let ack = Ack {
                head,
                ranges: List::new(span(&ranges), count as usize),
            };
            let frame = Frame::Ack(ack);
            let wire = check_frame(frame, &ranges);
            let mut independent = octets::Octets::with_slice(&wire);
            independent.get_varint().unwrap();
            let largest = independent.get_varint().unwrap();
            independent.get_varint().unwrap();
            let found_count = independent.get_varint().unwrap();
            assert_eq!(found_count, ack.ranges.count as u64);
            let mut low = largest
                .checked_sub(independent.get_varint().unwrap())
                .unwrap();
            for _ in 0..found_count {
                let high = low
                    .checked_sub(independent.get_varint().unwrap())
                    .and_then(|n| n.checked_sub(2))
                    .unwrap();
                low = high.checked_sub(independent.get_varint().unwrap()).unwrap();
            }
            assert_eq!(independent.cap(), 0);
            let ecn = EcnCounts {
                ect0: integer(5),
                ect1: integer(0),
                ce: integer(2),
            };
            check_frame(Frame::AckEcn(AckEcn { ack, counts: ecn }), &ranges);
        }
    }

    #[test]
    fn quic_ack_refuses_underflow_and_mismatched_counts() {
        let range = AckRange {
            gap: integer(1),
            len: integer(1),
        };
        let data = check::<AckRange>(range, &[]);
        let head = AckHead {
            largest: integer(1),
            delay: integer(0),
            count: integer(1),
            first_range: integer(0),
        };
        let ack = Ack {
            head,
            ranges: List::new(span(&data), 1),
        };
        assert!(Ack::emitter(&ack, &data).is_err());
        let mut invalid = drive::emit_in(AckHead::emitter(&head, &[]).unwrap(), 7);
        invalid.extend_from_slice(&data);
        assert!(Ack::parser().feed(&invalid).is_err());
        let ack = Ack {
            head: AckHead {
                largest: integer(10),
                count: integer(0),
                ..head
            },
            ..ack
        };
        assert!(Ack::emitter(&ack, &data).is_err());
        let head = AckHead {
            largest: integer(0),
            first_range: integer(1),
            ..head
        };
        assert!(AckHead::emitter(&head, &[]).is_err());
        let head = AckHead {
            count: integer(MAX_ACK_RANGES as u64 + 1),
            ..AckHead::EMPTY
        };
        assert!(AckHead::emitter(&head, &[]).is_err());
    }

    #[test]
    fn quic_frame_types_must_be_known_and_minimally_encoded() {
        for value in [0, 1, 2, 8, 30] {
            for width in [2, 4, 8] {
                let wire =
                    drive::emit_in(VarInt::emitter(&VarInt { value, width }, &[]).unwrap(), 7);
                assert!(Frame::parser().feed(&wire).is_err());
            }
        }
        for tag in 31..64 {
            assert!(Frame::parser().feed(&[tag]).is_err());
        }
    }

    #[test]
    fn quic_stream_counts_cannot_exceed_the_stream_id_space() {
        for n in [0, MAX_STREAM_COUNT] {
            check::<StreamCount>(StreamCount { value: integer(n) }, &[]);
        }
        let value = StreamCount {
            value: integer(MAX_STREAM_COUNT + 1),
        };
        assert!(StreamCount::emitter(&value, &[]).is_err());
        let wire = drive::emit_in(VarInt::emitter(&value.value, &[]).unwrap(), 7);
        assert!(StreamCount::parser().feed(&wire).is_err());
    }

    #[test]
    fn quic_stream_and_crypto_offsets_cannot_overflow() {
        let data = b"x";
        for offset in [0, MAX_VARINT - 1] {
            check::<Crypto>(
                Crypto {
                    offset: integer(offset),
                    data: octets(data),
                },
                data,
            );
        }
        let value = Crypto {
            offset: integer(MAX_VARINT),
            data: octets(data),
        };
        assert!(Crypto::emitter(&value, data).is_err());
        let mut wire = drive::emit_in(VarInt::emitter(&value.offset, &[]).unwrap(), 7);
        wire.extend(drive::emit_in(
            Octets::emitter(&value.data, data).unwrap(),
            7,
        ));
        assert!(Crypto::parser().feed(&wire).is_err());
        assert!(
            StreamOffsetLength::emitter(
                &StreamOffsetLength {
                    id: integer(0),
                    offset: value.offset,
                    data: value.data
                },
                data
            )
            .is_err()
        );
    }

    #[test]
    fn quic_new_tokens_are_not_empty() {
        let value = NewToken { token: octets(&[]) };
        assert!(NewToken::emitter(&value, &[]).is_err());
        let wire = drive::emit_in(Octets::emitter(&value.token, &[]).unwrap(), 1);
        assert!(NewToken::parser().feed(&wire).is_err());
    }

    #[test]
    fn quic_new_connection_ids_have_bounded_lengths_and_ordered_sequences() {
        let data = [0xa5; 21];
        for len in [1, MAX_CID_LEN] {
            let value = NewConnectionId {
                sequence: integer(3),
                retire_prior_to: integer(2),
                id: span(&data[..len]),
                reset_token: [0x42; 16],
            };
            check::<NewConnectionId>(value, &data);
        }
        for len in [0, 21] {
            let value = NewConnectionId {
                sequence: integer(3),
                retire_prior_to: integer(2),
                id: span(&data[..len]),
                reset_token: [0x42; 16],
            };
            assert!(NewConnectionId::emitter(&value, &data).is_err());
        }
        let value = NewConnectionId {
            sequence: integer(3),
            retire_prior_to: integer(4),
            id: span(&data[..1]),
            reset_token: [0x42; 16],
        };
        assert!(NewConnectionId::emitter(&value, &data).is_err());
    }

    fn packet_note(packet: &Packet, source: &[u8]) -> Token {
        let mut tree = Tree::default();
        packet.show(source, &mut tree);
        Token::Mark(format!("{:?}", (tree.groups, tree.leaves)))
    }
    fn header_at_zero(header: &mut LongFields) {
        header.dcid = at_zero(header.dcid);
        header.scid = at_zero(header.scid);
    }
    fn packet_at_zero(mut packet: Packet) -> Packet {
        match &mut packet {
            Packet::Initial {
                header,
                token,
                payload,
                ..
            } => {
                header_at_zero(header);
                octets_at_zero(token);
                *payload = at_zero(*payload);
            }
            Packet::ZeroRtt {
                header, payload, ..
            }
            | Packet::Handshake {
                header, payload, ..
            } => {
                header_at_zero(header);
                *payload = at_zero(*payload);
            }
            Packet::Short { dcid, payload, .. } => {
                *dcid = at_zero(*dcid);
                *payload = at_zero(*payload);
            }
            Packet::VersionNegotiation {
                header, versions, ..
            } => {
                header_at_zero(header);
                versions.span = at_zero(versions.span);
            }
            Packet::OtherVersion { header, data, .. } => {
                header_at_zero(header);
                *data = at_zero(*data);
            }
            Packet::Retry {
                header, token, tag, ..
            } => {
                header_at_zero(header);
                *token = at_zero(*token);
                *tag = at_zero(*tag);
            }
        }
        packet
    }
    fn check_packet(packet: Packet, source: &[u8], short_len: usize) -> Vec<u8> {
        let wire = drive::emit_in(packet.emitter(source).unwrap(), 4096);
        assert_eq!(wire.len(), packet.size());
        for room in [1, 2, 7, 4096] {
            assert_eq!(drive::emit_in(packet.emitter(source).unwrap(), room), wire);
        }
        let found = drive::same_however_cut(
            || ReadPacket::new(short_len).unwrap(),
            &wire,
            |_, _, found, _, tokens| {
                tokens.push(packet_note(&found, &wire));
            },
        )
        .unwrap();
        assert_eq!(found, vec![packet_note(&packet, source)]);
        let mut parser = ReadPacket::new(short_len).unwrap();
        let (_, fed) = parser.feed(&wire).unwrap();
        let parsed = fed.found().or_else(|| parser.end().unwrap()).unwrap();
        assert_eq!(packet_at_zero(parsed), packet_at_zero(packet));
        wire
    }

    #[test]
    fn quic_packet_headers_round_trip_in_both_versions() {
        let data = b"a connection id, token and packet payload";
        for version in [VERSION_1, VERSION_2] {
            for len in 1..=4 {
                let header = LongFields {
                    version,
                    dcid: span(&data[..8]),
                    scid: Span::EMPTY,
                };
                let number = PacketNumber { value: 17, len };
                let payload = span(&data[..10]);
                let length = integer(10 + u64::from(len));
                let initial = Packet::Initial {
                    header,
                    token: octets(&data[..3]),
                    length,
                    number,
                    payload,
                };
                let wire = check_packet(initial, data, 0);
                if version == VERSION_1 {
                    let mut copy = wire.clone();
                    let independent = quiche::Header::from_slice(&mut copy, 0).unwrap();
                    assert_eq!(independent.ty, quiche::Type::Initial);
                    assert_eq!(independent.version, header.version);
                    assert_eq!(independent.dcid.as_ref(), header.dcid.of(data).unwrap());
                    assert_eq!(independent.scid.as_ref(), header.scid.of(data).unwrap());
                    assert_eq!(
                        independent.token.as_deref(),
                        Some(initial_token(&initial, data))
                    );
                }
                check_packet(
                    Packet::ZeroRtt {
                        header,
                        length,
                        number,
                        payload,
                    },
                    data,
                    0,
                );
                check_packet(
                    Packet::Handshake {
                        header,
                        length,
                        number,
                        payload,
                    },
                    data,
                    0,
                );
                check_packet(
                    Packet::Retry {
                        unused: 9,
                        header,
                        token: span(&data[..3]),
                        tag: span(&data[..16]),
                    },
                    data,
                    0,
                );
            }
        }
    }
    fn initial_token<'a>(packet: &Packet, source: &'a [u8]) -> &'a [u8] {
        match packet {
            Packet::Initial { token, .. } => token.data.of(source).unwrap(),
            _ => panic!(),
        }
    }

    #[test]
    fn quic_short_headers_round_trip_with_the_negotiated_id_length() {
        let data = [0xa5; 32];
        for cid_len in [0, 1, MAX_CID_LEN] {
            for spin in [false, true] {
                for key_phase in [false, true] {
                    let packet = Packet::Short {
                        spin,
                        key_phase,
                        dcid: span(&data[..cid_len]),
                        number: PacketNumber { value: 257, len: 2 },
                        payload: span(&data),
                    };
                    let wire = check_packet(packet, &data, cid_len);
                    let mut copy = wire.clone();
                    let independent = quiche::Header::from_slice(&mut copy, cid_len).unwrap();
                    assert_eq!(independent.ty, quiche::Type::Short);
                    assert_eq!(independent.dcid.as_ref(), &data[..cid_len]);
                }
            }
        }
    }

    #[test]
    fn quic_negotiation_and_unknown_versions_preserve_invariant_headers() {
        let mut source = Vec::new();
        for value in [VERSION_1, VERSION_2] {
            source.extend(check::<Version>(Version { value }, &[]));
        }
        for unused in [0, 0x40, 0x7f] {
            let header = LongFields {
                version: 0,
                dcid: span(&source[..3]),
                scid: span(&source[..2]),
            };
            let versions = List::new(span(&source), 2);
            let wire = check_packet(
                Packet::VersionNegotiation {
                    unused,
                    header,
                    versions,
                },
                &source,
                0,
            );
            let mut copy = wire.clone();
            let independent = quiche::Header::from_slice(&mut copy, 0).unwrap();
            assert_eq!(
                independent.versions.as_deref(),
                Some(&[VERSION_1, VERSION_2][..])
            );
        }
        let data = [0xa5; 255];
        let header = LongFields {
            version: 0x12345678,
            dcid: span(&data),
            scid: Span::EMPTY,
        };
        check_packet(
            Packet::OtherVersion {
                bits: 0,
                header,
                data: span(&data),
            },
            &data,
            0,
        );
    }

    #[test]
    fn quic_number_fields_have_one_to_four_bytes_and_must_fit() {
        for len in 0..=255 {
            assert_eq!(PacketNumber::parser(len).is_ok(), (1..=4).contains(&len));
            assert_eq!(
                PacketNumber { value: 0, len }.emitter().is_ok(),
                (1..=4).contains(&len)
            );
        }
        for len in 1..=4 {
            let value = if len == 4 {
                u32::MAX
            } else {
                (1u32 << (u32::from(len) * 8)) - 1
            };
            let number = PacketNumber { value, len };
            let wire = drive::emit_in(number.emitter().unwrap(), 1);
            let found = drive::same_however_cut(
                || PacketNumber::parser(len).unwrap(),
                &wire,
                |_, _, n, _, out| out.push(Token::Mark(format!("{n:?}"))),
            )
            .unwrap();
            assert_eq!(found, vec![Token::Mark(format!("{number:?}"))]);
            if len < 4 {
                assert!(
                    PacketNumber {
                        value: value + 1,
                        len
                    }
                    .emitter()
                    .is_err()
                );
            }
        }
    }

    #[test]
    fn quic_fixed_and_reserved_bits_are_checked_after_header_protection() {
        let data = [0xa5; 16];
        let header = LongFields {
            version: VERSION_1,
            dcid: Span::EMPTY,
            scid: Span::EMPTY,
        };
        let packet = Packet::Handshake {
            header,
            length: integer(17),
            number: PacketNumber { value: 0, len: 1 },
            payload: span(&data),
        };
        let wire = check_packet(packet, &data, 0);
        for bit in [0x04, 0x08, 0x40] {
            let mut invalid = wire.clone();
            invalid[0] ^= bit;
            assert!(ReadPacket::new(0).unwrap().feed(&invalid).is_err());
        }
        let short = Packet::Short {
            spin: false,
            key_phase: false,
            dcid: Span::EMPTY,
            number: PacketNumber { value: 0, len: 1 },
            payload: span(&data),
        };
        let wire = check_packet(short, &data, 0);
        for bit in [0x08, 0x10, 0x40] {
            let mut invalid = wire.clone();
            invalid[0] ^= bit;
            assert!(ReadPacket::new(0).unwrap().feed(&invalid).is_err());
        }
    }

    #[test]
    fn quic_packet_lengths_cover_number_and_payload_and_bound_consumption() {
        let data = [0xa5; 17];
        for len in 1..=4 {
            let packet = Packet::Handshake {
                header: LongFields {
                    version: VERSION_1,
                    dcid: Span::EMPTY,
                    scid: Span::EMPTY,
                },
                length: integer(17 + u64::from(len)),
                number: PacketNumber { value: 0, len },
                payload: span(&data),
            };
            let wire = check_packet(packet, &data, 0);
            let mut independent = octets::Octets::with_slice(&wire);
            independent.get_u8().unwrap();
            independent.get_u32().unwrap();
            independent.get_bytes_with_u8_length().unwrap();
            independent.get_bytes_with_u8_length().unwrap();
            assert_eq!(independent.get_varint().unwrap(), independent.cap() as u64);
            let mut coalesced = wire.clone();
            coalesced.extend_from_slice(&wire);
            let (used, found) = ReadPacket::new(0).unwrap().feed(&coalesced).unwrap();
            assert!(found.is_last());
            assert_eq!(used, wire.len());
            let Packet::Handshake {
                header,
                number,
                payload,
                ..
            } = packet
            else {
                panic!()
            };
            assert!(
                Packet::Handshake {
                    header,
                    length: integer(0),
                    number,
                    payload
                }
                .emitter(&data)
                .is_err()
            );
        }
    }

    #[test]
    fn quic_retry_needs_a_token_and_a_complete_tag() {
        let header = LongFields {
            version: VERSION_1,
            dcid: Span::EMPTY,
            scid: Span::EMPTY,
        };
        let data = [0xa5; 16];
        for size in 0..=RETRY_TAG_LEN {
            let mut wire = drive::emit_in(
                long_write(
                    first_long(&header, PacketKind::Retry, 0).unwrap(),
                    &header,
                    &[],
                )
                .unwrap(),
                7,
            );
            wire.extend_from_slice(&data[..size]);
            let mut parser = ReadPacket::new(0).unwrap();
            parser.feed(&wire).unwrap();
            assert!(parser.end().is_err());
        }
        assert!(
            Packet::Retry {
                unused: 0,
                header,
                token: Span::EMPTY,
                tag: span(&data)
            }
            .emitter(&data)
            .is_err()
        );
    }

    #[test]
    fn quic_known_version_connection_ids_cannot_exceed_twenty_bytes() {
        let data = [0xa5; 21];
        for version in [VERSION_1, VERSION_2] {
            let header = LongFields {
                version,
                dcid: span(&data),
                scid: Span::EMPTY,
            };
            assert!(LongFields::emitter(&header, &data).is_err());
            let mut wire = vec![0xc0];
            wire.extend_from_slice(&version.to_be_bytes());
            wire.push(data.len() as u8);
            wire.extend_from_slice(&data);
            wire.push(0);
            assert!(ReadPacket::new(0).unwrap().feed(&wire).is_err());
        }
        assert!(ReadPacket::new(MAX_CID_LEN + 1).is_err());
    }

    #[test]
    fn quic_version_lists_are_nonempty_sequences_of_whole_versions() {
        let header = LongFields {
            version: 0,
            dcid: Span::EMPTY,
            scid: Span::EMPTY,
        };
        let data = [0xa5; 3];
        for size in 0..4 {
            let mut wire = drive::emit_in(long_write(0x80, &header, &[]).unwrap(), 7);
            wire.extend_from_slice(&data[..size]);
            let mut parser = ReadPacket::new(0).unwrap();
            parser.feed(&wire).unwrap();
            assert!(parser.end().is_err());
        }
    }

    #[test]
    fn quic_transport_parameters_round_trip_and_lengths_cover_encoded_values() {
        let data = [0xa5; 20];
        for (id, numbers) in [
            (1, [0, 4, MAX_VARINT]),
            (3, [1200, 1500, 65527]),
            (4, [0, 1, MAX_VARINT]),
            (5, [0, 17, 400]),
            (6, [0, 1, 800]),
            (7, [0, 2, 1000]),
            (8, [0, 1, MAX_STREAM_COUNT]),
            (9, [0, 4, MAX_STREAM_COUNT]),
            (10, [0, 3, 20]),
            (11, [0, 25, (1 << 14) - 1]),
            (14, [2, 8, MAX_VARINT]),
        ] {
            for number in numbers {
                let parameter = TransportParameter {
                    id: integer(id),
                    width: 2,
                    value: ParameterValue::Number(integer(number)),
                };
                let wire = check::<TransportParameter>(parameter, &[]);
                let mut independent = octets::Octets::with_slice(&wire);
                assert_eq!(independent.get_varint().unwrap(), id);
                assert_eq!(independent.get_varint().unwrap(), independent.cap() as u64);
                assert_eq!(independent.get_varint().unwrap(), number);
            }
        }
        for (id, length) in [
            (0, 0),
            (0, 20),
            (2, 16),
            (12, 0),
            (15, 0),
            (15, 20),
            (16, 20),
            (27, 20),
            (999, 0),
        ] {
            let parameter = TransportParameter {
                id: integer(id),
                width: 1,
                value: ParameterValue::Bytes(span(&data[..length])),
            };
            check::<TransportParameter>(parameter, &data);
        }
        let preferred = PreferredAddress {
            ipv4: [192, 0, 2, 1],
            ipv4_port: 443,
            ipv6: [0; 16],
            ipv6_port: 0,
            connection_id: span(&data),
            reset_token: [0x42; 16],
        };
        check::<PreferredAddress>(preferred, &data);
        check::<TransportParameter>(
            TransportParameter {
                id: integer(13),
                width: 1,
                value: ParameterValue::Preferred(preferred),
            },
            &data,
        );
    }

    #[test]
    fn quic_transport_parameters_enforce_numeric_bounds() {
        for (id, number) in [
            (3, 1199),
            (8, MAX_STREAM_COUNT + 1),
            (9, MAX_STREAM_COUNT + 1),
            (10, 21),
            (11, 1 << 14),
            (14, 1),
        ] {
            let parameter = TransportParameter {
                id: integer(id),
                width: 1,
                value: ParameterValue::Number(integer(number)),
            };
            assert!(TransportParameter::emitter(&parameter, &[]).is_err());
            let mut wire = drive::emit_in(VarInt::emitter(&parameter.id, &[]).unwrap(), 7);
            wire.extend(drive::emit_in(
                VarInt::emitter(&integer(u64::from(integer(number).width)), &[]).unwrap(),
                7,
            ));
            wire.extend(drive::emit_in(
                VarInt::emitter(&integer(number), &[]).unwrap(),
                7,
            ));
            assert!(TransportParameter::parser().feed(&wire).is_err());
        }
    }

    #[test]
    fn quic_transport_parameter_value_shapes_are_checked() {
        let data = [0xa5; 21];
        for (id, length) in [
            (0, 21),
            (2, 0),
            (2, 15),
            (2, 17),
            (12, 1),
            (15, 21),
            (16, 21),
        ] {
            let parameter = TransportParameter {
                id: integer(id),
                width: 1,
                value: ParameterValue::Bytes(span(&data[..length])),
            };
            assert!(TransportParameter::emitter(&parameter, &data).is_err());
            let mut wire = drive::emit_in(VarInt::emitter(&parameter.id, &[]).unwrap(), 7);
            wire.extend(drive::emit_in(
                Octets::emitter(&octets(&data[..length]), &data).unwrap(),
                7,
            ));
            assert!(TransportParameter::parser().feed(&wire).is_err());
        }
        for id in [1, 3, 4, 8, 10, 11, 14] {
            let mut wire = drive::emit_in(VarInt::emitter(&integer(id), &[]).unwrap(), 7);
            wire.extend(drive::emit_in(
                Octets::emitter(&octets(&[]), &[]).unwrap(),
                7,
            ));
            assert!(TransportParameter::parser().feed(&wire).is_err());
            let data = [0; 2];
            let mut wire = drive::emit_in(VarInt::emitter(&integer(id), &[]).unwrap(), 7);
            wire.extend(drive::emit_in(
                Octets::emitter(&octets(&data), &data).unwrap(),
                7,
            ));
            assert!(TransportParameter::parser().feed(&wire).is_err());
        }
        let preferred = PreferredAddress {
            connection_id: Span::EMPTY,
            ..PreferredAddress::EMPTY
        };
        assert!(PreferredAddress::emitter(&preferred, &[]).is_err());
    }

    #[test]
    fn quic_truncated_values_fail_instead_of_finishing_early() {
        let data = b"payload";
        let frame = Frame::Crypto(Crypto {
            offset: integer(400),
            data: octets(data),
        });
        let wire = check::<Frame>(frame, data);
        for cut in 1..wire.len() {
            let mut parser = Frame::parser();
            assert!(!parser.feed(&wire[..cut]).unwrap().1.is_last());
            assert!(parser.end().is_err());
        }
        let packet = Packet::Initial {
            header: LongFields {
                version: VERSION_1,
                dcid: span(data),
                scid: span(data),
            },
            token: octets(data),
            length: integer(data.len() as u64 + 2),
            number: PacketNumber { value: 256, len: 2 },
            payload: span(data),
        };
        let wire = check_packet(packet, data, 0);
        for cut in 1..wire.len() {
            let mut parser = ReadPacket::new(0).unwrap();
            assert!(!parser.feed(&wire[..cut]).unwrap().1.is_last());
            assert!(parser.end().is_err());
        }
    }

    #[test]
    fn quic_parser_views_match_the_message_values() {
        let data = b"view payload";
        let value = Frame::Crypto(Crypto {
            offset: VarInt { value: 7, width: 8 },
            data: Octets {
                data: span(data),
                width: 4,
            },
        });
        let wire = check::<Frame>(value, data);
        let mut view = Tree::default();
        assert_eq!(
            fictionet_codec::view::read(&mut Frame::parser(), &wire, 0, &mut view).unwrap(),
            wire.len()
        );
        let mut direct = Tree::default();
        Frame::show(&value, Name::Is("Frame"), 0, data, &mut direct);
        assert_eq!(view.leaves, direct.leaves);
        let parameter = TransportParameter {
            id: VarInt { value: 3, width: 8 },
            width: 4,
            value: ParameterValue::Number(VarInt {
                value: 1500,
                width: 8,
            }),
        };
        let wire = check::<TransportParameter>(parameter, &[]);
        let mut view = Tree::default();
        fictionet_codec::view::read(&mut TransportParameter::parser(), &wire, 0, &mut view)
            .unwrap();
        let mut direct = Tree::default();
        TransportParameter::show(
            &parameter,
            Name::Is("transport parameter"),
            0,
            &[],
            &mut direct,
        );
        assert_eq!(view.leaves, direct.leaves);
        let packet = Packet::Initial {
            header: LongFields {
                version: VERSION_2,
                dcid: span(data),
                scid: span(data),
            },
            token: octets(data),
            length: integer(data.len() as u64 + 2),
            number: PacketNumber { value: 257, len: 2 },
            payload: span(data),
        };
        let wire = check_packet(packet, data, 0);
        let mut view = Tree::default();
        fictionet_codec::view::read(&mut ReadPacket::new(0).unwrap(), &wire, 0, &mut view).unwrap();
        let mut direct = Tree::default();
        packet.show(data, &mut direct);
        assert_eq!(view.leaves, direct.leaves);
    }

    #[test]
    fn quic_parsers_reject_unrepresentable_and_oversized_messages() {
        let data = vec![0xa5; MAX_DATAGRAM + 1];
        let packet = Packet::Short {
            spin: false,
            key_phase: false,
            dcid: Span::EMPTY,
            number: PacketNumber { value: 0, len: 1 },
            payload: span(&data),
        };
        assert!(packet.emitter(&data).is_err());
        let mut wire = vec![0x40, 0];
        wire.extend_from_slice(&data);
        assert!(ReadPacket::new(0).unwrap().feed(&wire).is_err());
        let header = LongFields {
            version: VERSION_1,
            dcid: Span::EMPTY,
            scid: Span::EMPTY,
        };
        let mut wire = drive::emit_in(
            long_write(
                first_long(&header, PacketKind::Handshake, 3).unwrap(),
                &header,
                &[],
            )
            .unwrap(),
            7,
        );
        wire.extend(drive::emit_in(
            VarInt::emitter(&integer(3), &[]).unwrap(),
            7,
        ));
        assert!(ReadPacket::new(0).unwrap().feed(&wire).is_err());
        let invalid_span = Octets {
            data: Span {
                start: usize::MAX,
                end: usize::MAX,
            },
            width: 1,
        };
        assert!(Octets::emitter(&invalid_span, &[]).is_err());
        let valid = Octets {
            data: Span { start: 1, end: 1 },
            width: 1,
        };
        assert!(Octets::shifted(valid, usize::MAX).is_err());
    }
}
