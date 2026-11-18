//! QUIC integers, packet headers, frames, transport parameters and opaque
//! address tokens: RFC 8999, RFC 9000 sections 16 to 20, and RFC 9369.
//!
//! Header protection and payload protection are removed before parsing.
//! Payload spans refer to the complete message, as in declared layouts.

use fictionet_codec::emit::{PutArray, PutBytes, PutUint};
use fictionet_codec::layout::{Layout, List, ListOf, span_at};
use fictionet_codec::parse::Bytewise;
use fictionet_codec::parse::{Be, Seq, Span};
use fictionet_codec::view::{Name, Place, Value, View};
use fictionet_codec::{Emit, Fed, Flaw, Parse, layout};
#[cfg(test)]
use fictionet_core::FromIter;
use fictionet_core::{SM, Source, Time};

/// Default UDP port for QUIC.
pub const PORT: u16 = 443;
/// QUIC version 1 on the wire.
pub const VERSION_1: u32 = 0x0000_0001;
/// QUIC version 2 on the wire.
pub const VERSION_2: u32 = 0x6b33_43cf;
/// Version field of a Version Negotiation packet.
pub const VERSION_NEGOTIATION: u32 = 0;
/// Largest value representable by a QUIC variable-length integer.
pub const MAX_VARINT: u64 = (1 << 62) - 1;
/// Maximum connection ID length for QUIC versions 1 and 2, in bytes.
pub const MAX_CID_LEN: usize = 20;
/// Maximum connection ID length the version-independent header can represent, in bytes.
pub const MAX_ANY_CID_LEN: usize = 255;
/// Maximum datagram length accepted by the packet parser, in bytes.
pub const MAX_DATAGRAM: usize = 65_527;
/// Upper bound on payload length, in bytes.
pub const MAX_PAYLOAD: usize = MAX_DATAGRAM;
/// Maximum number of frames retained for a packet.
pub const MAX_FRAMES: usize = 1024;
/// Maximum number of packets retained for a coalesced datagram.
pub const MAX_COALESCED: usize = 16;
/// Maximum value accepted for a bidirectional or unidirectional stream count.
pub const MAX_STREAM_COUNT: u64 = 1 << 60;
/// Length of a stateless reset token, in bytes.
pub const RESET_TOKEN_LEN: usize = 16;
/// Length of a Retry integrity tag, in bytes.
pub const RETRY_TAG_LEN: usize = 16;
/// Limit on reassembly storage, in bytes.
pub const MAX_REASSEMBLY: usize = 65_536;

pub mod route;

/// Base frame tags and the low-bit flags carried by STREAM frame tags.
pub mod frame_type {
    /// Pads a packet with one byte.
    pub const PADDING: u64 = 0x00;
    /// Elicits an acknowledgment.
    pub const PING: u64 = 0x01;
    /// Acknowledges packet number ranges.
    pub const ACK: u64 = 0x02;
    /// Acknowledges ranges and reports ECN counts.
    pub const ACK_ECN: u64 = 0x03;
    /// Aborts the sending side of a stream.
    pub const RESET_STREAM: u64 = 0x04;
    /// Requests termination of the receiving side of a stream.
    pub const STOP_SENDING: u64 = 0x05;
    /// Carries handshake data.
    pub const CRYPTO: u64 = 0x06;
    /// Supplies an address-validation token for a future connection.
    pub const NEW_TOKEN: u64 = 0x07;
    /// Carries stream data.
    pub const STREAM: u64 = 0x08;
    /// STREAM flag indicating that an offset is encoded.
    pub const STREAM_OFF: u64 = 0x04;
    /// STREAM flag indicating that a data length is encoded.
    pub const STREAM_LEN: u64 = 0x02;
    /// STREAM flag marking the end of the stream.
    pub const STREAM_FIN: u64 = 0x01;
    /// Raises the connection-wide data limit.
    pub const MAX_DATA: u64 = 0x10;
    /// Raises the data limit of a stream.
    pub const MAX_STREAM_DATA: u64 = 0x11;
    /// Raises the limit on bidirectional streams.
    pub const MAX_STREAMS_BIDI: u64 = 0x12;
    /// Raises the limit on unidirectional streams.
    pub const MAX_STREAMS_UNI: u64 = 0x13;
    /// Reports that the connection-wide data limit blocked sending.
    pub const DATA_BLOCKED: u64 = 0x14;
    /// Reports that a stream data limit blocked sending.
    pub const STREAM_DATA_BLOCKED: u64 = 0x15;
    /// Reports that the bidirectional stream limit blocked opening a stream.
    pub const STREAMS_BLOCKED_BIDI: u64 = 0x16;
    /// Reports that the unidirectional stream limit blocked opening a stream.
    pub const STREAMS_BLOCKED_UNI: u64 = 0x17;
    /// Supplies a connection ID for future use.
    pub const NEW_CONNECTION_ID: u64 = 0x18;
    /// Retires a connection ID.
    pub const RETIRE_CONNECTION_ID: u64 = 0x19;
    /// Challenges the peer to validate a network path.
    pub const PATH_CHALLENGE: u64 = 0x1a;
    /// Echoes a path challenge.
    pub const PATH_RESPONSE: u64 = 0x1b;
    /// Closes a connection for a transport reason.
    pub const CONNECTION_CLOSE: u64 = 0x1c;
    /// Closes a connection for an application reason.
    pub const CONNECTION_CLOSE_APP: u64 = 0x1d;
    /// Confirms the handshake from the server.
    pub const HANDSHAKE_DONE: u64 = 0x1e;
}

/// QUIC transport error codes.
pub mod error_code {
    /// The connection closes without a transport error.
    pub const NO_ERROR: u64 = 0x00;
    /// The endpoint encountered an internal error.
    pub const INTERNAL_ERROR: u64 = 0x01;
    /// The server declined the connection.
    pub const CONNECTION_REFUSED: u64 = 0x02;
    /// The peer exceeded an advertised flow control limit.
    pub const FLOW_CONTROL_ERROR: u64 = 0x03;
    /// The peer exceeded an advertised stream count limit.
    pub const STREAM_LIMIT_ERROR: u64 = 0x04;
    /// A frame arrived in an invalid stream state.
    pub const STREAM_STATE_ERROR: u64 = 0x05;
    /// The final size of a stream is inconsistent.
    pub const FINAL_SIZE_ERROR: u64 = 0x06;
    /// A frame could not be decoded.
    pub const FRAME_ENCODING_ERROR: u64 = 0x07;
    /// A transport parameter is invalid.
    pub const TRANSPORT_PARAMETER_ERROR: u64 = 0x08;
    /// The peer supplied too many active connection IDs.
    pub const CONNECTION_ID_LIMIT_ERROR: u64 = 0x09;
    /// The peer violated a transport requirement.
    pub const PROTOCOL_VIOLATION: u64 = 0x0a;
    /// An address-validation token is invalid.
    pub const INVALID_TOKEN: u64 = 0x0b;
    /// The application requested that the connection close.
    pub const APPLICATION_ERROR: u64 = 0x0c;
    /// Handshake data exceeded the available buffer.
    pub const CRYPTO_BUFFER_EXCEEDED: u64 = 0x0d;
    /// The peer performed an invalid key update.
    pub const KEY_UPDATE_ERROR: u64 = 0x0e;
    /// The endpoint reached its packet protection usage limit.
    pub const AEAD_LIMIT_REACHED: u64 = 0x0f;
    /// No viable network path remains.
    pub const NO_VIABLE_PATH: u64 = 0x10;
    /// Base transport error code to which the TLS alert number is added.
    pub const CRYPTO_ERROR: u64 = 0x0100;
}

pub use self::varint::{Integer, PutInteger, VarInt, varint_len};

mod varint {
    use super::MAX_VARINT;
    use fictionet_codec::layout::{Layout, span_at};
    use fictionet_codec::parse::Bytewise;
    use fictionet_codec::view::{Name, Place, Value, View};
    use fictionet_codec::{Emit, Fed, Flaw, Parse};
    use fictionet_core::{SM, Source, Time};
    /// An integer retains its width because all four encodings are legal,
    /// including longer encodings of small values. Views retain their places.
    #[derive(Clone, Copy, Debug, PartialEq, Eq)]
    pub struct VarInt {
        /// Integer decoded from the low six bits and any continuation bytes.
        pub value: u64,
        /// Number of bytes in this encoding.
        pub width: u8,
    }

    /// Returns the shortest wire width in bytes, or `None` if the value exceeds 62 bits.
    #[must_use]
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
        ///
        /// # Errors
        ///
        /// Returns [`Flaw::Size`] if `value` exceeds 62 bits.
        pub fn new(value: u64) -> Result<Self, Flaw> {
            Ok(Self {
                value,
                width: varint_len(value).ok_or(Flaw::Size)? as u8,
            })
        }

        /// Whether the width is one of the four RFC 9000 has, and holds the
        /// value under the two bits that say the width.
        pub(super) const fn valid(self) -> bool {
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
            Self::try_from(value.value).map_err(|_| Flaw::Size)
        }
    }

    /// Reads one integer: the top two bits of its first byte say how many
    /// bytes it has.
    #[derive(Clone, Copy, Debug)]
    pub struct Integer {
        value: u64,
        have: u8,
        width: u8,
        given: bool,
        out: Option<Result<Fed<VarInt>, Flaw>>,
    }

    impl Default for Integer {
        fn default() -> Self {
            Self::EMPTY
        }
    }

    impl Integer {
        const EMPTY: Self = Self {
            value: 0,
            have: 0,
            width: 0,
            given: false,
            out: None,
        };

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
    }

    impl Bytewise for Integer {
        fn full(&self) -> bool {
            (self.given) || self.out.is_some()
        }

        fn byte(&mut self, byte: u8) {
            if self.full() {
                return;
            }

            if let Some(value) = self.take(byte) {
                self.out = Some(Ok(Fed::Last(value)));
            }
        }
    }
    impl SM<u8> for Integer {
        fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
            fictionet_codec::parse::pull(self, now, inputs)
        }
    }
    impl Source<Result<Fed<VarInt>, Flaw>> for Integer {
        fn next(&mut self) -> Option<Result<Fed<VarInt>, Flaw>> {
            self.out.take()
        }
    }
    impl Parse for Integer {
        type Out = VarInt;
        type Error = Flaw;
        fn end(&mut self) -> Result<(), Flaw> {
            if self.have == 0 || self.given {
                Ok(())
            } else {
                Err(Flaw::Cut)
            }
        }
        fn reset(&mut self) {
            *self = Self::EMPTY;
        }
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
        const fn new(value: VarInt) -> Result<Self, Flaw> {
            if !value.valid() {
                return Err(Flaw::Size);
            }
            let bytes = match value.width {
                1 => value.value << 56,
                2 => (value.value | 0x4000) << 48,
                4 => (value.value | 0x8000_0000) << 32,
                _ => value.value | 0xc000_0000_0000_0000,
            };
            Ok(Self {
                bytes,
                left: value.width,
            })
        }

        /// The next byte to write, if any is left.
        #[inline]
        const fn next(&mut self) -> Option<u8> {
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
        const fn write(&mut self, out: &mut [u8]) -> (usize, bool) {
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

    impl<'a> Layout<'a> for VarInt {
        type Value = Self;
        type Error = Flaw;
        type Parser = Integer;
        type Emitter = PutInteger;
        const EMPTY: Self = Self { value: 0, width: 1 };
        fn parser() -> Integer {
            Integer::EMPTY
        }
        fn emitter(value: &Self, _: &'a [u8]) -> Result<PutInteger, Flaw> {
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
    #[cfg(test)]
    #[test]
    fn integer_byte_parser_stays_stopped() {
        for first in 0..64u8 {
            for later in 0..=u8::MAX {
                let mut parser = Integer::default();
                parser.byte(first);
                assert!(parser.full());
                let finished = parser;
                parser.byte(later);
                assert_eq!(parser.value, finished.value);
                assert_eq!(parser.have, finished.have);
                assert_eq!(parser.width, finished.width);
                assert_eq!(parser.given, finished.given);
                assert_eq!(parser.out, finished.out);
            }
        }
    }
}

/// A QUIC integer length followed by bytes. The length value is derived
/// from the span; its original width is retained for a faithful view.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Octets {
    /// Span of the bytes following the length prefix.
    pub data: Span,
    /// Encoded width of the length prefix in bytes.
    pub width: u8,
}

/// Incrementally reads a QUIC integer length followed by that many bytes.
#[derive(Default)]
pub struct ReadOctets {
    integer: Integer,
    length: Option<VarInt>,
    left: usize,
    used: usize,
    done: bool,
    out: Option<Result<Fed<Octets>, Flaw>>,
}
impl ReadOctets {
    fn advance_byte(&mut self, byte: u8) -> Result<Option<Octets>, Flaw> {
        self.used = self.used.checked_add(1).ok_or(Flaw::Long)?;
        if self.length.is_none() {
            if let Some(length) = {
                let parser = &mut self.integer;
                parser.byte(byte);
                parser.next().transpose()?.map(Fed::found)
            } {
                self.left = usize::try_from(length)?;
                self.used.checked_add(self.left).ok_or(Flaw::Long)?;
                self.length = Some(length);
            }
        } else {
            self.left = self.left.checked_sub(1).ok_or(Flaw::Short)?;
        }
        Ok(self.complete())
    }

    fn complete(&self) -> Option<Octets> {
        if let Some(length) = self.length
            && self.left == 0
        {
            return Some(Octets {
                data: Span {
                    start: usize::from(length.width),
                    end: self.used,
                },
                width: length.width,
            });
        }
        None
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

    fn run(&mut self, bytes: &[u8]) -> usize {
        if self.full() || self.length.is_none() {
            return 0;
        }
        let count = bytes
            .len()
            .min(self.left)
            .min(usize::MAX.saturating_sub(self.used));
        let Some(part) = bytes.get(..count) else {
            return 0;
        };
        let Some((last, before)) = part.split_last() else {
            return 0;
        };
        let skipped = before.len();
        self.used = self.used.saturating_add(skipped);
        self.left = self.left.saturating_sub(skipped);
        self.byte(*last);
        count
    }
}
impl SM<u8> for ReadOctets {
    fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        fictionet_codec::parse::pull(self, now, inputs)
    }
}
impl Source<Result<Fed<Octets>, Flaw>> for ReadOctets {
    fn next(&mut self) -> Option<Result<Fed<Octets>, Flaw>> {
        self.out.take()
    }
}
impl Parse for ReadOctets {
    type Out = Octets;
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
    fn show<V: View>(&self, found: &Octets, place: Place<'_>, view: &mut V) {
        Octets::show_fields(
            found,
            Name::Is("octets"),
            place.fed,
            fictionet_codec::parse::rest(place.input, place.fed),
            view,
        );
    }
}
impl<'a> Layout<'a> for Octets {
    type Value = Self;
    type Error = Flaw;
    type Parser = ReadOctets;
    type Emitter = Seq<PutInteger, PutBytes<'a>>;
    const EMPTY: Self = Self {
        data: Span::EMPTY,
        width: 1,
    };
    fn parser() -> ReadOctets {
        ReadOctets::default()
    }
    fn emitter(value: &Self, bytes: &'a [u8]) -> Result<Self::Emitter, Flaw> {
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
        Self::wire_size(value)
    }
    fn shifted(value: Self, by: usize) -> Result<Self, Flaw> {
        Ok(Self {
            data: value.data.shifted(by).ok_or(Flaw::Long)?,
            ..value
        })
    }
    fn show<V: View>(value: &Self, name: Name, at: usize, bytes: &[u8], view: &mut V) {
        Self::show_fields(value, name, at, bytes, view);
    }
}
impl Octets {
    fn wire_size(value: &Self) -> usize {
        usize::from(value.width).saturating_add(value.data.len())
    }
    fn show_fields<V: View>(value: &Self, name: Name, at: usize, bytes: &[u8], view: &mut V) {
        view.open(name, span_at(at, Self::wire_size(value)));
        view.field(
            Name::Is("length"),
            span_at(at, usize::from(value.width)),
            Value::Number(value.data.len() as u128),
        );
        show_bytes(
            Name::Is("bytes"),
            span_at(
                at.saturating_add(usize::from(value.width)),
                value.data.len(),
            ),
            value.data,
            bytes,
            view,
        );
        view.close();
    }
}

fn show_bytes<V: View>(name: Name, span: Span, data: Span, bytes: &[u8], view: &mut V) {
    let place = Place {
        input: bytes,
        fed: 0,
        at: span,
    };
    view.field(name, span, place.bytes(data));
}

/// Failures reported while reading or writing QUIC wire structures.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// The underlying wire layout could not be read or written.
    Shape(Flaw),
    /// An offset, length, or acknowledgment range exceeds its representable bounds.
    Range,
    /// A frame or packet requiring a nonempty token carried an empty token.
    EmptyToken,
    /// A declared stream count exceeds the QUIC limit.
    StreamCount,
    /// A connection identifier or its sequence fields violate QUIC limits.
    ConnectionId,
    /// A reserved header bit in a protected packet is set.
    ReservedBits,
    /// The fixed bit of a supported QUIC packet is clear.
    FixedBit,
    /// The version is incompatible with the packet kind or its fields.
    Version,
    /// The packet number is invalid for its declared width.
    PacketNumber,
    /// A wire length is invalid or exceeds the datagram limit.
    Length,
    /// A transport parameter has the wrong representation or value for its ID.
    Parameter,
}
impl From<Flaw> for Error {
    fn from(error: Flaw) -> Self {
        Self::Shape(error)
    }
}

layout! {
    /// One additional acknowledgment range.
    pub struct AckRange {
        /// Gap below the preceding range, minus one missing packet.
        gap: VarInt,
        /// Number of additional packets in the range beyond its first packet.
        len: VarInt,
    }
}
layout! {
    /// Cumulative ECN counts for a packet number space.
    pub struct EcnCounts {
        /// Number of ECT(0) packets received.
        ect0: VarInt,
        /// Number of ECT(1) packets received.
        ect1: VarInt,
        /// Number of ECN-CE packets received.
        ce: VarInt,
    }
}
layout! {
    /// Header of an ACK or ACK_ECN frame.
    pub struct AckHead else Error {
        /// Largest packet number acknowledged.
        largest: VarInt,
        /// Encoded acknowledgment delay.
        delay: VarInt,
        /// Number of ranges after the first range.
        count: VarInt,
        /// Range length below the largest packet number, minus one.
        first_range: VarInt where { first_range.value <= largest.value, else Error::Range },
    }
}

/// Acknowledgment header and the encoded ranges after the first range.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Ack {
    /// Largest acknowledged number, delay, and range counts.
    pub head: AckHead,
    /// List of gap and range-length pairs following the header.
    pub ranges: List<AckRange>,
}

/// Incrementally reads and validates a frame acknowledgment and its ranges.
pub struct ReadAck {
    header: <AckHead as Layout<'static>>::Parser,
    range: <AckRange as Layout<'static>>::Parser,
    head: Option<AckHead>,
    used: usize,
    start: usize,
    count: usize,
    low: u64,
    done: bool,
    out: Option<Result<Fed<Ack>, Error>>,
}

fn range_low(low: u64, range: AckRange) -> Result<u64, Error> {
    low.checked_sub(range.gap.value)
        .and_then(|n| n.checked_sub(2))
        .and_then(|n| n.checked_sub(range.len.value))
        .ok_or(Error::Range)
}

impl ReadAck {
    fn advance_byte(&mut self, byte: u8) -> Result<Option<Ack>, Error> {
        self.used = self.used.checked_add(1).ok_or(Flaw::Long)?;
        if self.head.is_none() {
            if let Some(head) = {
                let parser = &mut self.header;
                parser.byte(byte);
                parser.next().transpose()?.map(Fed::found)
            } {
                self.start = self.used;
                self.low = head
                    .largest
                    .value
                    .checked_sub(head.first_range.value)
                    .ok_or(Error::Range)?;
                self.head = Some(head);
            }
        } else if let Some(range) = {
            let parser = &mut self.range;
            parser.byte(byte);
            parser.next().transpose()?.map(Fed::found)
        } {
            self.low = range_low(self.low, range)?;
            self.count = self.count.checked_add(1).ok_or(Flaw::Long)?;
            self.range.reset();
        }
        self.complete()
    }

    fn complete(&self) -> Result<Option<Ack>, Error> {
        if let Some(head) = self.head {
            let count = usize::try_from(head.count)?;
            if self.count == count {
                return Ok(Some(Ack {
                    head,
                    ranges: List::new(
                        Span {
                            start: self.start,
                            end: self.used,
                        },
                        count,
                    ),
                }));
            }
        }
        Ok(None)
    }
}

impl Bytewise for ReadAck {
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
impl SM<u8> for ReadAck {
    fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        fictionet_codec::parse::pull(self, now, inputs)
    }
}
impl Source<Result<Fed<Ack>, Error>> for ReadAck {
    fn next(&mut self) -> Option<Result<Fed<Ack>, Error>> {
        self.out.take()
    }
}
impl Parse for ReadAck {
    type Out = Ack;
    type Error = Error;
    fn end(&mut self) -> Result<(), Error> {
        if self.done || self.used == 0 {
            Ok(())
        } else {
            Err(Flaw::Cut.into())
        }
    }
    fn reset(&mut self) {
        *self = Ack::parser();
    }
    fn show<V: View>(&self, found: &Ack, place: Place<'_>, view: &mut V) {
        Ack::show_fields(
            found,
            Name::Is("acknowledgment"),
            place.fed,
            fictionet_codec::parse::rest(place.input, place.fed),
            view,
        );
    }
}
impl<'a> Layout<'a> for Ack {
    type Value = Self;
    type Error = Error;
    type Parser = ReadAck;
    type Emitter = Seq<<AckHead as Layout<'a>>::Emitter, PutBytes<'a>>;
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
            out: None,
        }
    }
    fn emitter(value: &Self, bytes: &'a [u8]) -> Result<Self::Emitter, Error> {
        if value.head.count.value != value.ranges.count as u64 {
            return Err(Error::Range);
        }
        let mut low = value
            .head
            .largest
            .value
            .checked_sub(value.head.first_range.value)
            .ok_or(Error::Range)?;
        let mut result = Ok(());
        for range in value.ranges.items(bytes) {
            if result.is_ok() {
                match range_low(low, range) {
                    Ok(next) => low = next,
                    Err(error) => result = Err(error),
                }
            }
        }
        result?;
        Ok(Seq::new(
            AckHead::emitter(&value.head, bytes)?,
            ListOf::<AckRange>::emitter(&value.ranges, bytes)?,
        ))
    }
    fn size(value: &Self) -> usize {
        Self::wire_size(value)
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
        Self::show_fields(value, name, at, bytes, view);
    }
}
impl Ack {
    fn wire_size(value: &Self) -> usize {
        AckHead::size(&value.head).saturating_add(value.ranges.span.len())
    }
    fn show_fields<V: View>(value: &Self, name: Name, at: usize, bytes: &[u8], view: &mut V) {
        view.open(name, span_at(at, Self::wire_size(value)));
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

layout! {
    /// Acknowledgment carrying cumulative ECN counts.
    pub struct AckEcn else Error {
        /// Packet ranges and acknowledgment delay.
        ack: Ack,
        /// Cumulative ECN counts.
        counts: EcnCounts,
    }
}
layout! {
    /// Abrupt termination of a stream by its sender.
    pub struct ResetStream {
        /// Stream identifier.
        stream: VarInt,
        /// Application error code for the reset.
        error_code: VarInt,
        /// Final stream size in bytes.
        final_size: VarInt,
    }
}
layout! {
    /// Request for the peer to abort transmission on a stream.
    pub struct StopSending {
        /// Stream identifier.
        stream: VarInt,
        /// Application error code for the request.
        error_code: VarInt,
    }
}
layout! {
    /// A range of handshake data at the current encryption level.
    pub struct Crypto else Error {
        /// Byte offset in the handshake data at this encryption level.
        offset: VarInt,
        /// Length-prefixed handshake bytes.
        data: Octets where { end_fits(offset.value, data.data.len()), else Error::Range },
    }
}
layout! {
    /// Address-validation token to use in a future connection.
    pub struct NewToken else Error {
        /// Nonempty opaque token.
        token: Octets where { !token.data.is_empty(), else Error::EmptyToken },
    }
}
layout! {
    /// Stream data with an implicit zero offset and no explicit length.
    pub struct Stream else Error {
        /// Stream identifier.
        id: VarInt,
        /// Data occupying the rest of the packet.
        data: bytes where { end_fits(0, data.len()), else Error::Range },
    }
}
layout! {
    /// Stream data with an explicit offset and no explicit length.
    pub struct StreamOffset else Error {
        /// Stream identifier.
        id: VarInt,
        /// Byte offset in the stream.
        offset: VarInt,
        /// Data occupying the rest of the packet.
        data: bytes where { end_fits(offset.value, data.len()), else Error::Range },
    }
}
layout! {
    /// Length-prefixed stream data with an implicit zero offset.
    pub struct StreamLength else Error {
        /// Stream identifier.
        id: VarInt,
        /// Length-prefixed stream data.
        data: Octets where { end_fits(0, data.data.len()), else Error::Range },
    }
}
layout! {
    /// Stream data with explicit offset and length.
    pub struct StreamOffsetLength else Error {
        /// Stream identifier.
        id: VarInt,
        /// Byte offset in the stream.
        offset: VarInt,
        /// Length-prefixed stream data.
        data: Octets where { end_fits(offset.value, data.data.len()), else Error::Range },
    }
}
layout! {
    /// A frame body carrying one variable-length integer limit or sequence number.
    pub struct Limit {
        /// Limit or sequence number, as determined by the frame type.
        value: VarInt,
    }
}
layout! {
    /// A data limit or blocked offset for a specific stream.
    pub struct StreamLimit {
        /// Stream identifier.
        stream: VarInt,
        /// Stream data limit in bytes.
        value: VarInt,
    }
}
layout! {
    /// A limit on the number of streams of one directionality.
    pub struct StreamCount else Error {
        /// Number of streams allowed or reported blocked.
        value: VarInt where { value.value <= MAX_STREAM_COUNT, else Error::StreamCount },
    }
}
layout! {
    /// Advertisement of a connection ID and its reset token.
    pub struct NewConnectionId else Error {
        /// Sequence number assigned to this connection ID.
        sequence: VarInt,
        /// Retire connection IDs with sequence numbers below this value.
        retire_prior_to: VarInt where { retire_prior_to.value <= sequence.value, else Error::ConnectionId },
        /// Nonempty connection ID for the peer to use.
        id: bytes(u8) where { !id.is_empty() && id.len() <= MAX_CID_LEN, else Error::ConnectionId },
        /// Stateless reset token for this connection ID.
        reset_token: [u8; RESET_TOKEN_LEN],
    }
}
layout! {
    /// Opaque payload carried by a path challenge or response.
    pub struct PathData {
        /// Eight bytes sent by the challenger and echoed by the responder.
        data: [u8; 8],
    }
}
layout! {
    /// Connection close carrying a transport error code.
    pub struct ConnectionClose {
        /// QUIC transport error code.
        error_code: VarInt,
        /// Frame type that triggered the error, or zero if unspecified.
        frame_type: VarInt,
        /// Optional diagnostic reason bytes.
        reason: Octets,
    }
}
layout! {
    /// Connection close carrying an application error code.
    pub struct ApplicationClose {
        /// Application error code.
        error_code: VarInt,
        /// Optional diagnostic reason bytes.
        reason: Octets,
    }
}

layout! {
    /// Base frame tags must use their shortest encoding, one byte.
    /// Repeated feeding reads a padding run as individual padding frames.
    pub enum Frame: u8 else Error {
        /// Single padding byte.
        Padding([u8; 0]) = 0x00,
        /// Probe with no frame body.
        Ping([u8; 0]) = 0x01,
        /// Acknowledgment of packet ranges.
        Ack(Ack) = 0x02,
        /// Acknowledgment of packet ranges with ECN counts.
        AckEcn(AckEcn) = 0x03,
        /// Sender aborts a stream.
        ResetStream(ResetStream) = 0x04,
        /// Receiver requests that the sender stop.
        StopSending(StopSending) = 0x05,
        /// Handshake data.
        Crypto(Crypto) = 0x06,
        /// Token for a future connection.
        NewToken(NewToken) = 0x07,
        /// Stream data extending to the packet end, starting at offset zero.
        Stream(Stream) = 0x08,
        /// Stream data extending to the packet end, with FIN and an implicit zero offset.
        StreamFin(Stream) = 0x09,
        /// Length-prefixed stream data starting at offset zero.
        StreamLength(StreamLength) = 0x0a,
        /// Length-prefixed stream data with FIN and an implicit zero offset.
        StreamLengthFin(StreamLength) = 0x0b,
        /// Stream data with an offset and an implicit length.
        StreamOffset(StreamOffset) = 0x0c,
        /// Stream data with FIN, an offset, and an implicit length.
        StreamOffsetFin(StreamOffset) = 0x0d,
        /// Stream data with an offset and length.
        StreamOffsetLength(StreamOffsetLength) = 0x0e,
        /// Stream data with FIN, an offset, and a length.
        StreamOffsetLengthFin(StreamOffsetLength) = 0x0f,
        /// Updates the connection data limit.
        MaxData(Limit) = 0x10,
        /// Updates the data limit of a stream.
        MaxStreamData(StreamLimit) = 0x11,
        /// Updates the bidirectional stream count limit.
        MaxStreamsBidi(StreamCount) = 0x12,
        /// Updates the unidirectional stream count limit.
        MaxStreamsUni(StreamCount) = 0x13,
        /// Reports sending blocked at the connection data limit.
        DataBlocked(Limit) = 0x14,
        /// Reports sending blocked at a stream data limit.
        StreamDataBlocked(StreamLimit) = 0x15,
        /// Reports opening bidirectional streams blocked at the stream limit.
        StreamsBlockedBidi(StreamCount) = 0x16,
        /// Reports opening unidirectional streams blocked at the stream limit.
        StreamsBlockedUni(StreamCount) = 0x17,
        /// Supplies another connection ID.
        NewConnectionId(NewConnectionId) = 0x18,
        /// Retires a connection ID by sequence number.
        RetireConnectionId(Limit) = 0x19,
        /// Asks the peer to validate a path.
        PathChallenge(PathData) = 0x1a,
        /// Answers a path challenge.
        PathResponse(PathData) = 0x1b,
        /// Closes a connection with a transport error.
        ConnectionClose(ConnectionClose) = 0x1c,
        /// Closes a connection with an application error.
        ApplicationClose(ApplicationClose) = 0x1d,
        /// Confirms the handshake from the server.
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
    /// Version and connection IDs common to QUIC long headers.
    pub struct LongFields else Error {
        /// QUIC version on the wire.
        version: u32 be,
        /// Length-prefixed destination connection ID.
        dcid: bytes(u8) where { !matches!(version, VERSION_1 | VERSION_2) || dcid.len() <= MAX_CID_LEN, else Error::ConnectionId },
        /// Length-prefixed source connection ID.
        scid: bytes(u8) where { !matches!(version, VERSION_1 | VERSION_2) || scid.len() <= MAX_CID_LEN, else Error::ConnectionId },
    }
}
layout! {
    /// One supported version in a Version Negotiation packet.
    pub struct Version {
        /// Version number on the wire.
        value: u32 be,
    }
}

/// Truncated packet number and its encoded width.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PacketNumber {
    /// Packet number bits carried on the wire.
    pub value: u32,
    /// Encoded packet number length in bytes.
    pub len: u8,
}

impl PacketNumber {
    fn valid(self) -> bool {
        self.len >= 1
            && self.len <= 4
            && u64::from(self.value) < (1u64 << u32::from(self.len).saturating_mul(8))
    }
    /// Starts reading a packet number of the specified width.
    ///
    /// # Errors
    ///
    /// Returns [`Error::PacketNumber`] if the width is outside one to four bytes.
    pub const fn parser(len: u8) -> Result<ReadPacketNumber, Error> {
        if len == 0 || len > 4 {
            return Err(Error::PacketNumber);
        }
        Ok(ReadPacketNumber {
            value: 0,
            have: 0,
            len,
            out: None,
        })
    }
    /// Creates an emitter for the encoded packet number.
    ///
    /// # Errors
    ///
    /// Returns [`Error::PacketNumber`] if the width is invalid or the value does not fit.
    pub fn emitter(self) -> Result<PutPacketNumber, Error> {
        if !self.valid() {
            return Err(Error::PacketNumber);
        }
        Ok(PutPacketNumber { value: self, at: 0 })
    }
}

/// Incrementally reads the configured number of packet number bytes.
pub struct ReadPacketNumber {
    value: u32,
    have: u8,
    len: u8,
    out: Option<Result<Fed<PacketNumber>, Error>>,
}
impl ReadPacketNumber {
    fn advance_byte(&mut self, byte: u8) -> Option<PacketNumber> {
        self.value = (self.value << 8) | u32::from(byte);
        self.have = self.have.saturating_add(1);
        if self.have == self.len {
            Some(PacketNumber {
                value: self.value,
                len: self.len,
            })
        } else {
            None
        }
    }
}

impl Bytewise for ReadPacketNumber {
    fn full(&self) -> bool {
        (self.have == self.len) || self.out.is_some()
    }

    fn byte(&mut self, byte: u8) {
        if self.full() {
            return;
        }

        if let Some(value) = self.advance_byte(byte) {
            self.out = Some(Ok(Fed::Last(value)));
        }
    }
}
impl SM<u8> for ReadPacketNumber {
    fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        fictionet_codec::parse::pull(self, now, inputs)
    }
}
impl Source<Result<Fed<PacketNumber>, Error>> for ReadPacketNumber {
    fn next(&mut self) -> Option<Result<Fed<PacketNumber>, Error>> {
        self.out.take()
    }
}
impl Parse for ReadPacketNumber {
    type Out = PacketNumber;
    type Error = Error;
    fn end(&mut self) -> Result<(), Error> {
        if self.have == self.len {
            Ok(())
        } else {
            Err(Flaw::Cut.into())
        }
    }
    fn reset(&mut self) {
        self.value = 0;
        self.have = 0;
        self.out = None;
    }
    fn show<V: View>(&self, found: &PacketNumber, place: Place<'_>, view: &mut V) {
        view.field(
            Name::Is("packet number"),
            place.at,
            Value::Number(u128::from(found.value)),
        );
    }
}
/// Writes the truncated packet number in big-endian order.
pub struct PutPacketNumber {
    value: PacketNumber,
    at: u8,
}
impl Emit for PutPacketNumber {
    fn emit(&mut self, out: &mut [u8]) -> (usize, bool) {
        let mut used = 0usize;
        while used < out.len() {
            if self.at >= self.value.len {
                break;
            }
            let shift = u32::from(self.value.len.saturating_sub(self.at).saturating_sub(1)) * 8;
            out[used] = self.value.value.checked_shr(shift).map_or(0, |n| n as u8);
            self.at = self.at.saturating_add(1);
            used = used.saturating_add(1);
        }
        (used, self.at >= self.value.len)
    }
}

/// Packet with any required header and payload protection already removed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Packet {
    /// Version Negotiation response with a list of supported versions.
    VersionNegotiation {
        /// Unused low seven bits of the first byte.
        unused: u8,
        /// Version and connection ID fields.
        header: LongFields,
        /// Body listing the peer’s offered version numbers.
        versions: List<Version>,
    },
    /// Packet for an unsupported version, with an opaque body.
    OtherVersion {
        /// Low seven bits of the first byte.
        bits: u8,
        /// Version and connection ID fields.
        header: LongFields,
        /// Uninterpreted bytes following the invariant header.
        data: Span,
    },
    /// Retry response with its address-validation token and integrity tag.
    Retry {
        /// Unused low four bits of the first byte.
        unused: u8,
        /// Version and connection ID fields.
        header: LongFields,
        /// Span of the opaque Retry token.
        token: Span,
        /// Span of the Retry integrity tag.
        tag: Span,
    },
    /// Initial packet with a token and an explicit body length.
    Initial {
        /// Version and connection ID fields.
        header: LongFields,
        /// Address-validation token, which can be empty.
        token: Octets,
        /// Combined length of the encoded packet number and payload.
        length: VarInt,
        /// Truncated packet number.
        number: PacketNumber,
        /// Span of the unprotected packet payload.
        payload: Span,
    },
    /// Zero-RTT packet carrying early application data.
    ZeroRtt {
        /// Version and connection ID fields.
        header: LongFields,
        /// Combined length of the encoded packet number and payload.
        length: VarInt,
        /// Truncated packet number.
        number: PacketNumber,
        /// Span of the unprotected packet payload.
        payload: Span,
    },
    /// Handshake packet with an explicit body length.
    Handshake {
        /// Version and connection ID fields.
        header: LongFields,
        /// Combined length of the encoded packet number and payload.
        length: VarInt,
        /// Truncated packet number.
        number: PacketNumber,
        /// Span of the unprotected packet payload.
        payload: Span,
    },
    /// Short-header packet whose payload extends to the end of the datagram.
    Short {
        /// Latency measurement spin bit.
        spin: bool,
        /// Key phase bit.
        key_phase: bool,
        /// Span of the destination connection identifier.
        dcid: Span,
        /// Truncated packet number.
        number: PacketNumber,
        /// Span of the unprotected packet payload.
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
const fn long_kind(version: u32, first: u8) -> PacketKind {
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
const fn first_long(header: &LongFields, kind: PacketKind, low: u8) -> Result<u8, Error> {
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
/// Incremental packet parser for datagrams after protection is removed.
pub struct ReadPacket {
    at: PacketAt,
    kind: PacketKind,
    first: u8,
    short_len: usize,
    header_parser: <LongFields as Layout<'static>>::Parser,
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
    out: Option<Result<Fed<Packet>, Error>>,
}
impl ReadPacket {
    /// Starts a packet parser with the destination ID width used by short headers.
    ///
    /// # Errors
    ///
    /// Returns [`Error::ConnectionId`] if the width exceeds [`MAX_CID_LEN`].
    pub fn new(short_dcid_len: usize) -> Result<Self, Error> {
        if short_dcid_len > MAX_CID_LEN {
            return Err(Error::ConnectionId);
        }
        Ok(Self {
            out: None,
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

impl ReadPacket {
    fn first_byte(&mut self, byte: u8) -> Result<(), Error> {
        self.first = byte;
        if byte & 128 != 0 {
            self.at = PacketAt::Header;
        } else {
            if byte & 64 == 0 {
                return Err(Error::FixedBit);
            }
            if byte & 0x18 != 0 {
                return Err(Error::ReservedBits);
            }
            self.kind = PacketKind::Short;
            self.left = self.short_len;
            self.start = self.used;
            self.at = PacketAt::Destination;
            self.destination()?;
        }
        Ok(())
    }

    fn header_byte(&mut self, byte: u8) -> Result<(), Error> {
        if let Some(header) = {
            let parser = &mut self.header_parser;
            parser.byte(byte);
            parser.next().transpose()?.map(Fed::found)
        } {
            self.header = LongFields::shifted(header, 1)?;
            self.kind = long_kind(header.version, self.first);
            if !matches!(self.kind, PacketKind::Other | PacketKind::Negotiation)
                && self.first & 64 == 0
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
            self.finish_header();
        }
        Ok(())
    }

    fn length_byte(&mut self, byte: u8) -> Result<(), Error> {
        if let Some(length) = {
            let parser = &mut self.integer;
            parser.byte(byte);
            parser.next().transpose()?.map(Fed::found)
        } {
            self.length = length;
            let number_len = (self.first & 3).saturating_add(1);
            let length = usize::try_from(length)?;
            self.left = length
                .checked_sub(usize::from(number_len))
                .ok_or(Error::Length)?;
            if self
                .used
                .checked_add(length)
                .is_none_or(|end| end > MAX_DATAGRAM)
            {
                return Err(Error::Length);
            }
            self.number_parser = Some(PacketNumber::parser(number_len)?);
            self.at = PacketAt::Number;
        }
        Ok(())
    }

    fn number_byte(&mut self, byte: u8) -> Result<Option<Packet>, Error> {
        let Some(parser) = self.number_parser.as_mut() else {
            return Err(Error::PacketNumber);
        };
        if let Some(number) = {
            parser.byte(byte);
            parser.next().transpose()?.map(Fed::found)
        } {
            self.number = number;
            self.body_start = self.used;
            self.at = PacketAt::Body;
            if self.bounded() && self.left == 0 {
                return match self.finish() {
                    Ok(value) => Ok(Some(value)),
                    Err(error) => Err(error),
                };
            }
        }
        Ok(None)
    }

    fn advance_byte(&mut self, byte: u8) -> Result<Option<Packet>, Error> {
        self.spend(1)?;
        match self.at {
            PacketAt::First => self.first_byte(byte)?,
            PacketAt::Header => self.header_byte(byte)?,
            PacketAt::Destination => {
                self.left = self.left.checked_sub(1).ok_or(Error::Length)?;
                self.destination()?;
            }
            PacketAt::Token => {
                if let Some(token) = {
                    let parser = &mut self.token_parser;
                    parser.byte(byte);
                    parser.next().transpose()?.map(Fed::found)
                } {
                    self.token = Octets::shifted(token, self.start)?;
                    self.at = PacketAt::Length;
                }
            }
            PacketAt::Length => self.length_byte(byte)?,
            PacketAt::Number => return self.number_byte(byte),
            PacketAt::Body => {
                if self.bounded() {
                    self.left = self.left.checked_sub(1).ok_or(Error::Length)?;
                    if self.left == 0 {
                        return match self.finish() {
                            Ok(value) => Ok(Some(value)),
                            Err(error) => Err(error),
                        };
                    }
                }
            }
            PacketAt::Done => {}
        }
        Ok(None)
    }
    const fn finish_header(&mut self) {
        self.start = self.used;
        self.body_start = self.used;
        self.at = match self.kind {
            PacketKind::Initial => PacketAt::Token,
            PacketKind::ZeroRtt | PacketKind::Handshake => PacketAt::Length,
            _ => PacketAt::Body,
        };
    }
    const fn bounded(&self) -> bool {
        matches!(
            self.kind,
            PacketKind::Initial | PacketKind::ZeroRtt | PacketKind::Handshake
        )
    }
    fn destination(&mut self) -> Result<(), Error> {
        if self.left == 0 {
            self.dcid = Span {
                start: self.start,
                end: self.used,
            };
            self.number_parser = Some(PacketNumber::parser((self.first & 3).saturating_add(1))?);
            self.at = PacketAt::Number;
        }
        Ok(())
    }
}

impl Bytewise for ReadPacket {
    fn full(&self) -> bool {
        self.at == PacketAt::Done || self.out.is_some()
    }

    fn byte(&mut self, byte: u8) {
        if self.full() {
            return;
        }

        match self.advance_byte(byte) {
            Ok(None) => {}
            Ok(Some(value)) => {
                self.at = PacketAt::Done;
                self.out = Some(Ok(Fed::Last(value)));
            }
            Err(error) => {
                self.at = PacketAt::Done;
                self.out = Some(Err(error));
            }
        }
    }

    fn run(&mut self, bytes: &[u8]) -> usize {
        if self.full() {
            return 0;
        }
        if self.at == PacketAt::Token {
            let available = bytes
                .len()
                .min(self.token_parser.left.saturating_sub(1))
                .min(MAX_DATAGRAM.saturating_sub(self.used));
            let Some(bytes) = bytes.get(..available) else {
                return 0;
            };
            let count = self.token_parser.run(bytes);
            self.used = self.used.saturating_add(count);
            return count;
        }
        let available = match self.at {
            PacketAt::Destination => self.left,
            PacketAt::Body if self.bounded() => self.left,
            PacketAt::Body => bytes.len(),
            _ => return 0,
        };
        let count = bytes
            .len()
            .min(available)
            .min(MAX_DATAGRAM.saturating_sub(self.used));
        let Some(part) = bytes.get(..count) else {
            return 0;
        };
        let Some((last, before)) = part.split_last() else {
            return 0;
        };
        let skipped = before.len();
        self.used = self.used.saturating_add(skipped);
        if self.at == PacketAt::Destination || self.bounded() {
            self.left = self.left.saturating_sub(skipped);
        }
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
        if matches!(self.at, PacketAt::First | PacketAt::Done) {
            return Ok(());
        }
        if self.at == PacketAt::Body && !self.bounded() {
            self.out = Some(Ok(Fed::Last(self.finish()?)));
            return Ok(());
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
        self.out = None;
    }
    fn show<V: View>(&self, found: &Packet, place: Place<'_>, view: &mut V) {
        match place.at.of(place.input) {
            Some(message) => found.show(message, place.at.start, view),
            None => found.show(&[], place.at.start, view),
        }
    }
}
type LongWrite<'a> = Seq<PutArray<1>, <LongFields as Layout<'a>>::Emitter>;
type BodyWrite<'a> = Seq<PutInteger, Seq<PutPacketNumber, PutBytes<'a>>>;
/// Incremental writer for any packet recognized by [`ReadPacket`].
pub enum PutPacket<'a> {
    /// Long header, Initial token, and numbered body.
    Initial(Seq<LongWrite<'a>, Seq<<Octets as Layout<'a>>::Emitter, BodyWrite<'a>>>),
    /// Zero-RTT or Handshake long header and numbered body.
    Protected(Seq<LongWrite<'a>, BodyWrite<'a>>),
    /// Short header with an implicit payload length.
    Short(Seq<PutArray<1>, Seq<PutBytes<'a>, Seq<PutPacketNumber, PutBytes<'a>>>>),
    /// Version Negotiation or other-version packet.
    Unnumbered(Seq<LongWrite<'a>, PutBytes<'a>>),
    /// Retry packet with its token and integrity tag.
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
fn body_write(
    length: VarInt,
    number: PacketNumber,
    payload: Span,
    bytes: &[u8],
) -> Result<BodyWrite<'_>, Error> {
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

fn initial_write<'a>(
    header: &LongFields,
    token: &Octets,
    length: VarInt,
    number: PacketNumber,
    payload: Span,
    bytes: &'a [u8],
) -> Result<PutPacket<'a>, Error> {
    let number_writer = body_write(length, number, payload, bytes)?;
    let first = first_long(header, PacketKind::Initial, number.len.saturating_sub(1))?;
    Ok(PutPacket::Initial(Seq::new(
        long_write(first, header, bytes)?,
        Seq::new(Octets::emitter(token, bytes)?, number_writer),
    )))
}

fn protected_write<'a>(
    header: &LongFields,
    kind: PacketKind,
    length: VarInt,
    number: PacketNumber,
    payload: Span,
    bytes: &'a [u8],
) -> Result<PutPacket<'a>, Error> {
    let body = body_write(length, number, payload, bytes)?;
    let first = first_long(header, kind, number.len.saturating_sub(1))?;
    Ok(PutPacket::Protected(Seq::new(
        long_write(first, header, bytes)?,
        body,
    )))
}

fn short_flags(spin: bool, key_phase: bool, number_len: u8) -> u8 {
    0x40 | u8::from(spin) << 5 | u8::from(key_phase) << 2 | number_len.saturating_sub(1)
}

fn short_write(
    spin: bool,
    key_phase: bool,
    dcid: Span,
    number: PacketNumber,
    payload: Span,
    bytes: &[u8],
) -> Result<PutPacket<'_>, Error> {
    if dcid.len() > MAX_CID_LEN {
        return Err(Error::ConnectionId);
    }
    let pn = number.emitter()?;
    Ok(PutPacket::Short(Seq::new(
        PutArray::new([short_flags(spin, key_phase, number.len)]),
        Seq::new(
            PutBytes::new(dcid.of(bytes).ok_or(Flaw::Span)?),
            Seq::new(pn, PutBytes::new(payload.of(bytes).ok_or(Flaw::Span)?)),
        ),
    )))
}

fn retry_write<'a>(
    unused: u8,
    header: &LongFields,
    token: Span,
    tag: Span,
    bytes: &'a [u8],
) -> Result<PutPacket<'a>, Error> {
    if unused > 0x0f || token.is_empty() || tag.len() != RETRY_TAG_LEN {
        return Err(Error::EmptyToken);
    }
    let first = first_long(header, PacketKind::Retry, unused)?;
    Ok(PutPacket::Retry(Seq::new(
        long_write(first, header, bytes)?,
        Seq::new(
            PutBytes::new(token.of(bytes).ok_or(Flaw::Span)?),
            PutBytes::new(tag.of(bytes).ok_or(Flaw::Span)?),
        ),
    )))
}

impl Packet {
    /// Creates an emitter using this packet’s spans into `bytes`.
    ///
    /// # Errors
    ///
    /// Returns an error if a field is invalid for the packet type or a span is outside `bytes`.
    pub fn emitter<'a>(&self, bytes: &'a [u8]) -> Result<PutPacket<'a>, Error> {
        if self.size() > MAX_DATAGRAM {
            return Err(Error::Length);
        }
        match *self {
            Self::Initial {
                header,
                token,
                length,
                number,
                payload,
            } => initial_write(&header, &token, length, number, payload, bytes),
            Self::ZeroRtt {
                header,
                length,
                number,
                payload,
            }
            | Self::Handshake {
                header,
                length,
                number,
                payload,
            } => {
                let kind = if matches!(self, Self::ZeroRtt { .. }) {
                    PacketKind::ZeroRtt
                } else {
                    PacketKind::Handshake
                };
                protected_write(&header, kind, length, number, payload, bytes)
            }
            Self::Short {
                spin,
                key_phase,
                dcid,
                number,
                payload,
            } => short_write(spin, key_phase, dcid, number, payload, bytes),
            Self::VersionNegotiation {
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
            Self::OtherVersion { bits, header, data } => {
                if matches!(header.version, 0 | VERSION_1 | VERSION_2) || bits > 0x7f {
                    return Err(Error::Version);
                }
                Ok(PutPacket::Unnumbered(Seq::new(
                    long_write(0x80 | bits, &header, bytes)?,
                    PutBytes::new(data.of(bytes).ok_or(Flaw::Span)?),
                )))
            }
            Self::Retry {
                unused,
                header,
                token,
                tag,
            } => retry_write(unused, &header, token, tag, bytes),
        }
    }
    /// Returns the encoded packet size in bytes.
    #[must_use]
    pub fn size(&self) -> usize {
        match self {
            Self::Initial {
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
            Self::ZeroRtt {
                header,
                length,
                number,
                payload,
            }
            | Self::Handshake {
                header,
                length,
                number,
                payload,
            } => 1usize
                .saturating_add(LongFields::size(header))
                .saturating_add(VarInt::size(length))
                .saturating_add(usize::from(number.len))
                .saturating_add(payload.len()),
            Self::Short {
                dcid,
                number,
                payload,
                ..
            } => 1usize
                .saturating_add(dcid.len())
                .saturating_add(usize::from(number.len))
                .saturating_add(payload.len()),
            Self::VersionNegotiation {
                header, versions, ..
            } => 1usize
                .saturating_add(LongFields::size(header))
                .saturating_add(versions.span.len()),
            Self::OtherVersion { header, data, .. } => 1usize
                .saturating_add(LongFields::size(header))
                .saturating_add(data.len()),
            Self::Retry {
                header, token, tag, ..
            } => 1usize
                .saturating_add(LongFields::size(header))
                .saturating_add(token.len())
                .saturating_add(tag.len()),
        }
    }
}

/// Server endpoint addresses and connection identity advertised for migration.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PreferredAddress {
    /// Preferred IPv4 address, or all zeroes when absent.
    pub ipv4: [u8; 4],
    /// UDP port for the IPv4 address.
    pub ipv4_port: u16,
    /// Preferred IPv6 address, or all zeroes when absent.
    pub ipv6: [u8; 16],
    /// UDP port for the IPv6 address.
    pub ipv6_port: u16,
    /// Span of the connection ID to use for the preferred address.
    pub connection_id: Span,
    /// Stateless reset token associated with the advertised connection ID.
    pub reset_token: [u8; RESET_TOKEN_LEN],
}

/// Incrementally reads the preferred-address transport parameter value.
pub struct ReadPreferredAddress {
    value: PreferredAddress,
    have: usize,
    cid_len: usize,
    done: bool,
    out: Option<Result<Fed<PreferredAddress>, Error>>,
}
impl ReadPreferredAddress {
    fn advance_byte(&mut self, byte: u8) -> Result<Option<PreferredAddress>, Error> {
        self.header_byte(byte)?;
        self.finish_byte()
    }

    fn header_byte(&mut self, byte: u8) -> Result<(), Error> {
        match self.have {
            0..=3 => {
                let Some(slot) = self.value.ipv4.get_mut(self.have) else {
                    return Err(Flaw::Long.into());
                };
                *slot = byte;
            }
            4..=5 => self.value.ipv4_port = (self.value.ipv4_port << 8) | u16::from(byte),
            6..=21 => {
                let Some(slot) = self.value.ipv6.get_mut(self.have.saturating_sub(6)) else {
                    return Err(Flaw::Long.into());
                };
                *slot = byte;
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
                    let Some(slot) = self
                        .value
                        .reset_token
                        .get_mut(self.have.saturating_sub(token))
                    else {
                        return Err(Flaw::Long.into());
                    };
                    *slot = byte;
                }
            }
        }
        Ok(())
    }

    fn finish_byte(&mut self) -> Result<Option<PreferredAddress>, Error> {
        self.have = self.have.checked_add(1).ok_or(Flaw::Long)?;
        Ok(
            if self.have == 41usize.checked_add(self.cid_len).ok_or(Flaw::Long)? {
                Some(self.value)
            } else {
                None
            },
        )
    }
}

impl Bytewise for ReadPreferredAddress {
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
impl SM<u8> for ReadPreferredAddress {
    fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        fictionet_codec::parse::pull(self, now, inputs)
    }
}
impl Source<Result<Fed<PreferredAddress>, Error>> for ReadPreferredAddress {
    fn next(&mut self) -> Option<Result<Fed<PreferredAddress>, Error>> {
        self.out.take()
    }
}
impl Parse for ReadPreferredAddress {
    type Out = PreferredAddress;
    type Error = Error;
    fn end(&mut self) -> Result<(), Error> {
        if self.done || self.have == 0 {
            Ok(())
        } else {
            Err(Flaw::Cut.into())
        }
    }
    fn reset(&mut self) {
        *self = PreferredAddress::parser();
    }
    fn show<V: View>(&self, found: &PreferredAddress, place: Place<'_>, view: &mut V) {
        PreferredAddress::show_fields(
            found,
            Name::Is("preferred address"),
            place.fed,
            fictionet_codec::parse::rest(place.input, place.fed),
            view,
        );
    }
}
type Address4Write = Seq<PutArray<4>, PutUint<2, Be>>;
type Address6Write = Seq<PutArray<16>, PutUint<2, Be>>;
impl<'a> Layout<'a> for PreferredAddress {
    type Value = Self;
    type Error = Error;
    type Parser = ReadPreferredAddress;
    type Emitter =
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
            out: None,
            done: false,
        }
    }
    fn emitter(value: &Self, bytes: &'a [u8]) -> Result<Self::Emitter, Error> {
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
        Self::wire_size(value)
    }
    fn shifted(value: Self, by: usize) -> Result<Self, Flaw> {
        Ok(Self {
            connection_id: value.connection_id.shifted(by).ok_or(Flaw::Long)?,
            ..value
        })
    }
    fn show<V: View>(value: &Self, name: Name, at: usize, bytes: &[u8], view: &mut V) {
        Self::show_fields(value, name, at, bytes, view);
    }
}
impl PreferredAddress {
    const fn wire_size(value: &Self) -> usize {
        41usize.saturating_add(value.connection_id.len())
    }
    fn show_fields<V: View>(value: &Self, name: Name, at: usize, bytes: &[u8], view: &mut V) {
        view.open(name, span_at(at, Self::wire_size(value)));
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
        show_bytes(
            Name::Is("connection id"),
            span_at(at.saturating_add(25), value.connection_id.len()),
            value.connection_id,
            bytes,
            view,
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

/// Wire representations of transport parameter values.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ParameterValue {
    /// A single QUIC variable-length integer.
    Number(VarInt),
    /// The structured preferred-address parameter.
    Preferred(PreferredAddress),
    /// Byte range for opaque parameters and parameters carrying connection IDs or tokens.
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
    const fn valid(self, id: u64) -> bool {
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
    /// Transport parameter identifier in its original wire width.
    pub id: VarInt,
    /// Encoded width in bytes of the parameter value length.
    pub width: u8,
    /// Decoded representation of the parameter value.
    pub value: ParameterValue,
}

enum ParameterBody {
    Number(Integer),
    Preferred(<PreferredAddress as Layout<'static>>::Parser),
    Bytes,
}
/// Incremental reader for one transport parameter and its length-delimited body.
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
    out: Option<Result<Fed<TransportParameter>, Error>>,
}

impl ReadTransportParameter {
    fn finish(&self) -> Result<TransportParameter, Error> {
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
        Ok(TransportParameter {
            id,
            width: self.length.ok_or(Flaw::Short)?.width,
            value,
        })
    }
    fn advance_byte(&mut self, byte: u8) -> Result<Option<TransportParameter>, Error> {
        self.used = self.used.checked_add(1).ok_or(Flaw::Long)?;
        if self.id.is_none() {
            if let Some(id) = {
                let parser = &mut self.integer;
                parser.byte(byte);
                parser.next().transpose()?.map(Fed::found)
            } {
                self.id = Some(id);
                self.body = match id.value {
                    0x01 | 0x03..=0x0b | 0x0e => ParameterBody::Number(Integer::default()),
                    0x0d => ParameterBody::Preferred(PreferredAddress::parser()),
                    _ => ParameterBody::Bytes,
                };
                self.integer.reset();
            }
        } else if self.length.is_none() {
            if let Some(length) = {
                let parser = &mut self.integer;
                parser.byte(byte);
                parser.next().transpose()?.map(Fed::found)
            } {
                self.left = usize::try_from(length)?;
                self.used.checked_add(self.left).ok_or(Flaw::Long)?;
                self.start = self.used;
                self.length = Some(length);
                if self.left == 0 {
                    return match self.finish() {
                        Ok(value) => Ok(Some(value)),
                        Err(error) => Err(error),
                    };
                }
            }
        } else {
            self.left = self.left.checked_sub(1).ok_or(Flaw::Short)?;
            let found = match &mut self.body {
                ParameterBody::Number(p) => {
                    let parser = p;
                    parser.byte(byte);
                    parser.next().transpose()?.map(Fed::found)
                }
                .map(ParameterValue::Number),
                ParameterBody::Preferred(p) => {
                    let parser = p;
                    parser.byte(byte);
                    parser.next().transpose()?.map(Fed::found)
                }
                .map(ParameterValue::Preferred),
                ParameterBody::Bytes => None,
            };
            return self.finish_body_byte(found);
        }
        Ok(None)
    }

    fn finish_body_byte(
        &mut self,
        found: Option<ParameterValue>,
    ) -> Result<Option<TransportParameter>, Error> {
        if let Some(found) = found {
            self.found = Some(found.shifted(self.start)?);
            if self.left != 0 {
                return Err(Flaw::Spare.into());
            }
        }
        if self.left == 0 {
            return match self.finish() {
                Ok(value) => Ok(Some(value)),
                Err(error) => Err(error),
            };
        }
        Ok(None)
    }
}

impl Bytewise for ReadTransportParameter {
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

    fn run(&mut self, bytes: &[u8]) -> usize {
        if self.full() || self.length.is_none() || !matches!(self.body, ParameterBody::Bytes) {
            return 0;
        }
        let count = bytes
            .len()
            .min(self.left)
            .min(usize::MAX.saturating_sub(self.used));
        let Some(part) = bytes.get(..count) else {
            return 0;
        };
        let Some((last, before)) = part.split_last() else {
            return 0;
        };
        let skipped = before.len();
        self.used = self.used.saturating_add(skipped);
        self.left = self.left.saturating_sub(skipped);
        self.byte(*last);
        count
    }
}
impl SM<u8> for ReadTransportParameter {
    fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        fictionet_codec::parse::pull(self, now, inputs)
    }
}
impl Source<Result<Fed<TransportParameter>, Error>> for ReadTransportParameter {
    fn next(&mut self) -> Option<Result<Fed<TransportParameter>, Error>> {
        self.out.take()
    }
}
impl Parse for ReadTransportParameter {
    type Out = TransportParameter;
    type Error = Error;
    fn end(&mut self) -> Result<(), Error> {
        if self.done || self.used == 0 {
            Ok(())
        } else {
            Err(Flaw::Cut.into())
        }
    }
    fn reset(&mut self) {
        *self = TransportParameter::parser();
    }
    fn show<V: View>(&self, found: &TransportParameter, place: Place<'_>, view: &mut V) {
        TransportParameter::show_fields(
            found,
            Name::Is("transport parameter"),
            place.fed,
            fictionet_codec::parse::rest(place.input, place.fed),
            view,
        );
    }
}
/// Incremental writer for a transport parameter value.
pub enum PutParameterValue<'a> {
    /// Variable-length integer.
    Number(PutInteger),
    /// Structured preferred address.
    Preferred(<PreferredAddress as Layout<'a>>::Emitter),
    /// Opaque parameter bytes.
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
impl<'a> Layout<'a> for TransportParameter {
    type Value = Self;
    type Error = Error;
    type Parser = ReadTransportParameter;
    type Emitter = Seq<PutInteger, Seq<PutInteger, PutParameterValue<'a>>>;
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
            out: None,
            done: false,
        }
    }
    fn emitter(value: &Self, bytes: &'a [u8]) -> Result<Self::Emitter, Error> {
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
        Self::wire_size(value)
    }
    fn shifted(value: Self, by: usize) -> Result<Self, Flaw> {
        Ok(Self {
            value: value.value.shifted(by)?,
            ..value
        })
    }
    fn show<V: View>(value: &Self, name: Name, at: usize, bytes: &[u8], view: &mut V) {
        Self::show_fields(value, name, at, bytes, view);
    }
}
impl TransportParameter {
    fn wire_size(value: &Self) -> usize {
        VarInt::size(&value.id)
            .saturating_add(usize::from(value.width))
            .saturating_add(value.value.size())
    }
    fn show_fields<V: View>(value: &Self, name: Name, at: usize, bytes: &[u8], view: &mut V) {
        view.open(name, span_at(at, Self::wire_size(value)));
        VarInt::show(&value.id, Name::Is("identifier"), at, bytes, view);
        let at = at.saturating_add(VarInt::size(&value.id));
        view.field(
            Name::Is("length"),
            span_at(at, usize::from(value.width)),
            Value::Number(value.value.size() as u128),
        );
        let at = at.saturating_add(usize::from(value.width));
        match value.value {
            ParameterValue::Number(n) => VarInt::show(&n, Name::Is("value"), at, bytes, view),
            ParameterValue::Preferred(p) => {
                PreferredAddress::show(&p, Name::Is("preferred address"), at, bytes, view);
            }
            ParameterValue::Bytes(data) => show_bytes(
                Name::Is("value"),
                span_at(at, data.len()),
                data,
                bytes,
                view,
            ),
        }
        view.close();
    }
}

struct PacketViewFields {
    first: Result<u8, Error>,
    header: Option<LongFields>,
    number: Option<PacketNumber>,
    token: Option<Octets>,
    length: Option<VarInt>,
}

impl PacketViewFields {
    const fn unnumbered(first: Result<u8, Error>, header: LongFields) -> Self {
        Self {
            first,
            header: Some(header),
            number: None,
            token: None,
            length: None,
        }
    }
}

impl Packet {
    fn view_fields(&self) -> PacketViewFields {
        match *self {
            Self::Initial {
                header,
                token,
                length,
                number,
                ..
            } => PacketViewFields {
                first: first_long(&header, PacketKind::Initial, number.len.saturating_sub(1)),
                header: Some(header),
                number: Some(number),
                token: Some(token),
                length: Some(length),
            },
            Self::ZeroRtt {
                header,
                length,
                number,
                ..
            }
            | Self::Handshake {
                header,
                length,
                number,
                ..
            } => {
                let kind = if matches!(self, Self::ZeroRtt { .. }) {
                    PacketKind::ZeroRtt
                } else {
                    PacketKind::Handshake
                };
                PacketViewFields {
                    first: first_long(&header, kind, number.len.saturating_sub(1)),
                    header: Some(header),
                    number: Some(number),
                    token: None,
                    length: Some(length),
                }
            }
            Self::Short {
                spin,
                key_phase,
                number,
                ..
            } => PacketViewFields {
                first: Ok(short_flags(spin, key_phase, number.len)),
                header: None,
                number: Some(number),
                token: None,
                length: None,
            },
            Self::VersionNegotiation { unused, header, .. } => {
                PacketViewFields::unnumbered(Ok(0x80 | unused), header)
            }
            Self::OtherVersion { bits, header, .. } => {
                PacketViewFields::unnumbered(Ok(0x80 | bits), header)
            }
            Self::Retry { unused, header, .. } => {
                PacketViewFields::unnumbered(first_long(&header, PacketKind::Retry, unused), header)
            }
        }
    }

    /// Displays the packet and its fields at the given base byte position.
    pub fn show<V: View>(&self, bytes: &[u8], base: usize, view: &mut V) {
        view.open(Name::Is("packet"), span_at(base, self.size()));
        let at = self.show_header(bytes, base, view);
        self.show_body(bytes, at, view);
        view.close();
    }

    fn show_header<V: View>(&self, bytes: &[u8], base: usize, view: &mut V) -> usize {
        let fields = self.view_fields();
        match fields.first {
            Ok(n) => view.field(
                Name::Is("flags"),
                span_at(base, 1),
                Value::Number(u128::from(n)),
            ),
            Err(_) => view.field(Name::Is("flags"), span_at(base, 1), Value::Missing),
        }
        let mut at = base.saturating_add(1);
        if let Some(header) = fields.header {
            LongFields::show(&header, Name::Is("header"), at, bytes, view);
            at = at.saturating_add(LongFields::size(&header));
        } else if let Self::Short { dcid, .. } = *self {
            show_bytes(
                Name::Is("destination connection id"),
                span_at(at, dcid.len()),
                dcid,
                bytes,
                view,
            );
            at = at.saturating_add(dcid.len());
        }
        if let Some(token) = fields.token {
            Octets::show(&token, Name::Is("token"), at, bytes, view);
            at = at.saturating_add(Octets::size(&token));
        }
        if let Some(length) = fields.length {
            VarInt::show(&length, Name::Is("length"), at, bytes, view);
            at = at.saturating_add(VarInt::size(&length));
        }
        if let Some(number) = fields.number {
            view.field(
                Name::Is("packet number"),
                span_at(at, usize::from(number.len)),
                Value::Number(u128::from(number.value)),
            );
            at = at.saturating_add(usize::from(number.len));
        }
        at
    }

    fn show_body<V: View>(&self, bytes: &[u8], at: usize, view: &mut V) {
        match *self {
            Self::VersionNegotiation { versions, .. } => {
                ListOf::<Version>::show(&versions, Name::Is("versions"), at, bytes, view);
            }
            Self::Retry { token, tag, .. } => {
                show_bytes(
                    Name::Is("token"),
                    span_at(at, token.len()),
                    token,
                    bytes,
                    view,
                );
                show_bytes(
                    Name::Is("integrity tag"),
                    span_at(at.saturating_add(token.len()), tag.len()),
                    tag,
                    bytes,
                    view,
                );
            }
            Self::Initial { payload, .. }
            | Self::ZeroRtt { payload, .. }
            | Self::Handshake { payload, .. }
            | Self::Short { payload, .. }
            | Self::OtherVersion { data: payload, .. } => show_bytes(
                Name::Is("payload"),
                span_at(at, payload.len()),
                payload,
                bytes,
                view,
            ),
        }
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
                assert_eq!(piece.len(), left);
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
        assert_eq!(wire.len(), L::size(&value));
        let mut first = None;
        for cut in 0..=wire.len() {
            let found = read(L::parser(), &wire, cut)
                .map_err(Into::into)?
                .ok_or(Flaw::Short)?;
            if let Some(expected) = &first {
                assert_eq!(&found, expected);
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
    fn octets(bytes: &[u8]) -> Octets {
        Octets {
            data: span(bytes),
            width: 8,
        }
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
                value.data = at_zero(value.data);
            }
            Frame::StreamLength(value) | Frame::StreamLengthFin(value) => {
                octets_at_zero(&mut value.data);
            }
            Frame::StreamOffsetLength(value) | Frame::StreamOffsetLengthFin(value) => {
                octets_at_zero(&mut value.data);
            }
            Frame::NewConnectionId(value) => value.id = at_zero(value.id),
            Frame::ConnectionClose(value) => octets_at_zero(&mut value.reason),
            Frame::ApplicationClose(value) => octets_at_zero(&mut value.reason),
            _ => {}
        }
        frame
    }
    fn check_frame(frame: Frame, source: &[u8]) -> Result<Vec<u8>, Error> {
        let wire = check::<Frame>(frame, source)?;
        let found = read(Frame::parser(), &wire, wire.len() / 2)?.ok_or(Flaw::Short)?;
        assert_eq!(frame_at_zero(found), frame_at_zero(frame));
        Ok(wire)
    }
    #[test]
    fn integers_preserve_values_and_widths_at_every_boundary() -> Result<(), Flaw> {
        for value in [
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
            let shortest = VarInt::new(value)?;
            assert_eq!(varint_len(value), Some(usize::from(shortest.width)));
            for width in [1, 2, 4, 8] {
                let input = VarInt { value, width };
                if !input.valid() {
                    assert!(VarInt::emitter(&input, &[]).is_err());
                    continue;
                }
                let wire = check::<VarInt>(input, &[])?;
                let mut independent = octets::Octets::with_slice(&wire);
                let number = independent.get_varint().map_err(|_| Flaw::Short)?;
                assert!(number == value && independent.cap() == 0);
                for cut in 0..=wire.len() {
                    assert_eq!(read(VarInt::parser(), &wire, cut)?, Some(input));
                }
            }
        }
        for value in [MAX_VARINT.saturating_add(1), u64::MAX] {
            assert!(VarInt::new(value).is_err());
        }
        Ok(())
    }
    #[test]
    fn integers_stop_before_the_next_value_and_reset() -> Result<(), Flaw> {
        let values = [
            VarInt::new(63)?,
            VarInt::new(16384)?,
            VarInt::new(MAX_VARINT)?,
        ];
        let mut wire = Vec::new();
        for value in values {
            wire.extend(drive::emit_in(VarInt::emitter(&value, &[])?, 1));
        }
        let outputs = drive::same_however_cut(VarInt::parser, &wire)?;
        assert!(outputs.iter().map(|fed| (*fed).found()).eq(values));
        Ok(())
    }
    #[test]
    fn octet_lengths_cover_exactly_their_spans() -> Result<(), Flaw> {
        for length in [0, 1, 63, 64, 257] {
            let source = vec![0xa5; length];
            let value = octets(&source);
            let wire = check::<Octets>(value, &source)?;
            let found = read(Octets::parser(), &wire, length / 2)?.ok_or(Flaw::Short)?;
            assert!(found.width == value.width && found.data.of(&wire) == Some(source.as_slice()));
            let mut independent = octets::Octets::with_slice(&wire);
            let n = independent.get_varint().map_err(|_| Flaw::Short)?;
            assert!(n == length as u64 && independent.cap() == length);
        }
        Ok(())
    }
    fn control_frames(id: VarInt, data: &[u8]) -> [Frame; 14] {
        let limit = Limit { value: id };
        let stream_limit = StreamLimit {
            stream: id,
            value: integer(id.value + 1),
        };
        let count = StreamCount { value: id };
        [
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
        ]
    }

    #[test]
    fn every_base_frame_preserves_its_fields_at_every_cut() -> Result<(), Error> {
        for n in [0, 7, 16384] {
            let data = b"stream data";
            let id = integer(n);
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
            ];
            for frame in frames.into_iter().chain(control_frames(id, data)) {
                check_frame(frame, data)?;
            }
        }
        Ok(())
    }

    #[test]
    fn acknowledgments_count_ranges_and_reject_underflow() -> Result<(), Error> {
        for count in 0..=3u8 {
            let range = AckRange {
                gap: integer(1),
                len: integer(2),
            };
            let mut bytes = Vec::new();
            for _ in 0..count {
                bytes.extend(check::<AckRange>(range, &[])?);
            }
            let head = AckHead {
                largest: integer(100),
                delay: integer(2),
                count: integer(u64::from(count)),
                first_range: integer(3),
            };
            let ack = Ack {
                head,
                ranges: List::new(span(&bytes), usize::from(count)),
            };
            check_frame(Frame::Ack(ack), &bytes)?;
            check_frame(
                Frame::AckEcn(AckEcn {
                    ack,
                    counts: EcnCounts {
                        ect0: integer(1),
                        ect1: integer(2),
                        ce: integer(3),
                    },
                }),
                &bytes,
            )?;
            let invalid = Ack {
                head: AckHead {
                    largest: integer(1),
                    ..head
                },
                ..ack
            };
            if count > 0 {
                assert!(Ack::emitter(&invalid, &bytes).is_err());
            }
            let invalid = Ack {
                head: AckHead {
                    count: integer(u64::from(count.saturating_add(1))),
                    ..head
                },
                ..ack
            };
            assert!(Ack::emitter(&invalid, &bytes).is_err());
        }
        assert!(read(Ack::parser(), &[0, 0, 1, 0, 0, 0], 2).is_err());
        Ok(())
    }
    #[test]
    fn acknowledgments_accept_ranges_within_the_packet_extent() -> Result<(), Error> {
        let mut wire = vec![2, 0x48, 0x02, 0, 0x44, 0x01, 0];
        wire.resize(2057, 0);
        let found = read(Frame::parser(), &wire, 7)?.ok_or(Flaw::Short)?;
        match found {
            Frame::Ack(ack) => {
                assert_eq!(ack.head.largest.value, 2050);
                assert_eq!(ack.head.count.value, 1025);
                assert_eq!(
                    ack.ranges.span,
                    Span {
                        start: 7,
                        end: 2057
                    }
                );
                check_frame(Frame::Ack(ack), &wire)?;
            }
            _ => panic!("expected acknowledgment"),
        }
        assert!(read(Frame::parser(), &wire[..2056], 7).is_err());
        wire[2] = 1;
        assert!(read(Frame::parser(), &wire, 7).is_err());
        Ok(())
    }

    #[test]
    fn frame_tags_are_minimal_known_values() -> Result<(), Error> {
        for value in [0, 1, 2, 8, 30] {
            for width in [2, 4, 8] {
                let wire = drive::emit_in(VarInt::emitter(&VarInt { value, width }, &[])?, 8);
                assert!(read(Frame::parser(), &wire, 1).is_err());
            }
        }
        for tag in 0x1f..=0x3f {
            assert!(read(Frame::parser(), &[tag], 0).is_err());
        }
        Ok(())
    }
    #[test]
    fn frame_constraints_apply_to_lengths_offsets_counts_and_ids() -> Result<(), Error> {
        let source = [0xa5; 21];
        for n in [
            MAX_STREAM_COUNT,
            MAX_STREAM_COUNT.saturating_add(1),
            MAX_VARINT,
        ] {
            let count = StreamCount { value: integer(n) };
            assert_eq!(
                StreamCount::emitter(&count, &[]).is_ok(),
                (n <= MAX_STREAM_COUNT)
            );
        }
        for length in 0..=source.len() {
            let data = source.get(..length).ok_or(Flaw::Span)?;
            let token = NewToken {
                token: octets(data),
            };
            assert_eq!(NewToken::emitter(&token, data).is_ok(), (length > 0));
            let cid = NewConnectionId {
                sequence: integer(1),
                retire_prior_to: integer(1),
                id: span(data),
                reset_token: [0; 16],
            };
            assert_eq!(
                NewConnectionId::emitter(&cid, data).is_ok(),
                (length > 0 && length <= MAX_CID_LEN)
            );
        }
        let reversed = NewConnectionId {
            sequence: integer(1),
            retire_prior_to: integer(2),
            id: span(&source),
            reset_token: [0; 16],
        };
        assert!(NewConnectionId::emitter(&reversed, &source).is_err());
        for offset in [MAX_VARINT.saturating_sub(1), MAX_VARINT] {
            for length in 0..=2 {
                let data = source.get(..length).ok_or(Flaw::Span)?;
                let value = Crypto {
                    offset: integer(offset),
                    data: octets(data),
                };
                assert_eq!(
                    Crypto::emitter(&value, data).is_ok(),
                    (offset
                        .checked_add(length as u64)
                        .is_some_and(|n| n <= MAX_VARINT))
                );
            }
        }
        Ok(())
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

    fn check_packet(packet: Packet, source: &[u8], short_len: usize) -> Result<Vec<u8>, Error> {
        let wire = drive::emit_in(packet.emitter(source)?, 3);
        assert_eq!(wire.len(), packet.size());
        for cut in 0..=wire.len() {
            let found = read(ReadPacket::new(short_len)?, &wire, cut)?.ok_or(Flaw::Short)?;
            assert_eq!(packet_at_zero(found), packet_at_zero(packet));
            let mut tree = Tree::default();
            found.show(&wire, 0, &mut tree);
            tree.closed();
        }
        Ok(wire)
    }
    #[test]
    fn packet_versions_and_number_widths_preserve_headers() -> Result<(), Error> {
        let bytes = [0xa5; 32];
        for version in [VERSION_1, VERSION_2] {
            for len in 1..=4 {
                let header = LongFields {
                    version,
                    dcid: span(bytes.get(..8).ok_or(Flaw::Span)?),
                    scid: Span::EMPTY,
                };
                let number = PacketNumber { value: 17, len };
                let payload = span(bytes.get(..10).ok_or(Flaw::Span)?);
                let length = integer(10u64.saturating_add(u64::from(len)));
                let packet = Packet::Initial {
                    header,
                    token: octets(bytes.get(..3).ok_or(Flaw::Span)?),
                    length,
                    number,
                    payload,
                };
                let wire = check_packet(packet, &bytes, 0)?;
                if version == VERSION_1 {
                    let mut copy = wire.clone();
                    let other =
                        quiche::Header::from_slice(&mut copy, 0).map_err(|_| Error::Length)?;
                    assert!(other.version == version && other.ty == quiche::Type::Initial);
                    assert_eq!(Some(other.dcid.as_ref()), header.dcid.of(&bytes));
                }
                check_packet(
                    Packet::ZeroRtt {
                        header,
                        length,
                        number,
                        payload,
                    },
                    &bytes,
                    0,
                )?;
                check_packet(
                    Packet::Handshake {
                        header,
                        length,
                        number,
                        payload,
                    },
                    &bytes,
                    0,
                )?;
                check_packet(
                    Packet::Retry {
                        unused: 9,
                        header,
                        token: span(bytes.get(..3).ok_or(Flaw::Span)?),
                        tag: span(bytes.get(..16).ok_or(Flaw::Span)?),
                    },
                    &bytes,
                    0,
                )?;
            }
        }
        Ok(())
    }

    #[test]
    fn short_packet_headers_preserve_connection_id_and_flags() -> Result<(), Error> {
        let bytes = [0xa5; 32];
        for short_len in [0, 1, 20] {
            for spin in [false, true] {
                for key_phase in [false, true] {
                    let packet = Packet::Short {
                        spin,
                        key_phase,
                        dcid: span(bytes.get(..short_len).ok_or(Flaw::Span)?),
                        number: PacketNumber { value: 257, len: 2 },
                        payload: span(&bytes),
                    };
                    check_packet(packet, &bytes, short_len)?;
                }
            }
        }
        Ok(())
    }
    #[test]
    fn invariant_headers_preserve_unknown_versions_and_version_lists() -> Result<(), Error> {
        let mut versions = Vec::new();
        for value in [VERSION_1, VERSION_2] {
            versions.extend(check::<Version>(Version { value }, &[])?);
        }
        let header = LongFields {
            version: 0,
            dcid: Span::EMPTY,
            scid: Span::EMPTY,
        };
        check_packet(
            Packet::VersionNegotiation {
                unused: 0,
                header,
                versions: List::new(span(&versions), 2),
            },
            &versions,
            0,
        )?;
        let bytes = [0xa5; 255];
        let header = LongFields {
            version: 0x1234_5678,
            dcid: span(&bytes),
            scid: Span::EMPTY,
        };
        check_packet(
            Packet::OtherVersion {
                bits: 0,
                header,
                data: span(&bytes),
            },
            &bytes,
            0,
        )?;
        for body in [&[][..], &[1, 2, 3][..]] {
            let mut wire = vec![0x80, 0, 0, 0, 0, 0, 0];
            wire.extend_from_slice(body);
            assert!(read(ReadPacket::new(0)?, &wire, 3).is_err());
        }
        Ok(())
    }
    #[test]
    fn packet_bits_lengths_and_truncation_are_checked() -> Result<(), Error> {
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
                1u32.checked_shl(u32::from(len).saturating_mul(8))
                    .ok_or(Error::PacketNumber)?
                    .saturating_sub(1)
            };
            let number = PacketNumber { value, len };
            let wire = drive::emit_in(number.emitter()?, 1);
            for cut in 0..=wire.len() {
                assert_eq!(read(PacketNumber::parser(len)?, &wire, cut)?, Some(number));
            }
        }
        for first in [0, 0x18, 0x58, 0x48] {
            assert!(read(ReadPacket::new(0)?, &[first, 0], 1).is_err());
        }
        let wire = [0xe0, 0, 0, 0, 1, 0, 0, 1, 0];
        let mut parser = ReadPacket::new(0)?;
        let mut piece = Piece::new(&wire[..]);
        parser.step(Time(1), &mut piece);
        assert!(matches!(parser.next(), Some(Ok(Fed::Last(_)))));
        assert!(piece.is_empty());
        for end in 1..wire.len() {
            assert!(read(ReadPacket::new(0)?, wire.get(..end).ok_or(Flaw::Span)?, 0).is_err());
        }
        assert!(read(ReadPacket::new(0)?, &[0xe0, 0, 0, 0, 1, 0, 0, 0], 0).is_err());
        assert!(read(ReadPacket::new(0)?, &[0xf0, 0, 0, 0, 1, 0, 0], 0).is_err());
        Ok(())
    }
    #[test]
    fn transport_parameters_enforce_numeric_bounds() -> Result<(), Error> {
        for id in 0..=17 {
            for number in [
                0,
                1,
                2,
                20,
                21,
                1199,
                1200,
                16383,
                16384,
                MAX_STREAM_COUNT,
                MAX_STREAM_COUNT.saturating_add(1),
            ] {
                let value = ParameterValue::Number(integer(number));
                let parameter = TransportParameter {
                    id: integer(id),
                    width: 8,
                    value,
                };
                let allowed = match id {
                    1 | 4..=7 => true,
                    3 => number >= 1200,
                    8 | 9 => number <= MAX_STREAM_COUNT,
                    10 => number <= 20,
                    11 => number < 16384,
                    14 => number >= 2,
                    _ => false,
                };
                assert_eq!(
                    TransportParameter::emitter(&parameter, &[]).is_ok(),
                    allowed
                );
                if allowed {
                    check::<TransportParameter>(parameter, &[])?;
                }
            }
        }
        Ok(())
    }

    #[test]
    fn transport_parameters_enforce_byte_and_address_shapes() -> Result<(), Error> {
        let bytes = [0xa5; 21];
        for id in [0, 2, 12, 15, 16, 33] {
            for length in [0, 1, 16, 20, 21] {
                let data = bytes.get(..length).ok_or(Flaw::Span)?;
                let allowed = match id {
                    0 | 15 | 16 => length <= 20,
                    2 => length == 16,
                    12 => length == 0,
                    _ => true,
                };
                let parameter = TransportParameter {
                    id: integer(id),
                    width: 8,
                    value: ParameterValue::Bytes(span(data)),
                };
                assert_eq!(
                    TransportParameter::emitter(&parameter, data).is_ok(),
                    allowed
                );
                if allowed {
                    check::<TransportParameter>(parameter, data)?;
                }
            }
        }
        let preferred = PreferredAddress {
            ipv4: [127, 0, 0, 1],
            ipv4_port: 443,
            ipv6: [0; 16],
            ipv6_port: 443,
            connection_id: span(bytes.get(..8).ok_or(Flaw::Span)?),
            reset_token: [0xa5; 16],
        };
        check::<TransportParameter>(
            TransportParameter {
                id: integer(13),
                width: 8,
                value: ParameterValue::Preferred(preferred),
            },
            &bytes,
        )?;
        assert!(read(TransportParameter::parser(), &[3, 0], 1).is_err());
        assert!(read(TransportParameter::parser(), &[3, 2, 0, 0], 1).is_err());
        assert!(read(TransportParameter::parser(), &[2, 1, 0], 1).is_err());
        Ok(())
    }
    #[test]
    fn selected_packet_number_width_requires_every_octet() -> Result<(), Error> {
        let bytes = [0x12, 0x34, 0x56, 0x78];
        for width in 1..=4u8 {
            for length in 0..usize::from(width) {
                let prefix = bytes.get(..length).ok_or(Error::Length)?;
                for cut in 0..=length {
                    let mut parser = PacketNumber::parser(width)?;
                    let left = prefix.get(..cut).ok_or(Error::Length)?;
                    let right = prefix.get(cut..).ok_or(Error::Length)?;
                    parser.step(Time(0), &mut FromIter(left.iter().copied()));
                    assert!(parser.next().is_none());
                    parser.step(Time(0), &mut FromIter(right.iter().copied()));
                    assert!(parser.next().is_none());
                    assert!(parser.end().is_err());
                }
            }
        }
        Ok(())
    }
}
