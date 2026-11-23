//! QUIC integers, packet headers, frames, transport parameters and opaque
//! address tokens: RFC 8999, RFC 9000 sections 16 to 20, and RFC 9369.
//!
//! Header protection and payload protection are removed before parsing.
//! Each message is read whole from the front of its bytes with
//! [`read`] and written with [`write`]; its spans refer to the complete
//! message. Fixed-size parts are `fictionet-pz` structs.

use fictionet_codec::Flaw;
use fictionet_codec::parse::Span;
use fictionet_pz::network_endian::{U16, U32};
use fictionet_pz::{FromBytes, Immutable, IntoBytes, KnownLayout, Unaligned};

pub use self::wire::{Items, List, Octets, Reader, Wire, Writer, read, write};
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
pub mod wire;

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
    use fictionet_codec::parse::{Bytewise, Span};
    use fictionet_codec::view::{Name, Place, Value, View};
    use fictionet_codec::{Emit, Fed, Flaw, Parse};
    use fictionet_codec::{SM, Source};
    use fictionet_core::Time;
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
            match fictionet_codec::parse::count_of(value.value) {
                Some(count) => Ok(count),
                None => Err(Flaw::Size),
            }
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

    impl VarInt {
        /// Zero in one byte.
        pub const EMPTY: Self = Self { value: 0, width: 1 };

        /// A parser for one integer.
        #[must_use]
        pub const fn parser() -> Integer {
            Integer::EMPTY
        }

        /// An emitter that writes `value` in the width it carries.
        ///
        /// # Errors
        ///
        /// Returns [`Flaw::Size`] if the width is not one RFC 9000 has or
        /// does not hold the value.
        pub const fn emitter(value: &Self) -> Result<PutInteger, Flaw> {
            PutInteger::new(*value)
        }

        /// The number of bytes `value` takes on the wire.
        #[must_use]
        pub const fn size(value: &Self) -> usize {
            value.width as usize
        }

        /// Shows `value` as the field `name` starting at byte `at`.
        pub fn show<V: View>(value: &Self, name: Name, at: usize, view: &mut V) {
            view.field(
                name,
                Span {
                    start: at,
                    end: at.saturating_add(Self::size(value)),
                },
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

/// Failures reported while reading or writing QUIC wire structures.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// The input ends inside a field.
    Cut,
    /// A field does not have its wire shape: an unknown tag, a span outside
    /// its bytes, a length that does not match what it covers, or too little
    /// room to write into.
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

/// Whether `length` octets from `offset` end at or below [`MAX_VARINT`].
const fn end_fits(offset: u64, length: usize) -> bool {
    match offset.checked_add(length as u64) {
        Some(total) => total <= MAX_VARINT,
        None => false,
    }
}

/// One additional acknowledgment range.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AckRange {
    /// Gap below the preceding range, minus one missing packet.
    pub gap: VarInt,
    /// Number of additional packets in the range beyond its first packet.
    pub len: VarInt,
}
impl Wire for AckRange {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let gap = reader.varint()?;
        let len = reader.varint()?;
        Ok(Self { gap, len })
    }
    fn write_to(&self, _: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        writer.varint(self.gap)?;
        writer.varint(self.len)
    }
    fn size(&self) -> usize {
        usize::from(self.gap.width) + usize::from(self.len.width)
    }
}

/// Cumulative ECN counts for a packet number space.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct EcnCounts {
    /// Number of ECT(0) packets received.
    pub ect0: VarInt,
    /// Number of ECT(1) packets received.
    pub ect1: VarInt,
    /// Number of ECN-CE packets received.
    pub ce: VarInt,
}
impl Wire for EcnCounts {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let ect0 = reader.varint()?;
        let ect1 = reader.varint()?;
        let ce = reader.varint()?;
        Ok(Self { ect0, ect1, ce })
    }
    fn write_to(&self, _: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        writer.varint(self.ect0)?;
        writer.varint(self.ect1)?;
        writer.varint(self.ce)
    }
    fn size(&self) -> usize {
        usize::from(self.ect0.width) + usize::from(self.ect1.width) + usize::from(self.ce.width)
    }
}

/// Header of an ACK or `ACK_ECN` frame.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AckHead {
    /// Largest packet number acknowledged.
    pub largest: VarInt,
    /// Encoded acknowledgment delay.
    pub delay: VarInt,
    /// Number of ranges after the first range.
    pub count: VarInt,
    /// Range length below the largest packet number, minus one.
    pub first_range: VarInt,
}
impl AckHead {
    /// The lowest packet number the first range acknowledges.
    const fn low(&self) -> Result<u64, Error> {
        match self.largest.value.checked_sub(self.first_range.value) {
            Some(low) => Ok(low),
            None => Err(Error::Range),
        }
    }
}
impl Wire for AckHead {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let largest = reader.varint()?;
        let delay = reader.varint()?;
        let count = reader.varint()?;
        let first_range = reader.varint()?;
        let head = Self {
            largest,
            delay,
            count,
            first_range,
        };
        head.low()?;
        Ok(head)
    }
    fn write_to(&self, _: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        self.low()?;
        writer.varint(self.largest)?;
        writer.varint(self.delay)?;
        writer.varint(self.count)?;
        writer.varint(self.first_range)
    }
    fn size(&self) -> usize {
        usize::from(self.largest.width)
            + usize::from(self.delay.width)
            + usize::from(self.count.width)
            + usize::from(self.first_range.width)
    }
}

/// The lowest packet number acknowledged after `range`, below `low`.
const fn range_low(low: u64, range: AckRange) -> Result<u64, Error> {
    let Some(below) = low.checked_sub(range.gap.value) else {
        return Err(Error::Range);
    };
    let Some(below) = below.checked_sub(2) else {
        return Err(Error::Range);
    };
    match below.checked_sub(range.len.value) {
        Some(low) => Ok(low),
        None => Err(Error::Range),
    }
}

/// Reads `count` ranges, each below the one before, the first below `low`.
fn read_ranges(reader: &mut Reader<'_>, count: u64, low: u64) -> Result<(), Error> {
    let mut low = low;
    let mut left = count;
    let mut failed = None;
    while left != 0 {
        match AckRange::read_from(reader) {
            Ok(range) => match range_low(low, range) {
                Ok(next) => {
                    low = next;
                    left -= 1;
                }
                Err(error) => {
                    failed = Some(error);
                    left = 0;
                }
            },
            Err(error) => {
                failed = Some(error);
                left = 0;
            }
        }
    }
    match failed {
        Some(error) => Err(error),
        None => Ok(()),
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
impl Wire for Ack {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let head = AckHead::read_from(reader)?;
        let start = reader.at();
        read_ranges(reader, head.count.value, head.low()?)?;
        Ok(Self {
            head,
            ranges: List::new(
                Span {
                    start,
                    end: reader.at(),
                },
                head.count.value as usize,
            ),
        })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        if self.head.count.value != self.ranges.count as u64 {
            return Err(Error::Range);
        }
        let mut ranges = Reader::over(bytes, self.ranges.span)?;
        read_ranges(&mut ranges, self.head.count.value, self.head.low()?)?;
        if ranges.left() != 0 {
            return Err(Error::Shape(Flaw::Spare));
        }
        self.head.write_to(bytes, writer)?;
        writer.span(bytes, self.ranges.span)
    }
    fn size(&self) -> usize {
        self.head.size().saturating_add(self.ranges.span.len())
    }
}

/// Acknowledgment carrying cumulative ECN counts.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AckEcn {
    /// Packet ranges and acknowledgment delay.
    pub ack: Ack,
    /// Cumulative ECN counts.
    pub counts: EcnCounts,
}
impl Wire for AckEcn {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let ack = Ack::read_from(reader)?;
        let counts = EcnCounts::read_from(reader)?;
        Ok(Self { ack, counts })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        self.ack.write_to(bytes, writer)?;
        self.counts.write_to(bytes, writer)
    }
    fn size(&self) -> usize {
        self.ack.size().saturating_add(self.counts.size())
    }
}

/// Abrupt termination of a stream by its sender.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ResetStream {
    /// Stream identifier.
    pub stream: VarInt,
    /// Application error code for the reset.
    pub error_code: VarInt,
    /// Final stream size in bytes.
    pub final_size: VarInt,
}
impl Wire for ResetStream {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let stream = reader.varint()?;
        let error_code = reader.varint()?;
        let final_size = reader.varint()?;
        Ok(Self {
            stream,
            error_code,
            final_size,
        })
    }
    fn write_to(&self, _: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        writer.varint(self.stream)?;
        writer.varint(self.error_code)?;
        writer.varint(self.final_size)
    }
    fn size(&self) -> usize {
        usize::from(self.stream.width)
            + usize::from(self.error_code.width)
            + usize::from(self.final_size.width)
    }
}

/// Request for the peer to abort transmission on a stream.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StopSending {
    /// Stream identifier.
    pub stream: VarInt,
    /// Application error code for the request.
    pub error_code: VarInt,
}
impl Wire for StopSending {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let stream = reader.varint()?;
        let error_code = reader.varint()?;
        Ok(Self { stream, error_code })
    }
    fn write_to(&self, _: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        writer.varint(self.stream)?;
        writer.varint(self.error_code)
    }
    fn size(&self) -> usize {
        usize::from(self.stream.width) + usize::from(self.error_code.width)
    }
}

/// A range of handshake data at the current encryption level.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Crypto {
    /// Byte offset in the handshake data at this encryption level.
    pub offset: VarInt,
    /// Length-prefixed handshake bytes.
    pub data: Octets,
}
impl Crypto {
    const fn check(&self) -> Result<(), Error> {
        if end_fits(self.offset.value, self.data.data.len()) {
            Ok(())
        } else {
            Err(Error::Range)
        }
    }
}
impl Wire for Crypto {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let offset = reader.varint()?;
        let data = reader.octets()?;
        let value = Self { offset, data };
        value.check()?;
        Ok(value)
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        self.check()?;
        writer.varint(self.offset)?;
        writer.octets(bytes, &self.data)
    }
    fn size(&self) -> usize {
        usize::from(self.offset.width).saturating_add(self.data.size())
    }
}

/// Address-validation token to use in a future connection.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NewToken {
    /// Nonempty opaque token.
    pub token: Octets,
}
impl Wire for NewToken {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let token = reader.octets()?;
        if token.data.is_empty() {
            return Err(Error::EmptyToken);
        }
        Ok(Self { token })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        if self.token.data.is_empty() {
            return Err(Error::EmptyToken);
        }
        writer.octets(bytes, &self.token)
    }
    fn size(&self) -> usize {
        self.token.size()
    }
}

/// Stream data with an implicit zero offset and no explicit length.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Stream {
    /// Stream identifier.
    pub id: VarInt,
    /// Data occupying the rest of the packet.
    pub data: Span,
}
impl Wire for Stream {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let id = reader.varint()?;
        let data = reader.rest();
        if !end_fits(0, data.len()) {
            return Err(Error::Range);
        }
        Ok(Self { id, data })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        if !end_fits(0, self.data.len()) {
            return Err(Error::Range);
        }
        writer.varint(self.id)?;
        writer.span(bytes, self.data)
    }
    fn size(&self) -> usize {
        usize::from(self.id.width).saturating_add(self.data.len())
    }
}

/// Stream data with an explicit offset and no explicit length.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StreamOffset {
    /// Stream identifier.
    pub id: VarInt,
    /// Byte offset in the stream.
    pub offset: VarInt,
    /// Data occupying the rest of the packet.
    pub data: Span,
}
impl Wire for StreamOffset {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let id = reader.varint()?;
        let offset = reader.varint()?;
        let data = reader.rest();
        if !end_fits(offset.value, data.len()) {
            return Err(Error::Range);
        }
        Ok(Self { id, offset, data })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        if !end_fits(self.offset.value, self.data.len()) {
            return Err(Error::Range);
        }
        writer.varint(self.id)?;
        writer.varint(self.offset)?;
        writer.span(bytes, self.data)
    }
    fn size(&self) -> usize {
        (usize::from(self.id.width) + usize::from(self.offset.width))
            .saturating_add(self.data.len())
    }
}

/// Length-prefixed stream data with an implicit zero offset.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StreamLength {
    /// Stream identifier.
    pub id: VarInt,
    /// Length-prefixed stream data.
    pub data: Octets,
}
impl Wire for StreamLength {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let id = reader.varint()?;
        let data = reader.octets()?;
        if !end_fits(0, data.data.len()) {
            return Err(Error::Range);
        }
        Ok(Self { id, data })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        if !end_fits(0, self.data.data.len()) {
            return Err(Error::Range);
        }
        writer.varint(self.id)?;
        writer.octets(bytes, &self.data)
    }
    fn size(&self) -> usize {
        usize::from(self.id.width).saturating_add(self.data.size())
    }
}

/// Stream data with explicit offset and length.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StreamOffsetLength {
    /// Stream identifier.
    pub id: VarInt,
    /// Byte offset in the stream.
    pub offset: VarInt,
    /// Length-prefixed stream data.
    pub data: Octets,
}
impl Wire for StreamOffsetLength {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let id = reader.varint()?;
        let offset = reader.varint()?;
        let data = reader.octets()?;
        if !end_fits(offset.value, data.data.len()) {
            return Err(Error::Range);
        }
        Ok(Self { id, offset, data })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        if !end_fits(self.offset.value, self.data.data.len()) {
            return Err(Error::Range);
        }
        writer.varint(self.id)?;
        writer.varint(self.offset)?;
        writer.octets(bytes, &self.data)
    }
    fn size(&self) -> usize {
        (usize::from(self.id.width) + usize::from(self.offset.width))
            .saturating_add(self.data.size())
    }
}

/// A frame body carrying one variable-length integer limit or sequence number.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Limit {
    /// Limit or sequence number, as determined by the frame type.
    pub value: VarInt,
}
impl Wire for Limit {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let value = reader.varint()?;
        Ok(Self { value })
    }
    fn write_to(&self, _: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        writer.varint(self.value)
    }
    fn size(&self) -> usize {
        usize::from(self.value.width)
    }
}

/// A data limit or blocked offset for a specific stream.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StreamLimit {
    /// Stream identifier.
    pub stream: VarInt,
    /// Stream data limit in bytes.
    pub value: VarInt,
}
impl Wire for StreamLimit {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let stream = reader.varint()?;
        let value = reader.varint()?;
        Ok(Self { stream, value })
    }
    fn write_to(&self, _: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        writer.varint(self.stream)?;
        writer.varint(self.value)
    }
    fn size(&self) -> usize {
        usize::from(self.stream.width) + usize::from(self.value.width)
    }
}

/// A limit on the number of streams of one directionality.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct StreamCount {
    /// Number of streams allowed or reported blocked.
    pub value: VarInt,
}
impl Wire for StreamCount {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let value = reader.varint()?;
        if value.value > MAX_STREAM_COUNT {
            return Err(Error::StreamCount);
        }
        Ok(Self { value })
    }
    fn write_to(&self, _: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        if self.value.value > MAX_STREAM_COUNT {
            return Err(Error::StreamCount);
        }
        writer.varint(self.value)
    }
    fn size(&self) -> usize {
        usize::from(self.value.width)
    }
}

/// Advertisement of a connection ID and its reset token.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct NewConnectionId {
    /// Sequence number assigned to this connection ID.
    pub sequence: VarInt,
    /// Retire connection IDs with sequence numbers below this value.
    pub retire_prior_to: VarInt,
    /// Nonempty connection ID for the peer to use.
    pub id: Span,
    /// Stateless reset token for this connection ID.
    pub reset_token: [u8; RESET_TOKEN_LEN],
}
impl NewConnectionId {
    const fn check(&self) -> Result<(), Error> {
        if self.retire_prior_to.value > self.sequence.value
            || self.id.is_empty()
            || self.id.len() > MAX_CID_LEN
        {
            return Err(Error::ConnectionId);
        }
        Ok(())
    }
}
impl Wire for NewConnectionId {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let sequence = reader.varint()?;
        let retire_prior_to = reader.varint()?;
        if retire_prior_to.value > sequence.value {
            return Err(Error::ConnectionId);
        }
        let length = reader.byte()?;
        let id = reader.span(usize::from(length))?;
        let reset_token = reader.array::<RESET_TOKEN_LEN>()?;
        let value = Self {
            sequence,
            retire_prior_to,
            id,
            reset_token,
        };
        value.check()?;
        Ok(value)
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        self.check()?;
        writer.varint(self.sequence)?;
        writer.varint(self.retire_prior_to)?;
        writer.byte(self.id.len() as u8)?;
        writer.span(bytes, self.id)?;
        writer.bytes(&self.reset_token)
    }
    fn size(&self) -> usize {
        (usize::from(self.sequence.width) + usize::from(self.retire_prior_to.width) + 1)
            .saturating_add(self.id.len())
            .saturating_add(RESET_TOKEN_LEN)
    }
}

/// Opaque payload carried by a path challenge or response.
#[derive(
    FromBytes, IntoBytes, KnownLayout, Immutable, Unaligned, Clone, Copy, Debug, PartialEq, Eq,
)]
#[repr(C)]
pub struct PathData {
    /// Eight bytes sent by the challenger and echoed by the responder.
    pub data: [u8; 8],
}
impl Wire for PathData {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        reader.read::<Self>()
    }
    fn write_to(&self, _: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        writer.put(self)
    }
    fn size(&self) -> usize {
        Self::SIZE
    }
}

/// Connection close carrying a transport error code.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ConnectionClose {
    /// QUIC transport error code.
    pub error_code: VarInt,
    /// Frame type that triggered the error, or zero if unspecified.
    pub frame_type: VarInt,
    /// Optional diagnostic reason bytes.
    pub reason: Octets,
}
impl Wire for ConnectionClose {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let error_code = reader.varint()?;
        let frame_type = reader.varint()?;
        let reason = reader.octets()?;
        Ok(Self {
            error_code,
            frame_type,
            reason,
        })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        writer.varint(self.error_code)?;
        writer.varint(self.frame_type)?;
        writer.octets(bytes, &self.reason)
    }
    fn size(&self) -> usize {
        (usize::from(self.error_code.width) + usize::from(self.frame_type.width))
            .saturating_add(self.reason.size())
    }
}

/// Connection close carrying an application error code.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ApplicationClose {
    /// Application error code.
    pub error_code: VarInt,
    /// Optional diagnostic reason bytes.
    pub reason: Octets,
}
impl Wire for ApplicationClose {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let error_code = reader.varint()?;
        let reason = reader.octets()?;
        Ok(Self { error_code, reason })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        writer.varint(self.error_code)?;
        writer.octets(bytes, &self.reason)
    }
    fn size(&self) -> usize {
        usize::from(self.error_code.width).saturating_add(self.reason.size())
    }
}

/// One frame. Base frame tags must use their shortest encoding, one byte;
/// a padding run reads as one padding frame per octet.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Frame {
    /// Single padding byte.
    Padding,
    /// Probe with no frame body.
    Ping,
    /// Acknowledgment of packet ranges.
    Ack(Ack),
    /// Acknowledgment of packet ranges with ECN counts.
    AckEcn(AckEcn),
    /// Sender aborts a stream.
    ResetStream(ResetStream),
    /// Receiver requests that the sender stop.
    StopSending(StopSending),
    /// Handshake data.
    Crypto(Crypto),
    /// Token for a future connection.
    NewToken(NewToken),
    /// Stream data extending to the packet end, starting at offset zero.
    Stream(Stream),
    /// Stream data extending to the packet end, with FIN and an implicit zero offset.
    StreamFin(Stream),
    /// Length-prefixed stream data starting at offset zero.
    StreamLength(StreamLength),
    /// Length-prefixed stream data with FIN and an implicit zero offset.
    StreamLengthFin(StreamLength),
    /// Stream data with an offset and an implicit length.
    StreamOffset(StreamOffset),
    /// Stream data with FIN, an offset, and an implicit length.
    StreamOffsetFin(StreamOffset),
    /// Stream data with an offset and length.
    StreamOffsetLength(StreamOffsetLength),
    /// Stream data with FIN, an offset, and a length.
    StreamOffsetLengthFin(StreamOffsetLength),
    /// Updates the connection data limit.
    MaxData(Limit),
    /// Updates the data limit of a stream.
    MaxStreamData(StreamLimit),
    /// Updates the bidirectional stream count limit.
    MaxStreamsBidi(StreamCount),
    /// Updates the unidirectional stream count limit.
    MaxStreamsUni(StreamCount),
    /// Reports sending blocked at the connection data limit.
    DataBlocked(Limit),
    /// Reports sending blocked at a stream data limit.
    StreamDataBlocked(StreamLimit),
    /// Reports opening bidirectional streams blocked at the stream limit.
    StreamsBlockedBidi(StreamCount),
    /// Reports opening unidirectional streams blocked at the stream limit.
    StreamsBlockedUni(StreamCount),
    /// Supplies another connection ID.
    NewConnectionId(NewConnectionId),
    /// Retires a connection ID by sequence number.
    RetireConnectionId(Limit),
    /// Asks the peer to validate a path.
    PathChallenge(PathData),
    /// Answers a path challenge.
    PathResponse(PathData),
    /// Closes a connection with a transport error.
    ConnectionClose(ConnectionClose),
    /// Closes a connection with an application error.
    ApplicationClose(ApplicationClose),
    /// Confirms the handshake from the server.
    HandshakeDone,
}

impl Frame {
    /// The frame's one-octet tag (RFC 9000 section 12.4).
    #[must_use]
    pub const fn tag(&self) -> u8 {
        match self {
            Self::Padding => 0x00,
            Self::Ping => 0x01,
            Self::Ack(_) => 0x02,
            Self::AckEcn(_) => 0x03,
            Self::ResetStream(_) => 0x04,
            Self::StopSending(_) => 0x05,
            Self::Crypto(_) => 0x06,
            Self::NewToken(_) => 0x07,
            Self::Stream(_) => 0x08,
            Self::StreamFin(_) => 0x09,
            Self::StreamLength(_) => 0x0a,
            Self::StreamLengthFin(_) => 0x0b,
            Self::StreamOffset(_) => 0x0c,
            Self::StreamOffsetFin(_) => 0x0d,
            Self::StreamOffsetLength(_) => 0x0e,
            Self::StreamOffsetLengthFin(_) => 0x0f,
            Self::MaxData(_) => 0x10,
            Self::MaxStreamData(_) => 0x11,
            Self::MaxStreamsBidi(_) => 0x12,
            Self::MaxStreamsUni(_) => 0x13,
            Self::DataBlocked(_) => 0x14,
            Self::StreamDataBlocked(_) => 0x15,
            Self::StreamsBlockedBidi(_) => 0x16,
            Self::StreamsBlockedUni(_) => 0x17,
            Self::NewConnectionId(_) => 0x18,
            Self::RetireConnectionId(_) => 0x19,
            Self::PathChallenge(_) => 0x1a,
            Self::PathResponse(_) => 0x1b,
            Self::ConnectionClose(_) => 0x1c,
            Self::ApplicationClose(_) => 0x1d,
            Self::HandshakeDone => 0x1e,
        }
    }

    /// The body of the frame tagged `tag`, from the stream-data tags on.
    fn read_stream(tag: u8, reader: &mut Reader<'_>) -> Result<Self, Error> {
        Ok(match tag {
            0x08 => Self::Stream(Stream::read_from(reader)?),
            0x09 => Self::StreamFin(Stream::read_from(reader)?),
            0x0a => Self::StreamLength(StreamLength::read_from(reader)?),
            0x0b => Self::StreamLengthFin(StreamLength::read_from(reader)?),
            0x0c => Self::StreamOffset(StreamOffset::read_from(reader)?),
            0x0d => Self::StreamOffsetFin(StreamOffset::read_from(reader)?),
            0x0e => Self::StreamOffsetLength(StreamOffsetLength::read_from(reader)?),
            0x0f => Self::StreamOffsetLengthFin(StreamOffsetLength::read_from(reader)?),
            _ => return Self::read_control(tag, reader),
        })
    }

    /// The body of the frame tagged `tag`, from the limit tags on.
    fn read_control(tag: u8, reader: &mut Reader<'_>) -> Result<Self, Error> {
        Ok(match tag {
            0x10 => Self::MaxData(Limit::read_from(reader)?),
            0x11 => Self::MaxStreamData(StreamLimit::read_from(reader)?),
            0x12 => Self::MaxStreamsBidi(StreamCount::read_from(reader)?),
            0x13 => Self::MaxStreamsUni(StreamCount::read_from(reader)?),
            0x14 => Self::DataBlocked(Limit::read_from(reader)?),
            0x15 => Self::StreamDataBlocked(StreamLimit::read_from(reader)?),
            0x16 => Self::StreamsBlockedBidi(StreamCount::read_from(reader)?),
            0x17 => Self::StreamsBlockedUni(StreamCount::read_from(reader)?),
            0x18 => Self::NewConnectionId(NewConnectionId::read_from(reader)?),
            0x19 => Self::RetireConnectionId(Limit::read_from(reader)?),
            0x1a => Self::PathChallenge(PathData::read_from(reader)?),
            0x1b => Self::PathResponse(PathData::read_from(reader)?),
            0x1c => Self::ConnectionClose(ConnectionClose::read_from(reader)?),
            0x1d => Self::ApplicationClose(ApplicationClose::read_from(reader)?),
            0x1e => Self::HandshakeDone,
            _ => return Err(Error::Shape(Flaw::Tag)),
        })
    }

    /// Writes the body of a frame from the limit tags on.
    fn write_control(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        match self {
            Self::MaxData(value) | Self::DataBlocked(value) | Self::RetireConnectionId(value) => {
                value.write_to(bytes, writer)
            }
            Self::MaxStreamData(value) | Self::StreamDataBlocked(value) => {
                value.write_to(bytes, writer)
            }
            Self::MaxStreamsBidi(value)
            | Self::MaxStreamsUni(value)
            | Self::StreamsBlockedBidi(value)
            | Self::StreamsBlockedUni(value) => value.write_to(bytes, writer),
            Self::NewConnectionId(value) => value.write_to(bytes, writer),
            Self::PathChallenge(value) | Self::PathResponse(value) => value.write_to(bytes, writer),
            Self::ConnectionClose(value) => value.write_to(bytes, writer),
            Self::ApplicationClose(value) => value.write_to(bytes, writer),
            _ => Ok(()),
        }
    }

    /// The size of the body of a frame from the limit tags on.
    fn control_size(&self) -> usize {
        match self {
            Self::MaxData(value) | Self::DataBlocked(value) | Self::RetireConnectionId(value) => {
                value.size()
            }
            Self::MaxStreamData(value) | Self::StreamDataBlocked(value) => value.size(),
            Self::MaxStreamsBidi(value)
            | Self::MaxStreamsUni(value)
            | Self::StreamsBlockedBidi(value)
            | Self::StreamsBlockedUni(value) => value.size(),
            Self::NewConnectionId(value) => value.size(),
            Self::PathChallenge(value) | Self::PathResponse(value) => value.size(),
            Self::ConnectionClose(value) => value.size(),
            Self::ApplicationClose(value) => value.size(),
            _ => 0,
        }
    }

    /// The size of the frame's body, after its tag.
    fn body_size(&self) -> usize {
        match self {
            Self::Ack(value) => value.size(),
            Self::AckEcn(value) => value.size(),
            Self::ResetStream(value) => value.size(),
            Self::StopSending(value) => value.size(),
            Self::Crypto(value) => value.size(),
            Self::NewToken(value) => value.size(),
            Self::Stream(value) | Self::StreamFin(value) => value.size(),
            Self::StreamLength(value) | Self::StreamLengthFin(value) => value.size(),
            Self::StreamOffset(value) | Self::StreamOffsetFin(value) => value.size(),
            Self::StreamOffsetLength(value) | Self::StreamOffsetLengthFin(value) => value.size(),
            _ => self.control_size(),
        }
    }
}

impl Wire for Frame {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let tag = reader.byte()?;
        Ok(match tag {
            0x00 => Self::Padding,
            0x01 => Self::Ping,
            0x02 => Self::Ack(Ack::read_from(reader)?),
            0x03 => Self::AckEcn(AckEcn::read_from(reader)?),
            0x04 => Self::ResetStream(ResetStream::read_from(reader)?),
            0x05 => Self::StopSending(StopSending::read_from(reader)?),
            0x06 => Self::Crypto(Crypto::read_from(reader)?),
            0x07 => Self::NewToken(NewToken::read_from(reader)?),
            _ => return Self::read_stream(tag, reader),
        })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        writer.byte(self.tag())?;
        match self {
            Self::Padding | Self::Ping | Self::HandshakeDone => Ok(()),
            Self::Ack(value) => value.write_to(bytes, writer),
            Self::AckEcn(value) => value.write_to(bytes, writer),
            Self::ResetStream(value) => value.write_to(bytes, writer),
            Self::StopSending(value) => value.write_to(bytes, writer),
            Self::Crypto(value) => value.write_to(bytes, writer),
            Self::NewToken(value) => value.write_to(bytes, writer),
            Self::Stream(value) | Self::StreamFin(value) => value.write_to(bytes, writer),
            Self::StreamLength(value) | Self::StreamLengthFin(value) => {
                value.write_to(bytes, writer)
            }
            Self::StreamOffset(value) | Self::StreamOffsetFin(value) => {
                value.write_to(bytes, writer)
            }
            Self::StreamOffsetLength(value) | Self::StreamOffsetLengthFin(value) => {
                value.write_to(bytes, writer)
            }
            _ => self.write_control(bytes, writer),
        }
    }
    fn size(&self) -> usize {
        1usize.saturating_add(self.body_size())
    }
}

/// A version number on the wire.
#[derive(
    FromBytes, IntoBytes, KnownLayout, Immutable, Unaligned, Clone, Copy, Debug, PartialEq, Eq,
)]
#[repr(C)]
pub struct Version {
    /// Version number on the wire.
    pub value: U32,
}
impl Version {
    /// The version `value`.
    #[must_use]
    pub const fn new(value: u32) -> Self {
        Self {
            value: U32::new(value),
        }
    }
}
impl Wire for Version {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        reader.read::<Self>()
    }
    fn write_to(&self, _: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        writer.put(self)
    }
    fn size(&self) -> usize {
        Self::SIZE
    }
}

/// Version and connection IDs common to QUIC long headers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct LongFields {
    /// QUIC version on the wire.
    pub version: u32,
    /// Length-prefixed destination connection ID.
    pub dcid: Span,
    /// Length-prefixed source connection ID.
    pub scid: Span,
}
impl LongFields {
    /// No fields: version zero and empty IDs.
    pub const EMPTY: Self = Self {
        version: 0,
        dcid: Span::EMPTY,
        scid: Span::EMPTY,
    };

    /// Whether `id` fits the version: versions 1 and 2 limit IDs to
    /// [`MAX_CID_LEN`] octets.
    const fn id_fits(version: u32, id: Span) -> bool {
        !matches!(version, VERSION_1 | VERSION_2) || id.len() <= MAX_CID_LEN
    }

    /// One connection ID after its one-octet length.
    fn read_id(version: u32, reader: &mut Reader<'_>) -> Result<Span, Error> {
        let length = reader.byte()?;
        let id = reader.span(usize::from(length))?;
        if !Self::id_fits(version, id) {
            return Err(Error::ConnectionId);
        }
        Ok(id)
    }
}
impl Wire for LongFields {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let version = reader.read::<Version>()?.value.get();
        let dcid = Self::read_id(version, reader)?;
        let scid = Self::read_id(version, reader)?;
        Ok(Self {
            version,
            dcid,
            scid,
        })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        if !Self::id_fits(self.version, self.dcid) || !Self::id_fits(self.version, self.scid) {
            return Err(Error::ConnectionId);
        }
        if self.dcid.len() > MAX_ANY_CID_LEN || self.scid.len() > MAX_ANY_CID_LEN {
            return Err(Error::Shape(Flaw::Size));
        }
        writer.put(&Version::new(self.version))?;
        writer.byte(self.dcid.len() as u8)?;
        writer.span(bytes, self.dcid)?;
        writer.byte(self.scid.len() as u8)?;
        writer.span(bytes, self.scid)
    }
    fn size(&self) -> usize {
        6usize
            .saturating_add(self.dcid.len())
            .saturating_add(self.scid.len())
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
    const fn valid(self) -> bool {
        self.len >= 1 && self.len <= 4 && (self.value as u64) < (1u64 << (self.len as u32 * 8))
    }

    /// Reads a packet number of `len` octets.
    ///
    /// # Errors
    ///
    /// [`Error::PacketNumber`] if `len` is outside one to four octets, and
    /// [`Error::Cut`] if fewer octets are left.
    pub fn read_from(reader: &mut Reader<'_>, len: u8) -> Result<Self, Error> {
        if len == 0 || len > 4 {
            return Err(Error::PacketNumber);
        }
        let value = reader.number(usize::from(len))?;
        Ok(Self {
            value: value as u32,
            len,
        })
    }

    /// Writes the packet number in its width.
    ///
    /// # Errors
    ///
    /// [`Error::PacketNumber`] if the width is invalid or the value does not
    /// fit it, else as [`Writer::bytes`].
    pub fn write_to(self, writer: &mut Writer<'_>) -> Result<(), Error> {
        if !self.valid() {
            return Err(Error::PacketNumber);
        }
        writer.number(u64::from(self.value), usize::from(self.len))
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
fn short_flags(spin: bool, key_phase: bool, number_len: u8) -> u8 {
    0x40 | u8::from(spin) << 5 | u8::from(key_phase) << 2 | number_len.saturating_sub(1)
}

/// The fields of a numbered long-header packet after its token.
struct Numbered {
    length: VarInt,
    number: PacketNumber,
    payload: Span,
}

impl Numbered {
    /// The length, the packet number of the width `first` gives, and the
    /// payload the length covers.
    fn read(first: u8, reader: &mut Reader<'_>) -> Result<Self, Error> {
        let length = reader.varint()?;
        let number_len = (first & 3) + 1;
        // RFC 9000 17.2: the Length covers the Packet Number and a Packet
        // Payload (8..) of at least one octet.
        if length.value <= u64::from(number_len) {
            return Err(Error::Length);
        }
        if length.value > (MAX_DATAGRAM - reader.at().min(MAX_DATAGRAM)) as u64 {
            return Err(Error::Length);
        }
        let number = PacketNumber::read_from(reader, number_len)?;
        let payload = reader.span(length.value as usize - usize::from(number_len))?;
        Ok(Self {
            length,
            number,
            payload,
        })
    }

    /// Writes the length, the packet number and the payload, after checking
    /// that the length covers the two.
    fn write(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        let covered = (self.payload.len() as u64).saturating_add(u64::from(self.number.len));
        if self.length.value != covered {
            return Err(Error::Length);
        }
        // RFC 9000 17.2: Packet Payload (8..), at least one octet.
        if self.payload.is_empty() {
            return Err(Error::Length);
        }
        writer.varint(self.length)?;
        self.number.write_to(writer)?;
        writer.span(bytes, self.payload)
    }
}

impl Packet {
    /// Reads one packet from the front of `bytes`; short headers carry a
    /// destination ID of `short_dcid_len` octets. Gives the packet and the
    /// count of octets it takes.
    ///
    /// # Errors
    ///
    /// Why the octets do not start with a packet: [`Error::ConnectionId`]
    /// if `short_dcid_len` exceeds [`MAX_CID_LEN`].
    pub fn read(bytes: &[u8], short_dcid_len: usize) -> Result<(Self, usize), Error> {
        if short_dcid_len > MAX_CID_LEN {
            return Err(Error::ConnectionId);
        }
        let mut reader = Reader::new(bytes);
        let first = reader.byte()?;
        let packet = if first & 0x80 == 0 {
            Self::read_short(first, short_dcid_len, &mut reader)?
        } else {
            Self::read_long(first, &mut reader)?
        };
        if reader.at() > MAX_DATAGRAM {
            return Err(Error::Length);
        }
        Ok((packet, reader.at()))
    }

    fn read_short(first: u8, dcid_len: usize, reader: &mut Reader<'_>) -> Result<Self, Error> {
        if first & 0x40 == 0 {
            return Err(Error::FixedBit);
        }
        if first & 0x18 != 0 {
            return Err(Error::ReservedBits);
        }
        let dcid = reader.span(dcid_len)?;
        let number = PacketNumber::read_from(reader, (first & 3) + 1)?;
        let payload = reader.rest();
        // RFC 9000 17.3.1: Packet Payload (8..), at least one octet.
        if payload.is_empty() {
            return Err(Error::Length);
        }
        Ok(Self::Short {
            spin: first & 0x20 != 0,
            key_phase: first & 4 != 0,
            dcid,
            number,
            payload,
        })
    }

    fn read_long(first: u8, reader: &mut Reader<'_>) -> Result<Self, Error> {
        let header = LongFields::read_from(reader)?;
        let kind = long_kind(header.version, first);
        let numbered = matches!(
            kind,
            PacketKind::Initial | PacketKind::ZeroRtt | PacketKind::Handshake
        );
        if !matches!(kind, PacketKind::Other | PacketKind::Negotiation) && first & 0x40 == 0 {
            return Err(Error::FixedBit);
        }
        if numbered && first & 0x0c != 0 {
            return Err(Error::ReservedBits);
        }
        match kind {
            PacketKind::Initial => {
                let token = reader.octets()?;
                let body = Numbered::read(first, reader)?;
                Ok(Self::Initial {
                    header,
                    token,
                    length: body.length,
                    number: body.number,
                    payload: body.payload,
                })
            }
            PacketKind::ZeroRtt => {
                let body = Numbered::read(first, reader)?;
                Ok(Self::ZeroRtt {
                    header,
                    length: body.length,
                    number: body.number,
                    payload: body.payload,
                })
            }
            PacketKind::Handshake => {
                let body = Numbered::read(first, reader)?;
                Ok(Self::Handshake {
                    header,
                    length: body.length,
                    number: body.number,
                    payload: body.payload,
                })
            }
            _ => Self::read_unnumbered(first, kind, header, reader),
        }
    }

    const fn read_unnumbered(
        first: u8,
        kind: PacketKind,
        header: LongFields,
        reader: &mut Reader<'_>,
    ) -> Result<Self, Error> {
        let rest = reader.rest();
        match kind {
            PacketKind::Negotiation => {
                if rest.is_empty() || !rest.len().is_multiple_of(4) {
                    return Err(Error::Version);
                }
                Ok(Self::VersionNegotiation {
                    unused: first & 0x7f,
                    header,
                    versions: List::new(rest, rest.len() / 4),
                })
            }
            PacketKind::Retry => {
                if rest.len() <= RETRY_TAG_LEN {
                    return Err(Error::EmptyToken);
                }
                let split = rest.end - RETRY_TAG_LEN;
                Ok(Self::Retry {
                    unused: first & 0x0f,
                    header,
                    token: Span {
                        start: rest.start,
                        end: split,
                    },
                    tag: Span {
                        start: split,
                        end: rest.end,
                    },
                })
            }
            _ => Ok(Self::OtherVersion {
                bits: first & 0x7f,
                header,
                data: rest,
            }),
        }
    }

    /// Writes the packet, whose spans are into `bytes`, at the start of
    /// `out`, and gives the count of octets written.
    ///
    /// # Errors
    ///
    /// Returns an error if a field is invalid for the packet type, a span is
    /// outside `bytes`, or `out` is too short.
    pub fn write(&self, bytes: &[u8], out: &mut [u8]) -> Result<usize, Error> {
        if self.size() > MAX_DATAGRAM {
            return Err(Error::Length);
        }
        let mut writer = Writer::new(out);
        match *self {
            Self::Initial {
                header,
                token,
                length,
                number,
                payload,
            } => {
                let first = first_long(&header, PacketKind::Initial, number.len.saturating_sub(1))?;
                writer.byte(first)?;
                header.write_to(bytes, &mut writer)?;
                writer.octets(bytes, &token)?;
                Numbered {
                    length,
                    number,
                    payload,
                }
                .write(bytes, &mut writer)?;
            }
            Self::ZeroRtt {
                header,
                length,
                number,
                payload,
            } => {
                let first = first_long(&header, PacketKind::ZeroRtt, number.len.saturating_sub(1))?;
                Self::write_numbered(
                    first,
                    &header,
                    &Numbered {
                        length,
                        number,
                        payload,
                    },
                    bytes,
                    &mut writer,
                )?;
            }
            Self::Handshake {
                header,
                length,
                number,
                payload,
            } => {
                let first =
                    first_long(&header, PacketKind::Handshake, number.len.saturating_sub(1))?;
                Self::write_numbered(
                    first,
                    &header,
                    &Numbered {
                        length,
                        number,
                        payload,
                    },
                    bytes,
                    &mut writer,
                )?;
            }
            _ => self.write_other(bytes, &mut writer)?,
        }
        Ok(writer.written())
    }

    fn write_numbered(
        first: u8,
        header: &LongFields,
        body: &Numbered,
        bytes: &[u8],
        writer: &mut Writer<'_>,
    ) -> Result<(), Error> {
        writer.byte(first)?;
        header.write_to(bytes, writer)?;
        body.write(bytes, writer)
    }

    fn write_other(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        match *self {
            Self::Short {
                spin,
                key_phase,
                dcid,
                number,
                payload,
            } => {
                if dcid.len() > MAX_CID_LEN {
                    return Err(Error::ConnectionId);
                }
                if !number.valid() {
                    return Err(Error::PacketNumber);
                }
                // RFC 9000 17.3.1: Packet Payload (8..), at least one octet.
                if payload.is_empty() {
                    return Err(Error::Length);
                }
                writer.byte(short_flags(spin, key_phase, number.len))?;
                writer.span(bytes, dcid)?;
                number.write_to(writer)?;
                writer.span(bytes, payload)
            }
            Self::VersionNegotiation {
                unused,
                header,
                versions,
            } => {
                if header.version != 0 || unused > 0x7f || versions.count == 0 {
                    return Err(Error::Version);
                }
                writer.byte(0x80 | unused)?;
                header.write_to(bytes, writer)?;
                versions.write_to(bytes, writer)
            }
            Self::OtherVersion { bits, header, data } => {
                if matches!(header.version, 0 | VERSION_1 | VERSION_2) || bits > 0x7f {
                    return Err(Error::Version);
                }
                writer.byte(0x80 | bits)?;
                header.write_to(bytes, writer)?;
                writer.span(bytes, data)
            }
            Self::Retry {
                unused,
                header,
                token,
                tag,
            } => {
                if unused > 0x0f || token.is_empty() || tag.len() != RETRY_TAG_LEN {
                    return Err(Error::EmptyToken);
                }
                writer.byte(first_long(&header, PacketKind::Retry, unused)?)?;
                header.write_to(bytes, writer)?;
                writer.span(bytes, token)?;
                writer.span(bytes, tag)
            }
            _ => Err(Error::Version),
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
                .saturating_add(header.size())
                .saturating_add(token.size())
                .saturating_add(usize::from(length.width))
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
                .saturating_add(header.size())
                .saturating_add(usize::from(length.width))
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
                .saturating_add(header.size())
                .saturating_add(versions.span.len()),
            Self::OtherVersion { header, data, .. } => 1usize
                .saturating_add(header.size())
                .saturating_add(data.len()),
            Self::Retry {
                header, token, tag, ..
            } => 1usize
                .saturating_add(header.size())
                .saturating_add(token.len())
                .saturating_add(tag.len()),
        }
    }
}

/// The 25 fixed octets that start a preferred address (RFC 9000 section
/// 18.2): the two addresses with their ports, and the connection ID's
/// length, from one to [`MAX_CID_LEN`].
#[derive(
    FromBytes, IntoBytes, KnownLayout, Immutable, Unaligned, Clone, Copy, Debug, PartialEq, Eq,
)]
#[repr(C)]
#[pz(error = Error, short = Error::Cut)]
pub struct PreferredHead {
    /// IPv4 address, or all zeroes when absent.
    pub ipv4: [u8; 4],
    /// UDP port for the IPv4 address.
    pub ipv4_port: U16,
    /// IPv6 address, or all zeroes when absent.
    pub ipv6: [u8; 16],
    /// UDP port for the IPv6 address.
    pub ipv6_port: U16,
    /// Length of the connection ID that follows.
    #[pz(check(>= 1, else Error::ConnectionId))]
    #[pz(check(<= 20, else Error::ConnectionId))]
    pub cid_len: u8,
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
impl Wire for PreferredAddress {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let head = reader.read::<PreferredHead>()?;
        head.validate()?;
        let connection_id = reader.span(usize::from(head.cid_len))?;
        let reset_token = reader.array::<RESET_TOKEN_LEN>()?;
        Ok(Self {
            ipv4: head.ipv4,
            ipv4_port: head.ipv4_port.get(),
            ipv6: head.ipv6,
            ipv6_port: head.ipv6_port.get(),
            connection_id,
            reset_token,
        })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        let head = PreferredHead {
            ipv4: self.ipv4,
            ipv4_port: U16::new(self.ipv4_port),
            ipv6: self.ipv6,
            ipv6_port: U16::new(self.ipv6_port),
            cid_len: self.connection_id.len().min(usize::from(u8::MAX)) as u8,
        };
        if self.connection_id.len() > MAX_CID_LEN {
            return Err(Error::ConnectionId);
        }
        head.validate()?;
        writer.put(&head)?;
        writer.span(bytes, self.connection_id)?;
        writer.bytes(&self.reset_token)
    }
    fn size(&self) -> usize {
        (PreferredHead::SIZE + RESET_TOKEN_LEN).saturating_add(self.connection_id.len())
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
            Self::Number(value) => usize::from(value.width),
            Self::Preferred(value) => value.size(),
            Self::Bytes(value) => value.len(),
        }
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
impl TransportParameter {
    /// The value of parameter `id`, which takes all of `body`.
    fn read_value(id: u64, body: &mut Reader<'_>) -> Result<ParameterValue, Error> {
        let value = match id {
            0x01 | 0x03..=0x0b | 0x0e => ParameterValue::Number(body.varint()?),
            0x0d => ParameterValue::Preferred(PreferredAddress::read_from(body)?),
            _ => ParameterValue::Bytes(body.rest()),
        };
        if body.left() != 0 {
            return Err(Error::Shape(Flaw::Spare));
        }
        Ok(value)
    }
}
impl Wire for TransportParameter {
    fn read_from(reader: &mut Reader<'_>) -> Result<Self, Error> {
        let id = reader.varint()?;
        let length = reader.varint()?;
        if length.value > reader.left() as u64 {
            return Err(Error::Cut);
        }
        let mut body = reader.part(length.value as usize)?;
        let value = match Self::read_value(id.value, &mut body) {
            Ok(value) => value,
            Err(Error::Cut) => return Err(Error::Shape(Flaw::Short)),
            Err(error) => return Err(error),
        };
        if !value.valid(id.value) {
            return Err(Error::Parameter);
        }
        Ok(Self {
            id,
            width: length.width,
            value,
        })
    }
    fn write_to(&self, bytes: &[u8], writer: &mut Writer<'_>) -> Result<(), Error> {
        if !self.value.valid(self.id.value) {
            return Err(Error::Parameter);
        }
        writer.varint(self.id)?;
        writer.varint(VarInt {
            value: self.value.size() as u64,
            width: self.width,
        })?;
        match self.value {
            ParameterValue::Number(n) => writer.varint(n),
            ParameterValue::Preferred(p) => p.write_to(bytes, writer),
            ParameterValue::Bytes(data) => writer.span(bytes, data),
        }
    }
    fn size(&self) -> usize {
        (usize::from(self.id.width) + usize::from(self.width)).saturating_add(self.value.size())
    }
}
#[cfg(test)]
mod tests {
    use super::*;

    use core::fmt::Debug;
    use std::vec::Vec;
    fn span(bytes: &[u8]) -> Span {
        Span {
            start: 0,
            end: bytes.len(),
        }
    }
    /// Writes `value` into a room of its size, checks that a room one octet
    /// shorter is refused, reads the octets back and writes what it read.
    /// Gives the octets and what was read.
    fn check<T: Wire + PartialEq + Debug>(value: &T, bytes: &[u8]) -> Result<(Vec<u8>, T), Error> {
        let mut wire = vec![0; value.size()];
        assert_eq!(write(value, bytes, &mut wire)?, wire.len());
        if let Some(short) = wire.len().checked_sub(1) {
            assert!(write(value, bytes, &mut vec![0; short]).is_err());
        }
        let (found, used) = read::<T>(&wire)?;
        assert_eq!(used, wire.len());
        assert_eq!(found.size(), wire.len());
        let mut again = vec![0; wire.len()];
        assert_eq!(write(&found, &wire, &mut again)?, wire.len());
        assert_eq!(again, wire);
        Ok((wire, found))
    }
    /// Reads `wire` cut short at every length: each cut is refused.
    fn refuses_every_cut<T: Wire>(wire: &[u8]) {
        for cut in 0..wire.len() {
            assert!(read::<T>(&wire[..cut]).is_err());
        }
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
    /// Whether the frame's data runs to the end of the packet, so that a
    /// shorter input is still a frame.
    const fn open_ended(frame: &Frame) -> bool {
        matches!(
            frame,
            Frame::Stream(_)
                | Frame::StreamFin(_)
                | Frame::StreamOffset(_)
                | Frame::StreamOffsetFin(_)
        )
    }
    fn check_frame(frame: Frame, source: &[u8]) -> Result<Vec<u8>, Error> {
        let (wire, found) = check(&frame, source)?;
        assert_eq!(frame_at_zero(found), frame_at_zero(frame));
        if !open_ended(&frame) {
            refuses_every_cut::<Frame>(&wire);
        }
        Ok(wire)
    }
    #[test]
    fn integers_preserve_values_and_widths_at_every_boundary() -> Result<(), Error> {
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
                    assert!(write(&input, &[], &mut [0; 8]).is_err());
                    continue;
                }
                let (wire, found) = check(&input, &[])?;
                assert_eq!(found, input);
                let mut independent = octets::Octets::with_slice(&wire);
                let number = independent.get_varint().map_err(|_| Error::Cut)?;
                assert!(number == value && independent.cap() == 0);
                refuses_every_cut::<VarInt>(&wire);
            }
        }
        for value in [MAX_VARINT.saturating_add(1), u64::MAX] {
            assert!(VarInt::new(value).is_err());
        }
        Ok(())
    }
    #[test]
    fn integers_stop_before_the_next_value() -> Result<(), Error> {
        let values = [
            VarInt::new(63)?,
            VarInt::new(16384)?,
            VarInt::new(MAX_VARINT)?,
        ];
        let mut wire = Vec::new();
        for value in values {
            wire.extend(check(&value, &[])?.0);
        }
        let mut reader = Reader::new(&wire);
        for value in values {
            assert_eq!(reader.varint()?, value);
        }
        assert_eq!(reader.left(), 0);
        Ok(())
    }
    #[test]
    fn octet_lengths_cover_exactly_their_spans() -> Result<(), Error> {
        for length in [0, 1, 63, 64, 257] {
            let source = vec![0xa5; length];
            let value = octets(&source);
            let (wire, found) = check(&value, &source)?;
            assert!(found.width == value.width && found.data.of(&wire) == Some(source.as_slice()));
            refuses_every_cut::<Octets>(&wire);
            let mut independent = octets::Octets::with_slice(&wire);
            let n = independent.get_varint().map_err(|_| Error::Cut)?;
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
    fn every_base_frame_preserves_its_fields() -> Result<(), Error> {
        for n in [0, 7, 16384] {
            let data = b"stream data";
            let id = integer(n);
            let frames = [
                Frame::Padding,
                Frame::Ping,
                Frame::HandshakeDone,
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
                bytes.extend(check(&range, &[])?.0);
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
            let mut room = [0; 128];
            let invalid = Ack {
                head: AckHead {
                    largest: integer(1),
                    ..head
                },
                ..ack
            };
            if count > 0 {
                assert!(write(&invalid, &bytes, &mut room).is_err());
            }
            let invalid = Ack {
                head: AckHead {
                    count: integer(u64::from(count.saturating_add(1))),
                    ..head
                },
                ..ack
            };
            assert!(write(&invalid, &bytes, &mut room).is_err());
        }
        assert_eq!(read::<Ack>(&[0, 0, 1, 0, 0, 0]), Err(Error::Range));
        Ok(())
    }
    #[test]
    fn acknowledgments_accept_ranges_within_the_packet_extent() -> Result<(), Error> {
        let mut wire = vec![2, 0x48, 0x02, 0, 0x44, 0x01, 0];
        wire.resize(2057, 0);
        let (found, used) = read::<Frame>(&wire)?;
        assert_eq!(used, wire.len());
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
        assert_eq!(read::<Frame>(&wire[..2056]), Err(Error::Cut));
        wire[2] = 1;
        assert_eq!(read::<Frame>(&wire), Err(Error::Range));
        Ok(())
    }

    #[test]
    fn frame_tags_are_minimal_known_values() -> Result<(), Error> {
        for value in [0, 1, 2, 8, 30] {
            for width in [2, 4, 8] {
                let (wire, _) = check(&VarInt { value, width }, &[])?;
                assert_eq!(read::<Frame>(&wire), Err(Error::Shape(Flaw::Tag)));
            }
        }
        for tag in 0x1f..=0x3f {
            assert_eq!(read::<Frame>(&[tag]), Err(Error::Shape(Flaw::Tag)));
        }
        Ok(())
    }
    #[test]
    fn frame_constraints_apply_to_lengths_offsets_counts_and_ids() -> Result<(), Error> {
        let source = [0xa5; 21];
        let mut room = [0; 128];
        for n in [
            MAX_STREAM_COUNT,
            MAX_STREAM_COUNT.saturating_add(1),
            MAX_VARINT,
        ] {
            let count = StreamCount { value: integer(n) };
            let fits = n <= MAX_STREAM_COUNT;
            assert_eq!(write(&count, &[], &mut room).is_ok(), fits);
            let mut wire = vec![0; 8];
            Writer::new(&mut wire).varint(integer(n))?;
            assert_eq!(read::<StreamCount>(&wire).is_ok(), fits);
        }
        for length in 0..=source.len() {
            let data = &source[..length];
            let token = NewToken {
                token: octets(data),
            };
            assert_eq!(write(&token, data, &mut room).is_ok(), length > 0);
            let cid = NewConnectionId {
                sequence: integer(1),
                retire_prior_to: integer(1),
                id: span(data),
                reset_token: [0; 16],
            };
            assert_eq!(
                write(&cid, data, &mut room).is_ok(),
                length > 0 && length <= MAX_CID_LEN
            );
        }
        let reversed = NewConnectionId {
            sequence: integer(1),
            retire_prior_to: integer(2),
            id: span(&source),
            reset_token: [0; 16],
        };
        assert_eq!(
            write(&reversed, &source, &mut room),
            Err(Error::ConnectionId)
        );
        for offset in [MAX_VARINT.saturating_sub(1), MAX_VARINT] {
            for length in 0..=2 {
                let data = &source[..length];
                let value = Crypto {
                    offset: integer(offset),
                    data: octets(data),
                };
                assert_eq!(
                    write(&value, data, &mut room).is_ok(),
                    offset
                        .checked_add(length as u64)
                        .is_some_and(|n| n <= MAX_VARINT)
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
        let mut wire = vec![0; packet.size()];
        assert_eq!(packet.write(source, &mut wire)?, wire.len());
        assert!(packet.write(source, &mut vec![0; wire.len() - 1]).is_err());
        let (found, used) = Packet::read(&wire, short_len)?;
        assert_eq!(used, wire.len());
        assert_eq!(packet_at_zero(found), packet_at_zero(packet));
        let mut again = vec![0; wire.len()];
        assert_eq!(found.write(&wire, &mut again)?, wire.len());
        assert_eq!(again, wire);
        Ok(wire)
    }
    #[test]
    fn packet_versions_and_number_widths_preserve_headers() -> Result<(), Error> {
        let bytes = [0xa5; 32];
        for version in [VERSION_1, VERSION_2] {
            for len in 1..=4 {
                let header = LongFields {
                    version,
                    dcid: span(&bytes[..8]),
                    scid: Span::EMPTY,
                };
                let number = PacketNumber { value: 17, len };
                let payload = span(&bytes[..10]);
                let length = integer(10u64.saturating_add(u64::from(len)));
                let packet = Packet::Initial {
                    header,
                    token: octets(&bytes[..3]),
                    length,
                    number,
                    payload,
                };
                let wire = check_packet(packet, &bytes, 0)?;
                for cut in 0..wire.len() {
                    assert!(Packet::read(&wire[..cut], 0).is_err());
                }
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
                        token: span(&bytes[..3]),
                        tag: span(&bytes[..16]),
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
                        dcid: span(&bytes[..short_len]),
                        number: PacketNumber { value: 257, len: 2 },
                        payload: span(&bytes),
                    };
                    check_packet(packet, &bytes, short_len)?;
                }
            }
        }
        assert_eq!(
            Packet::read(&[0x40; 32], MAX_CID_LEN + 1),
            Err(Error::ConnectionId)
        );
        Ok(())
    }
    #[test]
    fn invariant_headers_preserve_unknown_versions_and_version_lists() -> Result<(), Error> {
        let mut versions = Vec::new();
        for value in [VERSION_1, VERSION_2] {
            versions.extend(check(&Version::new(value), &[])?.0);
        }
        let header = LongFields {
            version: 0,
            dcid: Span::EMPTY,
            scid: Span::EMPTY,
        };
        let wire = check_packet(
            Packet::VersionNegotiation {
                unused: 0,
                header,
                versions: List::new(span(&versions), 2),
            },
            &versions,
            0,
        )?;
        let (found, _) = Packet::read(&wire, 0)?;
        if let Packet::VersionNegotiation { versions, .. } = found {
            let listed: Vec<u32> = versions.items(&wire).map(|v| v.value.get()).collect();
            assert_eq!(listed, [VERSION_1, VERSION_2]);
        } else {
            panic!("expected version negotiation");
        }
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
            assert_eq!(Packet::read(&wire, 0), Err(Error::Version));
        }
        Ok(())
    }
    #[test]
    fn packet_bits_lengths_and_truncation_are_checked() -> Result<(), Error> {
        for len in 0..=255 {
            assert_eq!(
                PacketNumber::read_from(&mut Reader::new(&[0; 4]), len).is_ok(),
                (1..=4).contains(&len)
            );
            assert_eq!(
                PacketNumber { value: 0, len }
                    .write_to(&mut Writer::new(&mut [0; 4]))
                    .is_ok(),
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
            let mut wire = vec![0; usize::from(len)];
            number.write_to(&mut Writer::new(&mut wire))?;
            assert_eq!(
                PacketNumber::read_from(&mut Reader::new(&wire), len)?,
                number
            );
            if len < 4 {
                let too_wide = PacketNumber {
                    value: value + 1,
                    len,
                };
                assert_eq!(
                    too_wide.write_to(&mut Writer::new(&mut [0; 4])),
                    Err(Error::PacketNumber)
                );
            }
        }
        assert_eq!(Packet::read(&[0, 0], 0), Err(Error::FixedBit));
        assert_eq!(Packet::read(&[0x18, 0], 0), Err(Error::FixedBit));
        assert_eq!(Packet::read(&[0x58, 0], 0), Err(Error::ReservedBits));
        assert_eq!(Packet::read(&[0x48, 0], 0), Err(Error::ReservedBits));
        let wire = [0xe0, 0, 0, 0, 1, 0, 0, 2, 0, 0];
        assert!(matches!(Packet::read(&wire, 0), Ok((_, 10))));
        for end in 1..wire.len() {
            assert!(Packet::read(&wire[..end], 0).is_err());
        }
        // RFC 9000 17.2 and 17.3.1: Packet Payload (8..) is at least one octet.
        assert_eq!(
            Packet::read(&[0xe0, 0, 0, 0, 1, 0, 0, 1, 0], 0),
            Err(Error::Length)
        );
        assert_eq!(Packet::read(&[0x40, 0], 0), Err(Error::Length));
        assert_eq!(
            Packet::read(&[0xe0, 0, 0, 0, 1, 0, 0, 0], 0),
            Err(Error::Length)
        );
        assert_eq!(
            Packet::read(&[0xf0, 0, 0, 0, 1, 0, 0], 0),
            Err(Error::EmptyToken)
        );
        Ok(())
    }
    #[test]
    fn coalesced_packets_read_one_after_another() -> Result<(), Error> {
        let bytes = [0xa5; 16];
        let header = LongFields {
            version: VERSION_1,
            dcid: span(&bytes[..4]),
            scid: Span::EMPTY,
        };
        let number = PacketNumber { value: 1, len: 1 };
        let first = Packet::Initial {
            header,
            token: Octets::EMPTY,
            length: integer(9),
            number,
            payload: span(&bytes[..8]),
        };
        let second = Packet::Short {
            spin: false,
            key_phase: true,
            dcid: span(&bytes[..4]),
            number,
            payload: span(&bytes),
        };
        let mut wire = vec![0; first.size() + second.size()];
        let used = first.write(&bytes, &mut wire)?;
        second.write(&bytes, &mut wire[used..])?;
        let (found, taken) = Packet::read(&wire, 4)?;
        assert_eq!(
            (packet_at_zero(found), taken),
            (packet_at_zero(first), used)
        );
        let (found, taken) = Packet::read(&wire[used..], 4)?;
        assert_eq!(
            (packet_at_zero(found), taken),
            (packet_at_zero(second), wire.len() - used)
        );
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
                assert_eq!(write(&parameter, &[], &mut [0; 64]).is_ok(), allowed);
                if allowed {
                    let (wire, found) = check(&parameter, &[])?;
                    assert_eq!(found, parameter);
                    refuses_every_cut::<TransportParameter>(&wire);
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
                let data = &bytes[..length];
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
                assert_eq!(write(&parameter, data, &mut [0; 64]).is_ok(), allowed);
                if allowed {
                    let (wire, _) = check(&parameter, data)?;
                    refuses_every_cut::<TransportParameter>(&wire);
                }
            }
        }
        let preferred = PreferredAddress {
            ipv4: [127, 0, 0, 1],
            ipv4_port: 443,
            ipv6: [0; 16],
            ipv6_port: 443,
            connection_id: span(&bytes[..8]),
            reset_token: [0xa5; 16],
        };
        let (wire, found) = check(
            &TransportParameter {
                id: integer(13),
                width: 8,
                value: ParameterValue::Preferred(preferred),
            },
            &bytes,
        )?;
        refuses_every_cut::<TransportParameter>(&wire);
        match found.value {
            ParameterValue::Preferred(found) => {
                assert_eq!(found.ipv4, preferred.ipv4);
                assert_eq!(found.ipv4_port, 443);
                assert_eq!(found.connection_id.of(&wire), Some(&bytes[..8]));
                assert_eq!(found.reset_token, preferred.reset_token);
            }
            _ => panic!("expected a preferred address"),
        }
        for cid_len in [0, 21] {
            let mut body = vec![0; 25];
            body[24] = cid_len;
            body.resize(25 + usize::from(cid_len) + 16, 0);
            let mut wire = vec![13, body.len() as u8];
            wire.extend(&body);
            assert_eq!(read::<TransportParameter>(&wire), Err(Error::ConnectionId));
        }
        assert_eq!(
            read::<TransportParameter>(&[3, 0]),
            Err(Error::Shape(Flaw::Short))
        );
        assert_eq!(
            read::<TransportParameter>(&[3, 2, 0, 0]),
            Err(Error::Shape(Flaw::Spare))
        );
        assert_eq!(
            read::<TransportParameter>(&[2, 1, 0]),
            Err(Error::Parameter)
        );
        Ok(())
    }
}
