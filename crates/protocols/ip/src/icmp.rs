//! Headers: IPv4 echo, destination unreachable, source quench, redirect,
//! time exceeded, parameter problem, timestamp and information messages
//! (RFC 792), and IPv6 echo, destination unreachable, packet too big,
//! time exceeded and parameter problem messages (RFC 4443).
//!
//! `read` reads the header at the front of a message where it lies and ends
//! at the header boundary; `read_v4` and `read_v6` read a whole message,
//! checking the checksum over every octet (for `ICMPv6` with the RFC 4443
//! section 2.3 pseudo-header). `write` writes a header in front of a
//! message's data; `encode_v4` and `encode_v6` write and seal a whole
//! message. The checksum is carried unchanged by `read` and `write`: `seal4`
//! and `seal6` write it over the whole message (RFC 792; RFC 4443 section
//! 2.3, with the IPv6 pseudo-header), and a receiver checks it with
//! `internet` for ICMP and `checksum6` for `ICMPv6`. Unused fields are
//! ignored on receipt and written as zero.

use fictionet_codec::checksum::{Internet, internet};
use fictionet_codec::emit::Emit;
use fictionet_codec::parse::Bytewise;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Family {
    V4,
    V6,
}

/// Echo and information identifiers are independent unsigned numbers.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Echo {
    pub identifier: u16,
    pub sequence: u16,
}

/// Timestamp values retain the high bit that marks a nonstandard clock.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Timestamp {
    pub echo: Echo,
    pub originate: u32,
    pub receive: u32,
    pub transmit: u32,
}

/// The second half of the second word of a Destination Unreachable (RFC
/// 1191 4).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NextHopMtu {
    /// Codes other than 4: the octets are unused.
    Unused,
    /// Code 4: the MTU of the next-hop network.
    Mtu(u16),
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Message {
    V4EchoReply(Echo),
    /// Every code is read (RFC 792 0-5, RFC 1122 3.2.2.1 6-12, RFC 1812
    /// 5.2.7.1 13-15, and later codes as received). Code 4 carries the
    /// Next-Hop MTU in the low half of the second word (RFC 1191 4); it is
    /// `Mtu` exactly for code 4.
    V4DestinationUnreachable {
        code: u8,
        next_hop_mtu: NextHopMtu,
    },
    /// Read, never sent (RFC 6633 3).
    V4SourceQuench,
    V4Redirect {
        code: u8,
        gateway: [u8; 4],
    },
    /// Read with any code, which RFC 792 gives as 0 and Linux answers
    /// whatever it is; sent with code 0.
    V4EchoRequest {
        code: u8,
        echo: Echo,
    },
    V4TimeExceeded {
        code: u8,
    },
    /// Code 0 points at the octet in error; code 1 is "required option is
    /// missing" (RFC 1122 3.2.2.5).
    V4ParameterProblem {
        code: u8,
        pointer: u8,
    },
    V4TimestampRequest(Timestamp),
    V4TimestampReply(Timestamp),
    V4InformationRequest(Echo),
    V4InformationReply(Echo),
    V6DestinationUnreachable {
        code: u8,
    },
    V6PacketTooBig {
        mtu: u32,
    },
    V6TimeExceeded {
        code: u8,
    },
    V6ParameterProblem {
        code: u8,
        pointer: u32,
    },
    /// Read with any code, which RFC 4443 4.1 gives as 0 and Linux
    /// answers whatever it is; sent with code 0.
    V6EchoRequest {
        code: u8,
        echo: Echo,
    },
    V6EchoReply(Echo),
    /// Any other ICMP type: read so that the caller can discard it (RFC
    /// 1122 3.2.2), never sent. Its header is the type, code and checksum;
    /// the rest of the message is its data.
    V4Unknown {
        kind: u8,
        code: u8,
    },
    /// Any other ICMPv6 type: an error message below 128, which goes to
    /// the upper layer (RFC 4443 2.4 (a)), or an informational message
    /// from 128, which is discarded (2.4 (b)). Its header is the type,
    /// code and checksum; the rest of the message is its data.
    V6Unknown {
        kind: u8,
        code: u8,
    },
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    Cut,
    Type,
    Code,
    Length,
    /// The checksum over the whole message does not verify.
    Checksum,
}

impl core::fmt::Display for Error {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "ICMP header: {self:?}")
    }
}

impl core::error::Error for Error {}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Header {
    pub checksum: u16,
    pub message: Message,
}

/// The most octets a header has before its data: the twenty of an ICMP
/// Timestamp or Timestamp Reply (RFC 792).
pub const HEADER_MAX: usize = 20;

/// `ICMPv6`'s Next Header value, in the pseudo-header (RFC 4443 section 2.3).
const ICMPV6: u8 = 58;

impl Header {
    /// The emitter of this header: `write` into a header of its own. The
    /// checksum is written as given: the caller computes it over the whole
    /// message.
    ///
    /// # Errors
    ///
    /// As `write`.
    pub fn emitter(&self) -> Result<PutHeader, Error> {
        let mut bytes = [0; HEADER_MAX];
        let length = write(self, &mut bytes)?;
        Ok(PutHeader {
            bytes,
            length,
            at: 0,
        })
    }
}

/// The family, type and code of a message.
const fn kind_and_code(message: Message) -> (Family, u8, u8) {
    match message {
        Message::V4EchoReply(_) => (Family::V4, 0, 0),
        Message::V4DestinationUnreachable { code, .. } => (Family::V4, 3, code),
        Message::V4SourceQuench => (Family::V4, 4, 0),
        Message::V4Redirect { code, .. } => (Family::V4, 5, code),
        Message::V4EchoRequest { code, .. } => (Family::V4, 8, code),
        Message::V4TimeExceeded { code } => (Family::V4, 11, code),
        Message::V4ParameterProblem { code, .. } => (Family::V4, 12, code),
        Message::V4TimestampRequest(_) => (Family::V4, 13, 0),
        Message::V4TimestampReply(_) => (Family::V4, 14, 0),
        Message::V4InformationRequest(_) => (Family::V4, 15, 0),
        Message::V4InformationReply(_) => (Family::V4, 16, 0),
        Message::V6DestinationUnreachable { code } => (Family::V6, 1, code),
        Message::V6PacketTooBig { .. } => (Family::V6, 2, 0),
        Message::V6TimeExceeded { code } => (Family::V6, 3, code),
        Message::V6ParameterProblem { code, .. } => (Family::V6, 4, code),
        Message::V6EchoRequest { code, .. } => (Family::V6, 128, code),
        Message::V6EchoReply(_) => (Family::V6, 129, 0),
        Message::V4Unknown { kind, code } => (Family::V4, kind, code),
        Message::V6Unknown { kind, code } => (Family::V6, kind, code),
    }
}

/// The header's length as sent: eight octets, twenty for the Timestamp and
/// Timestamp Reply, four for an `ICMPv6` type RFC 4443 does not define.
///
/// # Errors
///
/// `Type` for an unknown ICMP type, and for an unknown `ICMPv6` message whose
/// type is one RFC 4443 defines.
const fn sent_length(message: Message) -> Result<usize, Error> {
    match message {
        Message::V4TimestampRequest(_) | Message::V4TimestampReply(_) => Ok(20),
        Message::V4Unknown { .. } => Err(Error::Type),
        Message::V6Unknown { kind, .. } => {
            if header_length(Family::V6, kind) == 4 {
                Ok(4)
            } else {
                Err(Error::Type)
            }
        }
        _ => Ok(8),
    }
}

/// RFC 1191 4: a Destination Unreachable carries a Next-Hop MTU exactly
/// with code 4.
///
/// # Errors
///
/// `Code` for a Next-Hop MTU with another code, or none with code 4.
const fn check_next_hop_mtu(message: Message) -> Result<(), Error> {
    match message {
        Message::V4DestinationUnreachable { code, next_hop_mtu } => match next_hop_mtu {
            NextHopMtu::Mtu(_) => {
                if code == 4 {
                    Ok(())
                } else {
                    Err(Error::Code)
                }
            }
            NextHopMtu::Unused => {
                if code == 4 {
                    Err(Error::Code)
                } else {
                    Ok(())
                }
            }
        },
        _ => Ok(()),
    }
}

/// Writes `value` big-endian at `at` of `out`, which holds it.
fn put16(out: &mut [u8], at: usize, value: u16) {
    out[at..at + 2].copy_from_slice(&value.to_be_bytes());
}

/// Writes `value` big-endian from `at` of `out`, which holds it.
fn put32(out: &mut [u8], at: usize, value: u32) {
    out[at..at + 4].copy_from_slice(&value.to_be_bytes());
}

/// Writes the octets of `message` after the checksum, through its header's
/// length, into `out`, which holds them: its fields, and zero for the
/// octets RFC 792 and RFC 4443 call unused.
fn put_fields(message: Message, out: &mut [u8]) {
    match message {
        Message::V4EchoReply(echo)
        | Message::V4EchoRequest { echo, .. }
        | Message::V4InformationRequest(echo)
        | Message::V4InformationReply(echo)
        | Message::V6EchoRequest { echo, .. }
        | Message::V6EchoReply(echo) => put_echo(out, echo),
        Message::V4TimestampRequest(stamp) | Message::V4TimestampReply(stamp) => {
            put_echo(out, stamp.echo);
            put32(out, 8, stamp.originate);
            put32(out, 12, stamp.receive);
            put32(out, 16, stamp.transmit);
        }
        Message::V4DestinationUnreachable { next_hop_mtu, .. } => {
            let mtu = match next_hop_mtu {
                NextHopMtu::Mtu(mtu) => mtu as u32,
                NextHopMtu::Unused => 0,
            };
            put32(out, 4, mtu);
        }
        Message::V4Redirect { gateway, .. } => out[4..8].copy_from_slice(&gateway),
        Message::V4ParameterProblem { pointer, .. } => put32(out, 4, (pointer as u32) << 24),
        Message::V6PacketTooBig { mtu: word }
        | Message::V6ParameterProblem { pointer: word, .. } => put32(out, 4, word),
        Message::V4SourceQuench
        | Message::V4TimeExceeded { .. }
        | Message::V6DestinationUnreachable { .. }
        | Message::V6TimeExceeded { .. } => put32(out, 4, 0),
        Message::V4Unknown { .. } | Message::V6Unknown { .. } => {}
    }
}

/// The identifier and sequence number of an echo or information message.
fn put_echo(out: &mut [u8], echo: Echo) {
    put16(out, 4, echo.identifier);
    put16(out, 6, echo.sequence);
}

/// Writes `header` at the front of `out` and gives its length: the type,
/// the code, the checksum as given, and the message's fields.
///
/// # Errors
///
/// `Type` for a Source Quench, which is never sent (RFC 6633 3), an unknown
/// ICMP type, or an unknown `ICMPv6` type whose number is one RFC 4443
/// defines; `Code` for a code no RFC defines for the message, or a Next-Hop
/// MTU given with a Destination Unreachable code other than 4 or left out
/// of code 4; `Length` when `out` is shorter than the header. Nothing is
/// written then.
pub fn write(header: &Header, out: &mut [u8]) -> Result<usize, Error> {
    let message = header.message;
    let (family, kind, code) = kind_and_code(message);
    check_sent_code(family, kind, code)?;
    check_next_hop_mtu(message)?;
    let length = sent_length(message)?;
    if out.len() < length {
        return Err(Error::Length);
    }
    out[0] = kind;
    out[1] = code;
    put16(out, 2, header.checksum);
    put_fields(message, out);
    Ok(length)
}

/// The header length of a type: eight octets, twenty for the ICMP
/// Timestamp and Timestamp Reply (RFC 792, RFC 4443 3 and 4), and four
/// (type, code and checksum) for a type RFC 792 or RFC 4443 does not
/// define.
const fn header_length(family: Family, kind: u8) -> usize {
    match (family, kind) {
        (Family::V4, 13 | 14) => 20,
        (Family::V4, 0 | 3 | 4 | 5 | 8 | 11 | 12 | 15 | 16)
        | (Family::V6, 1 | 2 | 3 | 4 | 128 | 129) => 8,
        _ => 4,
    }
}

/// The codes a receiver reads. Echo Reply, Timestamp, Information and
/// Source Quench messages have code 0 (RFC 792; RFC 4443 4.2). An Echo
/// Request is read with any code: RFC 792 and RFC 4443 4.1 give it code 0
/// and say nothing of another, and Linux answers one of any code. The error
/// messages are read with any code: a code defined after RFC 792 or RFC
/// 4443 is passed up as received (RFC 1122 3.2.2.1, RFC 1812 5.2.7.1), and
/// the Packet Too Big code is ignored (RFC 4443 3.2).
const fn check_received_code(family: Family, kind: u8, code: u8) -> Result<(), Error> {
    match (family, kind) {
        (Family::V4, 0 | 4 | 13 | 14 | 15 | 16) | (Family::V6, 129) => {
            if code == 0 {
                Ok(())
            } else {
                Err(Error::Code)
            }
        }
        _ => Ok(()),
    }
}

/// The codes a sender originates: Destination Unreachable 0-15 (RFC 792,
/// RFC 1122 3.2.2.1, RFC 1812 5.2.7.1), Redirect 0-3, Time Exceeded 0-1,
/// Parameter Problem 0-1 (RFC 1122 3.2.2.5); ICMPv6 Destination
/// Unreachable 0-6, Time Exceeded 0-1, Parameter Problem 0-3 (RFC 4443,
/// RFC 7112); code 0 for every other message RFC 792 and RFC 4443 define,
/// and any code for another ICMPv6 type. Source Quench is never sent (RFC
/// 6633 3), nor is an unknown ICMP type.
fn check_sent_code(family: Family, kind: u8, code: u8) -> Result<(), Error> {
    let most = match (family, kind) {
        (Family::V4, 3) => 15,
        (Family::V4, 5) | (Family::V6, 4) => 3,
        (Family::V4, 11 | 12) | (Family::V6, 3) => 1,
        (Family::V6, 1) => 6,
        (Family::V4, 0 | 8 | 13 | 14 | 15 | 16) | (Family::V6, 2 | 128 | 129) => 0,
        (Family::V6, _) => 255,
        (Family::V4, _) => return Err(Error::Type),
    };
    if code <= most {
        Ok(())
    } else {
        Err(Error::Code)
    }
}

/// Big-endian 16 bits at `at` of `b`, which holds them.
const fn be16(b: &[u8], at: usize) -> u16 {
    ((b[at] as u16) << 8) | (b[at + 1] as u16)
}

/// Big-endian 32 bits from `at` of `b`, which holds them.
const fn be32(b: &[u8], at: usize) -> u32 {
    ((b[at] as u32) << 24)
        | ((b[at + 1] as u32) << 16)
        | ((b[at + 2] as u32) << 8)
        | (b[at + 3] as u32)
}

/// The identifier and sequence number at octets 4 to 7 of `b`.
const fn echo_at(b: &[u8]) -> Echo {
    Echo {
        identifier: be16(b, 4),
        sequence: be16(b, 6),
    }
}

/// The identifier, sequence number and three timestamps of a Timestamp or
/// Timestamp Reply whose twenty octets begin `b`.
const fn timestamp_at(b: &[u8]) -> Timestamp {
    Timestamp {
        echo: echo_at(b),
        originate: be32(b, 8),
        receive: be32(b, 12),
        transmit: be32(b, 16),
    }
}

/// The message whose whole header begins `b`.
const fn read_message(family: Family, b: &[u8]) -> Message {
    let code = b[1];
    match (family, b[0]) {
        (Family::V4, 0) => Message::V4EchoReply(echo_at(b)),
        (Family::V4, 3) => Message::V4DestinationUnreachable {
            code,
            next_hop_mtu: next_hop_mtu(code, be16(b, 6)),
        },
        (Family::V4, 4) => Message::V4SourceQuench,
        (Family::V4, 5) => Message::V4Redirect {
            code,
            gateway: [b[4], b[5], b[6], b[7]],
        },
        (Family::V4, 8) => Message::V4EchoRequest {
            code,
            echo: echo_at(b),
        },
        (Family::V4, 11) => Message::V4TimeExceeded { code },
        (Family::V4, 12) => Message::V4ParameterProblem {
            code,
            pointer: b[4],
        },
        (Family::V4, 13) => Message::V4TimestampRequest(timestamp_at(b)),
        (Family::V4, 14) => Message::V4TimestampReply(timestamp_at(b)),
        (Family::V4, 15) => Message::V4InformationRequest(echo_at(b)),
        (Family::V4, 16) => Message::V4InformationReply(echo_at(b)),
        (Family::V6, 1) => Message::V6DestinationUnreachable { code },
        (Family::V6, 2) => Message::V6PacketTooBig { mtu: be32(b, 4) },
        (Family::V6, 3) => Message::V6TimeExceeded { code },
        (Family::V6, 4) => Message::V6ParameterProblem {
            code,
            pointer: be32(b, 4),
        },
        (Family::V6, 128) => Message::V6EchoRequest {
            code,
            echo: echo_at(b),
        },
        (Family::V6, 129) => Message::V6EchoReply(echo_at(b)),
        (Family::V4, kind) => Message::V4Unknown { kind, code },
        (Family::V6, kind) => Message::V6Unknown { kind, code },
    }
}

/// RFC 1191 4: octets 6 and 7 of a Destination Unreachable are the
/// Next-Hop MTU for code 4, and unused for the other codes.
const fn next_hop_mtu(code: u8, low: u16) -> NextHopMtu {
    if code == 4 {
        NextHopMtu::Mtu(low)
    } else {
        NextHopMtu::Unused
    }
}

/// The header at the front of `message`, an ICMP message of `family`, read
/// where it lies: the type and the code, then the checksum as carried and
/// the message's fields. The data after the header is the caller's.
///
/// # Errors
///
/// `Cut` for a message shorter than its type's header; `Code` for a code
/// other than 0 where the message's format says "Code 0", once the type
/// and code are there.
#[inline]
pub const fn read(family: Family, message: &[u8]) -> Result<Header, Error> {
    if message.len() < 2 {
        return Err(Error::Cut);
    }
    let kind = message[0];
    match check_received_code(family, kind, message[1]) {
        Ok(()) => {}
        Err(error) => return Err(error),
    }
    if message.len() < header_length(family, kind) {
        return Err(Error::Cut);
    }
    Ok(Header {
        checksum: be16(message, 2),
        message: read_message(family, message),
    })
}

/// Writes the checksum of the ICMP message `message` into its checksum
/// field: the ones' complement of the ones' complement sum of the message
/// with that field zero (RFC 792). Gives `false`, and writes nothing, for a
/// message without the field.
pub fn seal4(message: &mut [u8]) -> bool {
    if message.len() < 4 {
        return false;
    }
    put16(message, 2, 0);
    let sum = internet(message);
    put16(message, 2, sum);
    true
}

/// The four 32-bit words of `address` added: a number equal, modulo 65535,
/// to the sum of its eight 16-bit words, since 2^16 and 2^32 are each 1
/// more than a multiple of 65535.
const fn quads(address: u128) -> u64 {
    ((address >> 96) as u32) as u64
        + ((address >> 64) as u32) as u64
        + ((address >> 32) as u32) as u64
        + (address as u32) as u64
}

/// The `ICMPv6` pseudo-header checksum state (RFC 8200 section 8.1,
/// RFC 4443 section 2.3): the addresses, the 32-bit upper-layer packet
/// length, and Next Header 58. Feed the `ICMPv6` message octets into the
/// returned [`Internet`] state to obtain its checksum.
#[must_use]
pub const fn pseudo6(source: u128, destination: u128, length: u32) -> Internet {
    let pseudo = quads(source) + quads(destination) + (length as u64) + (ICMPV6 as u64);
    Internet::of_total(pseudo)
}

/// The `ICMPv6` checksum of `message` from `source` to `destination` (RFC
/// 4443 section 2.3): the ones' complement of the ones' complement sum of
/// the pseudo-header of RFC 8200 section 8.1 (the addresses, the message's
/// length in 32 bits, and the Next Header 58) and the message, its checksum
/// field as it is. A message that carries its checksum gives zero.
#[must_use]
pub fn checksum6(source: u128, destination: u128, message: &[u8]) -> u16 {
    let mut sum = pseudo6(source, destination, message.len() as u32);
    let _ = sum.run(message);
    sum.value()
}

/// Writes the `ICMPv6` checksum of `message` from `source` to `destination`
/// into its checksum field, computed with that field zero (RFC 4443 section
/// 2.3). Gives `false`, and writes nothing, for a message without the field.
pub fn seal6(source: u128, destination: u128, message: &mut [u8]) -> bool {
    if message.len() < 4 {
        return false;
    }
    put16(message, 2, 0);
    let sum = checksum6(source, destination, message);
    put16(message, 2, sum);
    true
}

/// One whole ICMP message, `bytes` being all of the IP datagram's data
/// (RFC 792): its header, read by [`read`], whose checksum must verify over
/// every octet of the message ("The checksum is the 16-bit ones's complement
/// of the one's complement sum of the ICMP message starting with the ICMP
/// Type").
///
/// # Errors
///
/// `Cut` for fewer octets than the type's header, `Code` for a code the
/// message does not take, `Checksum` for a checksum that does not verify.
pub fn read_v4(bytes: &[u8]) -> Result<Header, Error> {
    match read(Family::V4, bytes) {
        Ok(header) => {
            if internet(bytes) == 0 {
                Ok(header)
            } else {
                Err(Error::Checksum)
            }
        }
        Err(error) => Err(error),
    }
}

/// One whole `ICMPv6` message, `bytes` being all of the upper-layer data of
/// the packet from `source` to the final destination `destination` (RFC 4443
/// 2.3): its header, read by [`read`], whose checksum must verify over the
/// RFC 8200 section 8.1 pseudo-header (with Next Header 58) and every octet
/// of the message.
///
/// # Errors
///
/// `Cut` for fewer octets than the type's header, `Code` for an echo code
/// other than 0, `Checksum` for a checksum that does not verify.
pub fn read_v6(source: u128, destination: u128, bytes: &[u8]) -> Result<Header, Error> {
    match read(Family::V6, bytes) {
        Ok(header) => {
            if checksum6(source, destination, bytes) == 0 {
                Ok(header)
            } else {
                Err(Error::Checksum)
            }
        }
        Err(error) => Err(error),
    }
}

/// Whether `quote` begins with a valid quoted IPv4 header for an ICMP
/// error message (RFC 792, RFC 1122 3.2.2): version 4, IHL at least 5,
/// and at least the header's length of octets present.
#[must_use]
pub const fn valid_v4_quote(quote: &[u8]) -> bool {
    if quote.len() < 20 {
        return false;
    }
    let first = quote[0];
    if (first >> 4) != 4 {
        return false;
    }
    let ihl = first & 0x0f;
    if ihl < 5 {
        return false;
    }
    quote.len() >= (ihl as usize) * 4
}

/// Whether `quote` meets the RFC 1812 section 5.2.2 router exception for
/// reporting a Parameter Problem (code 0, pointer 0) on IHL 4: version 4,
/// IHL 4, at least 16 octets, Total Length at least 16, and a 16-octet
/// header checksum that verifies.
#[must_use]
pub fn reportable_v4_bad_ihl(quote: &[u8]) -> bool {
    if quote.len() < 16 {
        return false;
    }
    let first = quote[0];
    if (first >> 4) != 4 {
        return false;
    }
    if (first & 0x0f) != 4 {
        return false;
    }
    if be16(quote, 2) < 16 {
        return false;
    }
    internet(&quote[..16]) == 0
}

/// Whether `data` is permitted after the header of an originated ICMP
/// message (RFC 792, RFC 1122 3.2.2, RFC 1812 5.2.2).
fn valid_v4_data(message: Message, data: &[u8]) -> bool {
    match message {
        Message::V4DestinationUnreachable { .. }
        | Message::V4Redirect { .. }
        | Message::V4TimeExceeded { .. } => valid_v4_quote(data),
        Message::V4ParameterProblem { code, pointer } => {
            if valid_v4_quote(data) {
                true
            } else if code == 0 {
                if pointer == 0 {
                    reportable_v4_bad_ihl(data)
                } else {
                    false
                }
            } else {
                false
            }
        }
        Message::V4TimestampRequest(_)
        | Message::V4TimestampReply(_)
        | Message::V4InformationRequest(_)
        | Message::V4InformationReply(_) => data.is_empty(),
        _ => true,
    }
}

/// Encodes one whole ICMP message into `out` and gives its length: the
/// header from [`write`](fn@write), `data` after it, and the checksum over
/// the whole message via [`seal4`] (RFC 792). Fixed-length messages (Timestamp and
/// Information) require `data` to be empty; error messages require `data`
/// to begin with a valid quoted IPv4 header ([`valid_v4_quote`], or
/// [`reportable_v4_bad_ihl`] for Parameter Problem code 0, pointer 0).
///
/// # Errors
///
/// `Type` for a non-IPv4 message, Source Quench, or an unknown ICMP type;
/// `Code` for an undefined code or mismatched Next-Hop MTU; `Length` when
/// `data` is not valid for the message or `out` cannot hold the message.
/// Nothing is written on error.
pub fn encode_v4(message: Message, data: &[u8], out: &mut [u8]) -> Result<usize, Error> {
    let (family, kind, code) = kind_and_code(message);
    match family {
        Family::V4 => {}
        Family::V6 => return Err(Error::Type),
    }
    check_sent_code(family, kind, code)?;
    check_next_hop_mtu(message)?;
    let header_len = sent_length(message)?;
    if !valid_v4_data(message, data) {
        return Err(Error::Length);
    }
    if out.len() < header_len {
        return Err(Error::Length);
    }
    if data.len() > out.len() - header_len {
        return Err(Error::Length);
    }
    let total = header_len + data.len();
    let header = Header {
        checksum: 0,
        message,
    };
    let written = write(&header, &mut out[..total])?;
    out[written..total].copy_from_slice(data);
    let _ = seal4(&mut out[..total]);
    Ok(total)
}

/// Encodes one whole `ICMPv6` message from `source` to `destination` into
/// `out` and gives its length: the header from [`write`](fn@write), `data`
/// after it, and the checksum over the pseudo-header and message via
/// [`seal6`]
/// (RFC 4443 section 2.3).
///
/// # Errors
///
/// `Type` for a non-IPv6 message or a known type wrapped as unknown;
/// `Code` for an undefined code; `Length` when `out` cannot hold the
/// message. Nothing is written on error.
pub fn encode_v6(
    source: u128,
    destination: u128,
    message: Message,
    data: &[u8],
    out: &mut [u8],
) -> Result<usize, Error> {
    let (family, kind, code) = kind_and_code(message);
    match family {
        Family::V6 => {}
        Family::V4 => return Err(Error::Type),
    }
    check_sent_code(family, kind, code)?;
    let header_len = sent_length(message)?;
    if out.len() < header_len {
        return Err(Error::Length);
    }
    if data.len() > out.len() - header_len {
        return Err(Error::Length);
    }
    let total = header_len + data.len();
    let header = Header {
        checksum: 0,
        message,
    };
    let written = write(&header, &mut out[..total])?;
    out[written..total].copy_from_slice(data);
    let _ = seal6(source, destination, &mut out[..total]);
    Ok(total)
}

/// The emitter of a header `Header::emitter` wrote.
pub struct PutHeader {
    bytes: [u8; 20],
    length: usize,
    at: usize,
}

impl Emit for PutHeader {
    fn emit(&mut self, out: &mut [u8]) -> (usize, bool) {
        let count = self.length.saturating_sub(self.at).min(out.len());
        let end = self.at.saturating_add(count);
        if let (Some(from), Some(to)) = (self.bytes.get(self.at..end), out.get_mut(..count)) {
            to.copy_from_slice(from);
        }
        self.at = end;
        (count, end == self.length)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::drive::emit_in;
    use std::vec::Vec;

    fn messages() -> Vec<(Family, Message)> {
        let mut messages = Vec::new();
        for (identifier, sequence) in [(0, 0), (37, 456), (u16::MAX, u16::MAX)] {
            let echo = Echo {
                identifier,
                sequence,
            };
            for message in [
                Message::V4EchoReply(echo),
                Message::V4EchoRequest { code: 0, echo },
                Message::V4InformationRequest(echo),
                Message::V4InformationReply(echo),
            ] {
                messages.push((Family::V4, message));
            }
            for message in [
                Message::V6EchoRequest { code: 0, echo },
                Message::V6EchoReply(echo),
            ] {
                messages.push((Family::V6, message));
            }
            for (originate, receive, transmit) in
                [(0, 0, 0), (123, 456, 789), (u32::MAX, 0x80000000, u32::MAX)]
            {
                let timestamp = Timestamp {
                    echo,
                    originate,
                    receive,
                    transmit,
                };
                messages.push((Family::V4, Message::V4TimestampRequest(timestamp)));
                messages.push((Family::V4, Message::V4TimestampReply(timestamp)));
            }
        }
        for code in 0..=15 {
            let next_hop_mtu = if code == 4 {
                NextHopMtu::Mtu(1280)
            } else {
                NextHopMtu::Unused
            };
            messages.push((
                Family::V4,
                Message::V4DestinationUnreachable { code, next_hop_mtu },
            ));
        }
        for code in 0..=6 {
            messages.push((Family::V6, Message::V6DestinationUnreachable { code }));
        }
        for code in 0..=3 {
            for gateway in [[0; 4], [192, 0, 2, 1], [255; 4]] {
                messages.push((Family::V4, Message::V4Redirect { code, gateway }));
            }
        }
        for code in 0..=1 {
            messages.push((Family::V4, Message::V4TimeExceeded { code }));
            messages.push((Family::V6, Message::V6TimeExceeded { code }));
        }
        for pointer in [0, 20, 255] {
            for code in 0..=1 {
                messages.push((Family::V4, Message::V4ParameterProblem { code, pointer }));
            }
        }
        for kind in [0, 5, 127, 130, 200, 255] {
            for code in [0, 9, 255] {
                messages.push((Family::V6, Message::V6Unknown { kind, code }));
            }
        }
        for value in [0, 1280, u32::MAX] {
            messages.push((Family::V6, Message::V6PacketTooBig { mtu: value }));
            for code in 0..=3 {
                messages.push((
                    Family::V6,
                    Message::V6ParameterProblem {
                        code,
                        pointer: value,
                    },
                ));
            }
        }
        messages
    }

    #[test]
    fn messages_read_back_and_leave_their_data() -> Result<(), Error> {
        for (family, message) in messages() {
            let header = Header {
                checksum: 0x7654,
                message,
            };
            let bytes = emit_in(header.emitter()?, 1);
            assert_eq!(read(family, &bytes), Ok(header));
            for cut in 0..bytes.len() {
                assert!(read(family, &bytes[..cut]).is_err(), "{message:?} {cut}");
            }
            let mut joined = bytes.clone();
            joined.extend([7; 5]);
            assert_eq!(read(family, &joined), Ok(header));
            // `write` writes what the emitter emits, over any octets.
            let mut out = [0xa5u8; 24];
            assert_eq!(write(&header, &mut out), Ok(bytes.len()));
            assert_eq!(&out[..bytes.len()], &bytes[..]);
            assert_eq!(
                write(&header, &mut out[..bytes.len() - 1]),
                Err(Error::Length)
            );
        }
        Ok(())
    }

    #[test]
    fn codes_are_checked_and_unused_octets_are_ignored() -> Result<(), Error> {
        for (family, message) in messages() {
            let header = Header {
                checksum: 0,
                message,
            };
            let bytes = emit_in(header.emitter()?, 7);
            let kind = bytes[0];
            for code in 0..=u8::MAX {
                let mut changed = bytes.clone();
                changed[1] = code;
                let read = read(family, &changed);
                assert!(read.is_ok() == check_received_code(family, kind, code).is_ok());
            }
        }
        for (family, kind, code) in [(Family::V4, 3, 16), (Family::V4, 12, 2), (Family::V6, 4, 4)] {
            let mut bytes = [0; 8];
            bytes[0] = kind;
            bytes[1] = code;
            assert!(read(family, &bytes).is_ok());
            assert!(check_sent_code(family, kind, code) == Err(Error::Code));
        }
        let quench = [4, 0, 0, 0, 0, 0, 0, 0];
        assert_eq!(
            read(Family::V4, &quench).map(|h| h.message),
            Ok(Message::V4SourceQuench)
        );
        let quench = Header {
            checksum: 0,
            message: Message::V4SourceQuench,
        };
        assert!(quench.emitter().err() == Some(Error::Type));
        for (family, message) in [
            (Family::V4, Message::V4Unknown { kind: 0, code: 0 }),
            (Family::V4, Message::V4Unknown { kind: 1, code: 0 }),
            (Family::V6, Message::V6Unknown { kind: 1, code: 0 }),
            (Family::V6, Message::V6Unknown { kind: 129, code: 0 }),
        ] {
            let header = Header {
                checksum: 0,
                message,
            };
            assert!(header.emitter().err() == Some(Error::Type), "{family:?}");
        }
        for (family, kind) in [
            (Family::V4, 1),
            (Family::V4, 128),
            (Family::V6, 0),
            (Family::V6, 200),
        ] {
            let bytes = [kind, 7, 0x12, 0x34, 9, 9];
            let unknown = match family {
                Family::V4 => Message::V4Unknown { kind, code: 7 },
                Family::V6 => Message::V6Unknown { kind, code: 7 },
            };
            let header = Header {
                checksum: 0x1234,
                message: unknown,
            };
            assert_eq!(read(family, &bytes), Ok(header));
            assert_eq!(read(family, &bytes[..3]), Err(Error::Cut));
        }
        for (code, next_hop_mtu) in [(4, NextHopMtu::Unused), (3, NextHopMtu::Mtu(1280))] {
            let header = Header {
                checksum: 0,
                message: Message::V4DestinationUnreachable { code, next_hop_mtu },
            };
            assert!(header.emitter().err() == Some(Error::Code));
        }
        let header = Header {
            checksum: 0,
            message: Message::V4TimeExceeded { code: 0 },
        };
        let mut bytes = emit_in(header.emitter()?, 1);
        for byte in &mut bytes[4..8] {
            *byte = 255;
        }
        assert_eq!(read(Family::V4, &bytes), Ok(header));
        Ok(())
    }

    /// The ones' complement sum of `bytes`, as RFC 1071 section 4.1 adds it.
    fn ones(bytes: &[u8]) -> u16 {
        let mut sum = 0u32;
        for pair in bytes.chunks(2) {
            let word = u32::from(pair[0]) << 8 | u32::from(*pair.get(1).unwrap_or(&0));
            sum += word;
            sum = (sum & 0xffff) + (sum >> 16);
        }
        sum as u16
    }

    #[test]
    fn checksums_are_sealed_and_check() {
        let mut echo = [8, 0, 0xff, 0xff, 0x12, 0x34, 0, 1, b'h', b'i', b'!'];
        assert!(seal4(&mut echo));
        assert_eq!(internet(&echo), 0);
        assert_eq!(ones(&echo), 0xffff);
        assert!(!seal4(&mut echo[..3]));
        let (source, destination) = (
            0xfe80_0000_0000_0000_0000_0000_0000_0002u128,
            0xff02_0000_0000_0000_0000_0000_0000_0001u128,
        );
        let mut echo6 = [128, 0, 0xab, 0xcd, 0x12, 0x34, 0, 1, b'h', b'i', b'!'];
        assert!(seal6(source, destination, &mut echo6));
        assert_eq!(checksum6(source, destination, &echo6), 0);
        // The pseudo-header of RFC 8200 section 8.1, summed as octets.
        let mut whole = Vec::new();
        whole.extend_from_slice(&source.to_be_bytes());
        whole.extend_from_slice(&destination.to_be_bytes());
        whole.extend_from_slice(&(echo6.len() as u32).to_be_bytes());
        whole.extend_from_slice(&[0, 0, 0, 58]);
        whole.extend_from_slice(&echo6);
        assert_eq!(internet(&whole), 0);
        echo6[9] ^= 1;
        assert_ne!(checksum6(source, destination, &echo6), 0);
    }

    #[test]
    fn whole_messages_carry_a_checksum_that_verifies() {
        let mut echo = [8, 0, 0, 0, 0x12, 0x34, 0, 1, b'h', b'i', b'!'];
        assert!(seal4(&mut echo));
        let expected = Header {
            checksum: be16(&echo, 2),
            message: Message::V4EchoRequest {
                code: 0,
                echo: Echo {
                    identifier: 0x1234,
                    sequence: 1,
                },
            },
        };
        assert_eq!(read_v4(&echo), Ok(expected));
        // Damaging payload data: the header reader alone still accepts it,
        // while `read_v4` refuses it with `Error::Checksum`.
        let mut damaged = echo;
        damaged[9] ^= 1;
        assert_eq!(read(Family::V4, &damaged), Ok(expected));
        assert_eq!(read_v4(&damaged), Err(Error::Checksum));
        assert_eq!(read_v4(&echo[..7]), Err(Error::Cut));
        let mut any_code = echo;
        any_code[1] = 1;
        assert!(seal4(&mut any_code));
        assert_eq!(
            read_v4(&any_code).map(|h| h.message),
            Ok(Message::V4EchoRequest {
                code: 1,
                echo: Echo {
                    identifier: 0x1234,
                    sequence: 1,
                },
            })
        );
        let mut bad_code = any_code;
        bad_code[0] = 0;
        assert!(seal4(&mut bad_code));
        assert_eq!(read_v4(&bad_code), Err(Error::Code));

        let (source, destination) = (
            0x2001_0db8_0000_0000_0000_0000_0000_0001u128,
            0x2001_0db8_0000_0000_0000_0000_0000_0002u128,
        );
        let mut echo6 = [128, 0, 0, 0, 0, 1, 0, 1, b'h', b'i'];
        assert!(seal6(source, destination, &mut echo6));
        let expected6 = Header {
            checksum: be16(&echo6, 2),
            message: Message::V6EchoRequest {
                code: 0,
                echo: Echo {
                    identifier: 1,
                    sequence: 1,
                },
            },
        };
        assert_eq!(read_v6(source, destination, &echo6), Ok(expected6));
        // Wrong pseudo-header address fails checksum verification.
        assert_eq!(
            read_v6(source, destination ^ 1, &echo6),
            Err(Error::Checksum)
        );
        let mut damaged6 = echo6;
        damaged6[8] ^= 1;
        assert_eq!(read(Family::V6, &damaged6), Ok(expected6));
        assert_eq!(
            read_v6(source, destination, &damaged6),
            Err(Error::Checksum)
        );
        assert_eq!(read_v6(source, destination, &echo6[..7]), Err(Error::Cut));
    }

    /// Every type and code: a receiver refuses a code other than 0 only in
    /// the types whose format has code 0, Echo Request left out.
    #[test]
    fn an_echo_request_is_read_with_any_code_and_sent_with_code_0() {
        let (source, destination) = (3u128, 2u128);
        for kind in 0..=255u8 {
            for code in 0..=255u8 {
                let mut m = [0u8; 20];
                m[..2].copy_from_slice(&[kind, code]);
                assert!(seal4(&mut m));
                let refused = matches!(kind, 0 | 4 | 13 | 14 | 15 | 16) && code != 0;
                let len = if matches!(kind, 15 | 16) { 8 } else { 20 };
                assert_eq!(read_v4(&m[..len]) == Err(Error::Code), refused);
                if let Ok(Header {
                    message: Message::V4EchoRequest { code: read, .. },
                    ..
                }) = read_v4(&m[..len])
                {
                    assert_eq!(read, code);
                }
                m[2..4].fill(0);
                assert!(seal6(source, destination, &mut m));
                let refused = kind == 129 && code != 0;
                assert_eq!(
                    read_v6(source, destination, &m) == Err(Error::Code),
                    refused
                );
                if let Ok(Header {
                    message: Message::V6EchoRequest { code: read, .. },
                    ..
                }) = read_v6(source, destination, &m)
                {
                    assert_eq!(read, code);
                }
            }
        }
        let echo = Echo {
            identifier: 1,
            sequence: 1,
        };
        let mut out = [0u8; 16];
        for code in 0..=255u8 {
            let sent = if code == 0 { Ok(10) } else { Err(Error::Code) };
            let request = Message::V4EchoRequest { code, echo };
            assert_eq!(encode_v4(request, b"hi", &mut out), sent);
            let request = Message::V6EchoRequest { code, echo };
            assert_eq!(
                encode_v6(source, destination, request, b"hi", &mut out),
                sent
            );
        }
    }

    #[test]
    fn whole_message_encoders_validate_and_seal() -> Result<(), Error> {
        let mut out = [0xa5u8; 64];
        let echo = Message::V4EchoRequest {
            code: 0,
            echo: Echo {
                identifier: 7,
                sequence: 9,
            },
        };
        let len = encode_v4(echo, b"hello", &mut out)?;
        assert_eq!(len, 13);
        let decoded = read_v4(&out[..len])?;
        assert_eq!(decoded.message, echo);
        assert_eq!(&out[8..len], b"hello");

        // Fixed-length messages refuse trailing data without touching `out`.
        let mut untouched = [0x5au8; 32];
        let info = Message::V4InformationRequest(Echo {
            identifier: 1,
            sequence: 2,
        });
        assert_eq!(encode_v4(info, b"x", &mut untouched), Err(Error::Length));
        assert_eq!(untouched, [0x5au8; 32]);
        assert_eq!(encode_v4(info, &[], &mut out)?, 8);
        assert_eq!(read_v4(&out[..8])?.message, info);

        // Error messages require a valid IPv4 header quote.
        let valid_quote = [
            0x45, 0, 0, 20, 0, 1, 0, 0, 64, 17, 0, 0, 192, 0, 2, 1, 192, 0, 2, 2,
        ];
        assert!(valid_v4_quote(&valid_quote));
        assert!(!valid_v4_quote(&valid_quote[..19]));
        let unreach = Message::V4DestinationUnreachable {
            code: 3,
            next_hop_mtu: NextHopMtu::Unused,
        };
        assert_eq!(
            encode_v4(unreach, &valid_quote[..19], &mut untouched),
            Err(Error::Length)
        );
        let ulen = encode_v4(unreach, &valid_quote, &mut out)?;
        assert_eq!(ulen, 28);
        assert_eq!(read_v4(&out[..ulen])?.message, unreach);

        // RFC 1812 5.2.2 router exception: IHL=4 with valid 16-octet checksum.
        let mut bad_ihl = [0x44, 0, 0, 16, 0, 1, 0, 0, 64, 17, 0, 0, 192, 0, 2, 1];
        let csum = internet(&bad_ihl);
        put16(&mut bad_ihl, 10, csum);
        assert!(reportable_v4_bad_ihl(&bad_ihl));
        let pp_ok = Message::V4ParameterProblem {
            code: 0,
            pointer: 0,
        };
        let pplen = encode_v4(pp_ok, &bad_ihl, &mut out)?;
        assert_eq!(pplen, 24);
        assert_eq!(read_v4(&out[..pplen])?.message, pp_ok);
        // Non-zero pointer or damaged checksum is rejected.
        let pp_bad = Message::V4ParameterProblem {
            code: 0,
            pointer: 1,
        };
        assert_eq!(
            encode_v4(pp_bad, &bad_ihl, &mut untouched),
            Err(Error::Length)
        );
        bad_ihl[15] ^= 1;
        assert!(!reportable_v4_bad_ihl(&bad_ihl));
        assert_eq!(
            encode_v4(pp_ok, &bad_ihl, &mut untouched),
            Err(Error::Length)
        );

        // Source Quench and unknown v4 types are refused.
        assert_eq!(
            encode_v4(Message::V4SourceQuench, &valid_quote, &mut untouched),
            Err(Error::Type)
        );
        assert_eq!(
            encode_v4(
                Message::V4Unknown { kind: 99, code: 0 },
                &[],
                &mut untouched
            ),
            Err(Error::Type)
        );

        // ICMPv6 encode and decode roundtrip.
        let (src, dst) = (
            0x2001_0db8_0000_0000_0000_0000_0000_0001u128,
            0x2001_0db8_0000_0000_0000_0000_0000_0002u128,
        );
        let echo6 = Message::V6EchoReply(Echo {
            identifier: 42,
            sequence: 7,
        });
        let len6 = encode_v6(src, dst, echo6, b"pong", &mut out)?;
        assert_eq!(len6, 12);
        assert_eq!(read_v6(src, dst, &out[..len6])?.message, echo6);
        assert_eq!(
            encode_v6(src, dst, echo, b"wrong family", &mut untouched),
            Err(Error::Type)
        );
        assert_eq!(
            encode_v6(
                src,
                dst,
                Message::V6DestinationUnreachable { code: 7 },
                &[],
                &mut untouched
            ),
            Err(Error::Code)
        );
        assert_eq!(
            encode_v6(
                src,
                dst,
                Message::V6Unknown { kind: 1, code: 0 },
                &[],
                &mut untouched
            ),
            Err(Error::Type)
        );
        Ok(())
    }
}
