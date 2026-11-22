//! Headers: IPv4 echo, destination unreachable, source quench, redirect,
//! time exceeded, parameter problem, timestamp and information messages
//! (RFC 792), and IPv6 echo, destination unreachable, packet too big,
//! time exceeded and parameter problem messages (RFC 4443).
//! Readers end at the header boundary. The checksum is carried unchanged:
//! the caller checks the entire ICMP message, including payload, and for
//! IPv6 the pseudo-header specified by RFC 4443 section 2.3. Unused fields
//! are ignored on receipt and emitted as zero.

use fictionet_codec::parse::Bytewise;
use fictionet_codec::view::{Name, Place, Value as ViewValue, View};

use fictionet_codec::{Emit, Fed, Parse};
use fictionet_codec::{SM, Source};
use fictionet_core::Time;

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
    V4EchoRequest(Echo),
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
    V6EchoRequest(Echo),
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
const HEADER_MAX: usize = 20;

impl Header {
    pub const fn parser(family: Family) -> ReadHeader {
        ReadHeader {
            family,
            bytes: [0; HEADER_MAX],
            have: 0,
            length: 8,
            done: false,
            out: None,
        }
    }

    /// The emitter of this header. The checksum is written as given: the
    /// caller computes it over the whole message.
    ///
    /// # Errors
    ///
    /// `Type` for a Source Quench, which is never sent (RFC 6633 3), an
    /// unknown ICMP type, or an unknown ICMPv6 type whose number is one
    /// RFC 4443 defines; `Code` for a code no RFC defines for the message,
    /// or a Next-Hop MTU given with a Destination Unreachable code other
    /// than 4 or left out of code 4.
    pub fn emitter(&self) -> Result<PutHeader, Error> {
        let (family, kind, code) = kind_and_code(self.message);
        check_sent_code(family, kind, code)?;
        let mut bytes = [0; HEADER_MAX];
        bytes[0] = kind;
        bytes[1] = code;
        bytes[2..4].copy_from_slice(&self.checksum.to_be_bytes());
        let length = put_fields(self.message, &mut bytes)?;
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
        Message::V4EchoRequest(_) => (Family::V4, 8, 0),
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
        Message::V6EchoRequest(_) => (Family::V6, 128, 0),
        Message::V6EchoReply(_) => (Family::V6, 129, 0),
        Message::V4Unknown { kind, code } => (Family::V4, kind, code),
        Message::V6Unknown { kind, code } => (Family::V6, kind, code),
    }
}

/// Writes the octets after the checksum and gives the header's length.
fn put_fields(message: Message, bytes: &mut [u8; HEADER_MAX]) -> Result<usize, Error> {
    match message {
        Message::V4EchoReply(echo)
        | Message::V4EchoRequest(echo)
        | Message::V4InformationRequest(echo)
        | Message::V4InformationReply(echo)
        | Message::V6EchoRequest(echo)
        | Message::V6EchoReply(echo) => {
            put_echo(bytes, echo);
            Ok(8)
        }
        Message::V4TimestampRequest(stamp) | Message::V4TimestampReply(stamp) => {
            put_echo(bytes, stamp.echo);
            bytes[8..12].copy_from_slice(&stamp.originate.to_be_bytes());
            bytes[12..16].copy_from_slice(&stamp.receive.to_be_bytes());
            bytes[16..20].copy_from_slice(&stamp.transmit.to_be_bytes());
            Ok(20)
        }
        Message::V4DestinationUnreachable { code, next_hop_mtu } => {
            put_next_hop_mtu(bytes, code, next_hop_mtu)?;
            Ok(8)
        }
        Message::V4Redirect { gateway, .. } => {
            bytes[4..8].copy_from_slice(&gateway);
            Ok(8)
        }
        Message::V4ParameterProblem { pointer, .. } => {
            bytes[4] = pointer;
            Ok(8)
        }
        Message::V6PacketTooBig { mtu: word }
        | Message::V6ParameterProblem { pointer: word, .. } => {
            bytes[4..8].copy_from_slice(&word.to_be_bytes());
            Ok(8)
        }
        Message::V4SourceQuench
        | Message::V4TimeExceeded { .. }
        | Message::V6DestinationUnreachable { .. }
        | Message::V6TimeExceeded { .. } => Ok(8),
        Message::V4Unknown { .. } => Err(Error::Type),
        Message::V6Unknown { kind, .. } => {
            if header_length(Family::V6, kind) == 4 {
                Ok(4)
            } else {
                Err(Error::Type)
            }
        }
    }
}

/// The identifier and sequence number of an echo or information message.
fn put_echo(bytes: &mut [u8; HEADER_MAX], echo: Echo) {
    bytes[4..6].copy_from_slice(&echo.identifier.to_be_bytes());
    bytes[6..8].copy_from_slice(&echo.sequence.to_be_bytes());
}

/// RFC 1191 4: the Next-Hop MTU of a Destination Unreachable with code 4.
fn put_next_hop_mtu(
    bytes: &mut [u8; HEADER_MAX],
    code: u8,
    next_hop_mtu: NextHopMtu,
) -> Result<(), Error> {
    match next_hop_mtu {
        NextHopMtu::Mtu(mtu) => {
            if code != 4 {
                return Err(Error::Code);
            }
            bytes[6..8].copy_from_slice(&mtu.to_be_bytes());
            Ok(())
        }
        NextHopMtu::Unused => {
            if code == 4 {
                return Err(Error::Code);
            }
            Ok(())
        }
    }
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

/// The codes a receiver reads. Echo, Timestamp, Information and Source
/// Quench messages have code 0 (RFC 792; RFC 4443 4.1, 4.2). The error
/// messages are read with any code: a code defined after RFC 792 or RFC
/// 4443 is passed up as received (RFC 1122 3.2.2.1, RFC 1812 5.2.7.1), and
/// the Packet Too Big code is ignored (RFC 4443 3.2).
fn check_received_code(family: Family, kind: u8, code: u8) -> Result<(), Error> {
    match (family, kind) {
        (Family::V4, 0 | 4 | 8 | 13 | 14 | 15 | 16) | (Family::V6, 128 | 129) => {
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

/// The ICMP header reader. It keeps the header's octets as they come,
/// checks the type at the first and the code at the second, and reads the
/// message from the kept octets once the header is whole.
pub struct ReadHeader {
    family: Family,
    bytes: [u8; HEADER_MAX],
    have: usize,
    length: usize,
    done: bool,
    out: Option<Result<Fed<Header>, Error>>,
}
impl ReadHeader {
    fn advance_byte(&mut self, byte: u8) -> Result<(), Error> {
        let Some(slot) = self.bytes.get_mut(self.have) else {
            return Err(Error::Length);
        };
        *slot = byte;
        self.header_byte(byte)?;
        self.finish_byte()
    }
    fn header_byte(&mut self, byte: u8) -> Result<(), Error> {
        if self.have == 0 {
            self.length = header_length(self.family, byte);
        } else if self.have == 1 {
            check_received_code(self.family, self.bytes[0], byte)?;
        }
        Ok(())
    }
    fn finish_byte(&mut self) -> Result<(), Error> {
        self.have = self.have.checked_add(1).ok_or(Error::Length)?;
        if self.have != self.length {
            return Ok(());
        }
        let message = read_message(self.family, &self.bytes);
        let checksum = u16::from_be_bytes([self.bytes[2], self.bytes[3]]);
        self.done = true;
        self.out = Some(Ok(Fed::Last(Header { checksum, message })));
        Ok(())
    }
}

/// The message a whole header's octets hold.
fn read_message(family: Family, b: &[u8; HEADER_MAX]) -> Message {
    let code = b[1];
    let echo = Echo {
        identifier: u16::from_be_bytes([b[4], b[5]]),
        sequence: u16::from_be_bytes([b[6], b[7]]),
    };
    let word = u32::from_be_bytes([b[4], b[5], b[6], b[7]]);
    let timestamp = Timestamp {
        echo,
        originate: u32::from_be_bytes([b[8], b[9], b[10], b[11]]),
        receive: u32::from_be_bytes([b[12], b[13], b[14], b[15]]),
        transmit: u32::from_be_bytes([b[16], b[17], b[18], b[19]]),
    };
    match (family, b[0]) {
        (Family::V4, 0) => Message::V4EchoReply(echo),
        (Family::V4, 3) => Message::V4DestinationUnreachable {
            code,
            next_hop_mtu: next_hop_mtu(code, echo.sequence),
        },
        (Family::V4, 4) => Message::V4SourceQuench,
        (Family::V4, 5) => Message::V4Redirect {
            code,
            gateway: [b[4], b[5], b[6], b[7]],
        },
        (Family::V4, 8) => Message::V4EchoRequest(echo),
        (Family::V4, 11) => Message::V4TimeExceeded { code },
        (Family::V4, 12) => Message::V4ParameterProblem {
            code,
            pointer: b[4],
        },
        (Family::V4, 13) => Message::V4TimestampRequest(timestamp),
        (Family::V4, 14) => Message::V4TimestampReply(timestamp),
        (Family::V4, 15) => Message::V4InformationRequest(echo),
        (Family::V4, 16) => Message::V4InformationReply(echo),
        (Family::V6, 1) => Message::V6DestinationUnreachable { code },
        (Family::V6, 2) => Message::V6PacketTooBig { mtu: word },
        (Family::V6, 3) => Message::V6TimeExceeded { code },
        (Family::V6, 4) => Message::V6ParameterProblem {
            code,
            pointer: word,
        },
        (Family::V6, 128) => Message::V6EchoRequest(echo),
        (Family::V6, 129) => Message::V6EchoReply(echo),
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

impl Bytewise for ReadHeader {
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
impl SM<u8> for ReadHeader {
    fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        fictionet_codec::parse::pull(self, now, inputs)
    }
}
impl Source<Result<Fed<Header>, Error>> for ReadHeader {
    fn next(&mut self) -> Option<Result<Fed<Header>, Error>> {
        self.out.take()
    }
}
impl Parse for ReadHeader {
    type Out = Header;
    type Error = Error;
    fn end(&mut self) -> Result<(), Error> {
        if self.done || self.have == 0 {
            Ok(())
        } else {
            Err(Error::Cut)
        }
    }
    fn reset(&mut self) {
        *self = Header::parser(self.family);
    }
    fn show<V: View>(&self, found: &Header, place: Place<'_>, view: &mut V) {
        view.open(Name::Is("icmp"), place.at);
        view.field(
            Name::Is("checksum"),
            place.at,
            ViewValue::Number(u128::from(found.checksum)),
        );
        match &found.message {
            Message::V4EchoReply(echo) => {
                view.open(Name::Is("V4EchoReply"), place.at);
                view.field(
                    Name::Is("identifier"),
                    place.at,
                    ViewValue::Number(u128::from(echo.identifier)),
                );
                view.field(
                    Name::Is("sequence"),
                    place.at,
                    ViewValue::Number(u128::from(echo.sequence)),
                );
                view.close();
            }
            Message::V4EchoRequest(echo) => {
                view.open(Name::Is("V4EchoRequest"), place.at);
                view.field(
                    Name::Is("identifier"),
                    place.at,
                    ViewValue::Number(u128::from(echo.identifier)),
                );
                view.field(
                    Name::Is("sequence"),
                    place.at,
                    ViewValue::Number(u128::from(echo.sequence)),
                );
                view.close();
            }
            Message::V4InformationRequest(echo) => {
                view.open(Name::Is("V4InformationRequest"), place.at);
                view.field(
                    Name::Is("identifier"),
                    place.at,
                    ViewValue::Number(u128::from(echo.identifier)),
                );
                view.field(
                    Name::Is("sequence"),
                    place.at,
                    ViewValue::Number(u128::from(echo.sequence)),
                );
                view.close();
            }
            Message::V4InformationReply(echo) => {
                view.open(Name::Is("V4InformationReply"), place.at);
                view.field(
                    Name::Is("identifier"),
                    place.at,
                    ViewValue::Number(u128::from(echo.identifier)),
                );
                view.field(
                    Name::Is("sequence"),
                    place.at,
                    ViewValue::Number(u128::from(echo.sequence)),
                );
                view.close();
            }
            Message::V6EchoRequest(echo) => {
                view.open(Name::Is("V6EchoRequest"), place.at);
                view.field(
                    Name::Is("identifier"),
                    place.at,
                    ViewValue::Number(u128::from(echo.identifier)),
                );
                view.field(
                    Name::Is("sequence"),
                    place.at,
                    ViewValue::Number(u128::from(echo.sequence)),
                );
                view.close();
            }
            Message::V6EchoReply(echo) => {
                view.open(Name::Is("V6EchoReply"), place.at);
                view.field(
                    Name::Is("identifier"),
                    place.at,
                    ViewValue::Number(u128::from(echo.identifier)),
                );
                view.field(
                    Name::Is("sequence"),
                    place.at,
                    ViewValue::Number(u128::from(echo.sequence)),
                );
                view.close();
            }
            Message::V4TimestampRequest(stamp) => {
                view.open(Name::Is("V4TimestampRequest"), place.at);
                view.field(
                    Name::Is("identifier"),
                    place.at,
                    ViewValue::Number(u128::from(stamp.echo.identifier)),
                );
                view.field(
                    Name::Is("sequence"),
                    place.at,
                    ViewValue::Number(u128::from(stamp.echo.sequence)),
                );
                view.field(
                    Name::Is("originate"),
                    place.at,
                    ViewValue::Number(u128::from(stamp.originate)),
                );
                view.field(
                    Name::Is("receive"),
                    place.at,
                    ViewValue::Number(u128::from(stamp.receive)),
                );
                view.field(
                    Name::Is("transmit"),
                    place.at,
                    ViewValue::Number(u128::from(stamp.transmit)),
                );
                view.close();
            }
            Message::V4TimestampReply(stamp) => {
                view.open(Name::Is("V4TimestampReply"), place.at);
                view.field(
                    Name::Is("identifier"),
                    place.at,
                    ViewValue::Number(u128::from(stamp.echo.identifier)),
                );
                view.field(
                    Name::Is("sequence"),
                    place.at,
                    ViewValue::Number(u128::from(stamp.echo.sequence)),
                );
                view.field(
                    Name::Is("originate"),
                    place.at,
                    ViewValue::Number(u128::from(stamp.originate)),
                );
                view.field(
                    Name::Is("receive"),
                    place.at,
                    ViewValue::Number(u128::from(stamp.receive)),
                );
                view.field(
                    Name::Is("transmit"),
                    place.at,
                    ViewValue::Number(u128::from(stamp.transmit)),
                );
                view.close();
            }
            Message::V4DestinationUnreachable { code, next_hop_mtu } => {
                view.open(Name::Is("V4DestinationUnreachable"), place.at);
                view.field(
                    Name::Is("code"),
                    place.at,
                    ViewValue::Number(u128::from(*code)),
                );
                let mtu = *next_hop_mtu;
                if let NextHopMtu::Mtu(mtu) = mtu {
                    view.field(
                        Name::Is("next_hop_mtu"),
                        place.at,
                        ViewValue::Number(u128::from(mtu)),
                    );
                }
                view.close();
            }
            Message::V4TimeExceeded { code } => {
                view.open(Name::Is("V4TimeExceeded"), place.at);
                view.field(
                    Name::Is("code"),
                    place.at,
                    ViewValue::Number(u128::from(*code)),
                );
                view.close();
            }
            Message::V6DestinationUnreachable { code } => {
                view.open(Name::Is("V6DestinationUnreachable"), place.at);
                view.field(
                    Name::Is("code"),
                    place.at,
                    ViewValue::Number(u128::from(*code)),
                );
                view.close();
            }
            Message::V6TimeExceeded { code } => {
                view.open(Name::Is("V6TimeExceeded"), place.at);
                view.field(
                    Name::Is("code"),
                    place.at,
                    ViewValue::Number(u128::from(*code)),
                );
                view.close();
            }
            Message::V4SourceQuench => {
                view.field(
                    Name::Is("source_quench"),
                    place.at,
                    ViewValue::Word("source_quench"),
                );
            }
            Message::V4Redirect { code, gateway } => {
                view.open(Name::Is("redirect"), place.at);
                view.field(
                    Name::Is("code"),
                    place.at,
                    ViewValue::Number(u128::from(*code)),
                );
                view.field(Name::Is("gateway"), place.at, ViewValue::Bytes(gateway));
                view.close();
            }
            Message::V4ParameterProblem { code, pointer } => {
                view.open(Name::Is("parameter_problem"), place.at);
                view.field(
                    Name::Is("code"),
                    place.at,
                    ViewValue::Number(u128::from(*code)),
                );
                view.field(
                    Name::Is("pointer"),
                    place.at,
                    ViewValue::Number(u128::from(*pointer)),
                );
                view.close();
            }
            Message::V6PacketTooBig { mtu } => {
                view.open(Name::Is("packet_too_big"), place.at);
                view.field(
                    Name::Is("mtu"),
                    place.at,
                    ViewValue::Number(u128::from(*mtu)),
                );
                view.close();
            }
            Message::V4Unknown { kind, code } | Message::V6Unknown { kind, code } => {
                view.open(Name::Is("unknown"), place.at);
                view.field(
                    Name::Is("type"),
                    place.at,
                    ViewValue::Number(u128::from(*kind)),
                );
                view.field(
                    Name::Is("code"),
                    place.at,
                    ViewValue::Number(u128::from(*code)),
                );
                view.close();
            }
            Message::V6ParameterProblem { code, pointer } => {
                view.open(Name::Is("parameter_problem"), place.at);
                view.field(
                    Name::Is("code"),
                    place.at,
                    ViewValue::Number(u128::from(*code)),
                );
                view.field(
                    Name::Is("pointer"),
                    place.at,
                    ViewValue::Number(u128::from(*pointer)),
                );
                view.close();
            }
        }
        view.close();
    }
}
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
    use crate::drive::{emit_in, same_however_cut};
    use fictionet_core::Piece;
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
                Message::V4EchoRequest(echo),
                Message::V4InformationRequest(echo),
                Message::V4InformationReply(echo),
            ] {
                messages.push((Family::V4, message));
            }
            for message in [Message::V6EchoRequest(echo), Message::V6EchoReply(echo)] {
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
    fn messages_preserve_fields_at_all_cuts_and_leave_payload() -> Result<(), Error> {
        for (family, message) in messages() {
            let header = Header {
                checksum: 0x7654,
                message,
            };
            let bytes = emit_in(header.emitter()?, 1);
            let mut tree = crate::drive::Tree::default();
            assert!(
                fictionet_codec::view::read(&mut Header::parser(family), &bytes, 0, &mut tree)?
                    == bytes.len()
            );
            tree.closed();
            assert!(
                same_however_cut(|| Header::parser(family), &bytes)?
                    .into_iter()
                    .all(|fed| fed.found() == header)
            );
            for cut in 1..bytes.len() {
                let mut parser = Header::parser(family);
                parser.step(
                    Time(0),
                    &mut Piece::new(bytes.get(..cut).ok_or(Error::Length)?),
                );
                assert!(parser.end().is_err());
            }
            let mut joined = bytes;
            joined.extend([7; 5]);
            let mut piece = Piece::new(joined);
            let mut parser = Header::parser(family);
            parser.step(Time(0), &mut piece);
            assert!(piece.len() == 5);
            assert!(parser.next().is_some());
            assert!(parser.step(Time(0), &mut piece).is_none());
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
            let kind = *bytes.first().ok_or(Error::Length)?;
            for code in 0..=u8::MAX {
                let mut changed = bytes.clone();
                *changed.get_mut(1).ok_or(Error::Length)? = code;
                let read = same_however_cut(|| Header::parser(family), &changed);
                assert!(read.is_ok() == check_received_code(family, kind, code).is_ok());
            }
        }
        for (family, kind, code) in [(Family::V4, 3, 16), (Family::V4, 12, 2), (Family::V6, 4, 4)] {
            let mut bytes = [0; 8];
            bytes[0] = kind;
            bytes[1] = code;
            assert!(same_however_cut(|| Header::parser(family), &bytes).is_ok());
            assert!(check_sent_code(family, kind, code) == Err(Error::Code));
        }
        let quench = [4, 0, 0, 0, 0, 0, 0, 0];
        assert!(
            same_however_cut(|| Header::parser(Family::V4), &quench)?
                .into_iter()
                .all(|fed| fed.found().message == Message::V4SourceQuench)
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
            let mut piece = Piece::new(bytes.to_vec());
            let mut parser = Header::parser(family);
            parser.step(Time(0), &mut piece);
            assert!(piece.len() == 2);
            let unknown = match family {
                Family::V4 => Message::V4Unknown { kind, code: 7 },
                Family::V6 => Message::V6Unknown { kind, code: 7 },
            };
            let header = Header {
                checksum: 0x1234,
                message: unknown,
            };
            assert!(parser.next() == Some(Ok(Fed::Last(header))));
            let mut short = Header::parser(family);
            short.step(
                Time(0),
                &mut Piece::new(bytes.get(..3).ok_or(Error::Length)?),
            );
            assert!(short.end() == Err(Error::Cut));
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
        for byte in bytes.get_mut(4..8).ok_or(Error::Length)? {
            *byte = 255;
        }
        assert!(
            same_however_cut(|| Header::parser(Family::V4), &bytes)?
                .into_iter()
                .all(|fed| fed.found() == header)
        );
        Ok(())
    }
}
