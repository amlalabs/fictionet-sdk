//! Headers: IPv4 echo, destination unreachable, source quench, redirect,
//! time exceeded, parameter problem, timestamp and information messages
//! (RFC 792), and IPv6 echo, destination unreachable, packet too big,
//! time exceeded and parameter problem messages (RFC 4443).
//! Readers end at the header boundary. The checksum is carried unchanged:
//! the caller checks the entire ICMP message, including payload, and for
//! IPv6 the pseudo-header specified by RFC 4443 section 2.3. Unused fields
//! are ignored on receipt and emitted as zero.

use fictionet_codec::view::{Name, Place, Value as ViewValue, View};

use fictionet_codec::{Emit, Fed, Parse};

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

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Message {
    V4EchoReply(Echo),
    V4DestinationUnreachable { code: u8 },
    V4SourceQuench,
    V4Redirect { code: u8, gateway: [u8; 4] },
    V4EchoRequest(Echo),
    V4TimeExceeded { code: u8 },
    V4ParameterProblem { pointer: u8 },
    V4TimestampRequest(Timestamp),
    V4TimestampReply(Timestamp),
    V4InformationRequest(Echo),
    V4InformationReply(Echo),
    V6DestinationUnreachable { code: u8 },
    V6PacketTooBig { mtu: u32 },
    V6TimeExceeded { code: u8 },
    V6ParameterProblem { code: u8, pointer: u32 },
    V6EchoRequest(Echo),
    V6EchoReply(Echo),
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

impl Header {
    pub const fn parser(family: Family) -> ReadHeader {
        ReadHeader {
            family,
            bytes: [0; 20],
            have: 0,
            length: 8,
            done: false,
        }
    }

    pub fn emitter(&self) -> Result<PutHeader, Error> {
        let mut bytes = [0; 20];
        let mut echo = None;
        let mut timestamp = None;
        let (family, kind, code) = match self.message {
            Message::V4EchoReply(value) => {
                echo = Some(value);
                (Family::V4, 0, 0)
            }
            Message::V4DestinationUnreachable { code } => (Family::V4, 3, code),
            Message::V4SourceQuench => (Family::V4, 4, 0),
            Message::V4Redirect { code, gateway } => {
                bytes[4..8].copy_from_slice(&gateway);
                (Family::V4, 5, code)
            }
            Message::V4EchoRequest(value) => {
                echo = Some(value);
                (Family::V4, 8, 0)
            }
            Message::V4TimeExceeded { code } => (Family::V4, 11, code),
            Message::V4ParameterProblem { pointer } => {
                bytes[4] = pointer;
                (Family::V4, 12, 0)
            }
            Message::V4TimestampRequest(value) => {
                timestamp = Some(value);
                (Family::V4, 13, 0)
            }
            Message::V4TimestampReply(value) => {
                timestamp = Some(value);
                (Family::V4, 14, 0)
            }
            Message::V4InformationRequest(value) => {
                echo = Some(value);
                (Family::V4, 15, 0)
            }
            Message::V4InformationReply(value) => {
                echo = Some(value);
                (Family::V4, 16, 0)
            }
            Message::V6DestinationUnreachable { code } => (Family::V6, 1, code),
            Message::V6PacketTooBig { mtu } => {
                bytes[4..8].copy_from_slice(&mtu.to_be_bytes());
                (Family::V6, 2, 0)
            }
            Message::V6TimeExceeded { code } => (Family::V6, 3, code),
            Message::V6ParameterProblem { code, pointer } => {
                bytes[4..8].copy_from_slice(&pointer.to_be_bytes());
                (Family::V6, 4, code)
            }
            Message::V6EchoRequest(value) => {
                echo = Some(value);
                (Family::V6, 128, 0)
            }
            Message::V6EchoReply(value) => {
                echo = Some(value);
                (Family::V6, 129, 0)
            }
        };
        check_code(family, kind, code)?;
        bytes[0] = kind;
        bytes[1] = code;
        bytes[2..4].copy_from_slice(&self.checksum.to_be_bytes());
        let length = if let Some(value) = timestamp {
            echo = Some(value.echo);
            bytes[8..12].copy_from_slice(&value.originate.to_be_bytes());
            bytes[12..16].copy_from_slice(&value.receive.to_be_bytes());
            bytes[16..20].copy_from_slice(&value.transmit.to_be_bytes());
            20
        } else {
            8
        };
        if let Some(value) = echo {
            bytes[4..6].copy_from_slice(&value.identifier.to_be_bytes());
            bytes[6..8].copy_from_slice(&value.sequence.to_be_bytes());
        }
        Ok(PutHeader {
            bytes,
            length,
            at: 0,
        })
    }
}

fn check_code(family: Family, kind: u8, code: u8) -> Result<(), Error> {
    let most = match (family, kind) {
        (Family::V4, 3) => 5,
        (Family::V4, 5) => 3,
        (Family::V4, 11) | (Family::V6, 3) => 1,
        (Family::V6, 1) => 6,
        (Family::V6, 4) => 2,
        // RFC 4443 section 3.2: the Packet Too Big code is ignored on receipt.
        (Family::V6, 2) => return Ok(()),
        (Family::V4, 0 | 4 | 8 | 12..=16) | (Family::V6, 128 | 129) => 0,
        _ => return Err(Error::Type),
    };
    if code <= most {
        Ok(())
    } else {
        Err(Error::Code)
    }
}

pub struct ReadHeader {
    family: Family,
    bytes: [u8; 20],
    have: usize,
    length: usize,
    done: bool,
}

impl Parse for ReadHeader {
    type Out<'a> = Header;
    type Error = Error;

    fn feed(&mut self, input: &[u8]) -> Result<(usize, Fed<Header>), Error> {
        if self.done {
            return Ok((0, Fed::Nothing));
        }
        let mut used = 0usize;
        for &byte in input {
            *self.bytes.get_mut(self.have).ok_or(Error::Length)? = byte;
            self.have = self.have.checked_add(1).ok_or(Error::Length)?;
            used = used.checked_add(1).ok_or(Error::Length)?;
            if self.have == 1 {
                check_code(self.family, byte, 0)?;
                if self.family == Family::V4 && matches!(byte, 13 | 14) {
                    self.length = 20;
                }
            }
            if self.have == 2 {
                check_code(self.family, self.bytes[0], byte)?;
            }
            if self.have != self.length {
                continue;
            }
            let b = &self.bytes;
            let echo = Echo {
                identifier: u16::from_be_bytes([b[4], b[5]]),
                sequence: u16::from_be_bytes([b[6], b[7]]),
            };
            let timestamp = Timestamp {
                echo,
                originate: u32::from_be_bytes([b[8], b[9], b[10], b[11]]),
                receive: u32::from_be_bytes([b[12], b[13], b[14], b[15]]),
                transmit: u32::from_be_bytes([b[16], b[17], b[18], b[19]]),
            };
            let message = match (self.family, b[0]) {
                (Family::V4, 0) => Message::V4EchoReply(echo),
                (Family::V4, 3) => Message::V4DestinationUnreachable { code: b[1] },
                (Family::V4, 4) => Message::V4SourceQuench,
                (Family::V4, 5) => Message::V4Redirect {
                    code: b[1],
                    gateway: [b[4], b[5], b[6], b[7]],
                },
                (Family::V4, 8) => Message::V4EchoRequest(echo),
                (Family::V4, 11) => Message::V4TimeExceeded { code: b[1] },
                (Family::V4, 12) => Message::V4ParameterProblem { pointer: b[4] },
                (Family::V4, 13) => Message::V4TimestampRequest(timestamp),
                (Family::V4, 14) => Message::V4TimestampReply(timestamp),
                (Family::V4, 15) => Message::V4InformationRequest(echo),
                (Family::V4, 16) => Message::V4InformationReply(echo),
                (Family::V6, 1) => Message::V6DestinationUnreachable { code: b[1] },
                (Family::V6, 2) => Message::V6PacketTooBig {
                    mtu: u32::from_be_bytes([b[4], b[5], b[6], b[7]]),
                },
                (Family::V6, 3) => Message::V6TimeExceeded { code: b[1] },
                (Family::V6, 4) => Message::V6ParameterProblem {
                    code: b[1],
                    pointer: u32::from_be_bytes([b[4], b[5], b[6], b[7]]),
                },
                (Family::V6, 128) => Message::V6EchoRequest(echo),
                (Family::V6, 129) => Message::V6EchoReply(echo),
                _ => return Err(Error::Type),
            };
            self.done = true;
            return Ok((
                used,
                Fed::Last(Header {
                    checksum: u16::from_be_bytes([b[2], b[3]]),
                    message,
                }),
            ));
        }
        Ok((used, Fed::Nothing))
    }

    fn end(&mut self) -> Result<Option<Header>, Error> {
        if self.done || self.have == 0 {
            Ok(None)
        } else {
            Err(Error::Cut)
        }
    }

    fn reset(&mut self) {
        *self = Header::parser(self.family);
    }

    fn show<V: View>(&self, found: &Self::Out<'_>, place: Place<'_>, view: &mut V) {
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
            Message::V4DestinationUnreachable { code } => {
                view.open(Name::Is("V4DestinationUnreachable"), place.at);
                view.field(
                    Name::Is("code"),
                    place.at,
                    ViewValue::Number(u128::from(*code)),
                );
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
            Message::V4ParameterProblem { pointer } => {
                view.open(Name::Is("parameter_problem"), place.at);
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
    use crate::drive::{Token, emit_in, same_however_cut};
    use crate::ip::checksum::{Checksum, checksum};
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
        messages.push((Family::V4, Message::V4SourceQuench));
        for code in 0..=5 {
            messages.push((Family::V4, Message::V4DestinationUnreachable { code }));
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
            messages.push((Family::V4, Message::V4ParameterProblem { pointer }));
        }
        for value in [0, 1280, u32::MAX] {
            messages.push((Family::V6, Message::V6PacketTooBig { mtu: value }));
            for code in 0..=2 {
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

    fn written(header: Header) -> Vec<u8> {
        let bytes = emit_in(header.emitter().expect("header"), 4096);
        for room in [1, 2, 7] {
            assert_eq!(emit_in(header.emitter().expect("header"), room), bytes);
        }
        bytes
    }

    #[test]
    fn icmp_headers_round_trip_in_every_room_and_at_every_input_cut() {
        for (family, message) in messages() {
            for checksum in [0, 0xa1b2, u16::MAX] {
                let header = Header { checksum, message };
                let bytes = written(header);
                assert_eq!(
                    Header::parser(family).feed(&bytes),
                    Ok((bytes.len(), Fed::Last(header)))
                );
                same_however_cut(
                    || Header::parser(family),
                    &bytes,
                    |_, _, out, _, tokens| {
                        tokens.push(Token::Mark(format!("{out:?}")));
                    },
                )
                .expect("all cuts");
                for cut in 1..bytes.len() {
                    let mut parser = Header::parser(family);
                    parser.feed(&bytes[..cut]).expect("prefix");
                    assert_eq!(parser.end(), Err(Error::Cut));
                }
                let mut packet = bytes.clone();
                packet.extend([1, 2, 3, 4, 5, 6, 7]);
                assert_eq!(
                    Header::parser(family).feed(&packet),
                    Ok((bytes.len(), Fed::Last(header)))
                );
            }
        }
    }

    #[test]
    fn icmp_headers_and_checksums_agree_with_etherparse() {
        let payload = [1, 2, 3, 4, 5, 6, 7];
        let source = [1; 16];
        let destination = [2; 16];
        for (family, message) in messages() {
            let mut header = Header {
                checksum: 0,
                message,
            };
            let bytes = written(header);
            let mut sum = Checksum::new();
            if family == Family::V6 {
                sum.add(&source);
                sum.add(&destination);
                sum.add(
                    &u32::try_from(bytes.len() + payload.len())
                        .expect("message length")
                        .to_be_bytes(),
                );
                sum.add(&[0, 0, 0, 58]);
            }
            sum.add(&bytes);
            sum.add(&payload);
            header.checksum = sum.finish();
            let bytes = written(header);
            let independent = match family {
                Family::V4 => {
                    let (other, rest) =
                        etherparse::Icmpv4Header::from_slice(&bytes).expect("independent header");
                    assert!(rest.is_empty());
                    assert_eq!(other.checksum, header.checksum);
                    match (&other.icmp_type, message) {
                        (
                            etherparse::Icmpv4Type::EchoRequest(got),
                            Message::V4EchoRequest(want),
                        )
                        | (etherparse::Icmpv4Type::EchoReply(got), Message::V4EchoReply(want)) => {
                            assert_eq!((got.id, got.seq), (want.identifier, want.sequence));
                        }
                        (
                            etherparse::Icmpv4Type::DestinationUnreachable(got),
                            Message::V4DestinationUnreachable { code },
                        ) => assert_eq!(got.code_u8(), code),
                        (
                            etherparse::Icmpv4Type::Redirect(got),
                            Message::V4Redirect { code, gateway },
                        ) => {
                            assert_eq!(got.code as u8, code);
                            assert_eq!(got.gateway_internet_address, gateway);
                        }
                        (
                            etherparse::Icmpv4Type::TimeExceeded(got),
                            Message::V4TimeExceeded { code },
                        ) => assert_eq!(got.code_u8(), code),
                        (
                            etherparse::Icmpv4Type::ParameterProblem(
                                etherparse::icmpv4::ParameterProblemHeader::PointerIndicatesError(
                                    got,
                                ),
                            ),
                            Message::V4ParameterProblem { pointer },
                        ) => assert_eq!(*got, pointer),
                        (
                            etherparse::Icmpv4Type::TimestampRequest(got),
                            Message::V4TimestampRequest(want),
                        )
                        | (
                            etherparse::Icmpv4Type::TimestampReply(got),
                            Message::V4TimestampReply(want),
                        ) => {
                            assert_eq!(
                                (got.id, got.seq),
                                (want.echo.identifier, want.echo.sequence)
                            );
                            assert_eq!(got.originate_timestamp, want.originate);
                            assert_eq!(got.receive_timestamp, want.receive);
                            assert_eq!(got.transmit_timestamp, want.transmit);
                        }
                        (
                            etherparse::Icmpv4Type::Unknown {
                                type_u8,
                                code_u8,
                                bytes5to8,
                            },
                            Message::V4SourceQuench,
                        ) => {
                            assert_eq!((*type_u8, *code_u8), (4, 0));
                            assert!(bytes5to8.iter().all(|b| *b == 0));
                        }
                        (
                            etherparse::Icmpv4Type::Unknown {
                                type_u8,
                                code_u8,
                                bytes5to8,
                            },
                            Message::V4InformationRequest(want) | Message::V4InformationReply(want),
                        ) => {
                            assert_eq!(
                                *type_u8,
                                if matches!(message, Message::V4InformationRequest(_)) {
                                    15
                                } else {
                                    16
                                }
                            );
                            assert_eq!(*code_u8, 0);
                            assert_eq!(
                                u16::from_be_bytes([bytes5to8[0], bytes5to8[1]]),
                                want.identifier
                            );
                            assert_eq!(
                                u16::from_be_bytes([bytes5to8[2], bytes5to8[3]]),
                                want.sequence
                            );
                        }
                        _ => panic!("the independent message has a different type"),
                    }
                    assert_eq!(other.icmp_type.calc_checksum(&payload), header.checksum);
                    other.to_bytes().to_vec()
                }
                Family::V6 => {
                    let (other, rest) =
                        etherparse::Icmpv6Header::from_slice(&bytes).expect("independent header");
                    assert!(rest.is_empty());
                    assert_eq!(other.checksum, header.checksum);
                    assert_eq!(other.icmp_type.type_u8(), bytes[0]);
                    assert_eq!(other.icmp_type.code_u8(), bytes[1]);
                    assert_eq!(
                        other
                            .icmp_type
                            .calc_checksum(source, destination, &payload)
                            .expect("checksum"),
                        header.checksum
                    );
                    other.to_bytes().to_vec()
                }
            };
            assert_eq!(
                Header::parser(family)
                    .feed(&independent)
                    .expect("independent encoding")
                    .1,
                Fed::Last(header)
            );
        }
    }

    #[test]
    fn icmp_unused_fields_are_zero_on_send_and_ignored_on_receipt() {
        for (family, message) in messages() {
            let header = Header {
                checksum: 12,
                message,
            };
            let mut bytes = written(header);
            let range = match message {
                Message::V4DestinationUnreachable { .. }
                | Message::V4SourceQuench
                | Message::V4TimeExceeded { .. }
                | Message::V6DestinationUnreachable { .. }
                | Message::V6TimeExceeded { .. } => 4..8,
                Message::V4ParameterProblem { .. } => 5..8,
                _ => continue,
            };
            assert!(bytes[range.clone()].iter().all(|b| *b == 0));
            bytes[range].fill(255);
            assert_eq!(
                Header::parser(family)
                    .feed(&bytes)
                    .expect("unused fields")
                    .1,
                Fed::Last(header)
            );
        }
        let header = Header {
            checksum: 7,
            message: Message::V6PacketTooBig { mtu: 1280 },
        };
        let mut bytes = written(header);
        assert_eq!(bytes[1], 0);
        for code in 0..=255 {
            bytes[1] = code;
            assert_eq!(
                Header::parser(Family::V6)
                    .feed(&bytes)
                    .expect("ignored code")
                    .1,
                Fed::Last(header)
            );
        }
    }

    #[test]
    fn icmp_codes_and_types_are_bounded_by_their_message_format() {
        for (family, message) in messages() {
            let bytes = written(Header {
                checksum: 0,
                message,
            });
            let most = match message {
                Message::V4DestinationUnreachable { .. } => 5,
                Message::V4Redirect { .. } => 3,
                Message::V4TimeExceeded { .. } | Message::V6TimeExceeded { .. } => 1,
                Message::V6DestinationUnreachable { .. } => 6,
                Message::V6ParameterProblem { .. } => 2,
                Message::V6PacketTooBig { .. } => continue,
                _ => 0,
            };
            for code in most + 1..=u8::MAX {
                let mut bad = bytes.clone();
                bad[1] = code;
                assert_eq!(Header::parser(family).feed(&bad).err(), Some(Error::Code));
            }
        }
        for message in [
            Message::V4DestinationUnreachable { code: 6 },
            Message::V4Redirect {
                code: 4,
                gateway: [0; 4],
            },
            Message::V4TimeExceeded { code: 2 },
            Message::V6DestinationUnreachable { code: 7 },
            Message::V6TimeExceeded { code: 2 },
            Message::V6ParameterProblem {
                code: 3,
                pointer: 0,
            },
        ] {
            assert!(
                Header {
                    checksum: 0,
                    message
                }
                .emitter()
                .is_err()
            );
        }
        for family in [Family::V4, Family::V6] {
            assert_eq!(Header::parser(family).feed(&[255]).err(), Some(Error::Type));
        }
    }

    #[test]
    fn icmp_checksum_covers_header_payload_and_ipv6_pseudo_header() {
        for payload in [&[][..], &[1][..], &[1, 2, 3, 4, 5, 6, 7][..]] {
            let mut bytes = written(Header {
                checksum: 0,
                message: Message::V4EchoRequest(Echo {
                    identifier: 12,
                    sequence: 34,
                }),
            });
            bytes.extend(payload);
            let value = checksum(&bytes);
            bytes[2..4].copy_from_slice(&value.to_be_bytes());
            assert_eq!(checksum(&bytes), 0);
            for at in 0..bytes.len() {
                let mut bad = bytes.clone();
                bad[at] ^= 1;
                assert_ne!(checksum(&bad), 0);
            }
            let mut pseudo = vec![1; 16];
            pseudo.extend([2; 16]);
            pseudo.extend(
                u32::try_from(bytes.len())
                    .expect("message length")
                    .to_be_bytes(),
            );
            pseudo.extend([0, 0, 0, 58]);
            bytes[0] = 128;
            bytes[2..4].fill(0);
            let mut sum = Checksum::new();
            sum.add(&pseudo);
            sum.add(&bytes);
            bytes[2..4].copy_from_slice(&sum.finish().to_be_bytes());
            pseudo.extend(bytes);
            assert_eq!(checksum(&pseudo), 0);
            for at in 0..pseudo.len() {
                let mut bad = pseudo.clone();
                bad[at] ^= 1;
                assert_ne!(checksum(&bad), 0);
            }
        }
    }
}
