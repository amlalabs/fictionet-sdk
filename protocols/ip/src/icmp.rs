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
use fictionet_core::{SM, Source, Time};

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
            kind: 0,
            code: 0,
            checksum: 0,
            word: 0,
            originate: 0,
            receive: 0,
            transmit: 0,
            have: 0,
            length: 8,
            done: false,
            out: None,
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
    kind: u8,
    code: u8,
    checksum: u16,
    word: u32,
    originate: u32,
    receive: u32,
    transmit: u32,
    have: u8,
    length: u8,
    done: bool,
    out: Option<Result<Fed<Header>, Error>>,
}
impl ReadHeader {
    fn advance_byte(&mut self, byte: u8) -> Result<(), Error> {
        self.header_byte(byte)?;
        self.finish_byte()
    }
    fn header_byte(&mut self, byte: u8) -> Result<(), Error> {
        match self.have {
            0 => {
                check_code(self.family, byte, 0)?;
                self.kind = byte;
                if self.family == Family::V4 && matches!(byte, 13 | 14) {
                    self.length = 20;
                }
            }
            1 => {
                check_code(self.family, self.kind, byte)?;
                self.code = byte;
            }
            2..=3 => self.checksum = (self.checksum << 8) | u16::from(byte),
            4..=7 => self.word = (self.word << 8) | u32::from(byte),
            8..=11 => self.originate = (self.originate << 8) | u32::from(byte),
            12..=15 => self.receive = (self.receive << 8) | u32::from(byte),
            16..=19 => self.transmit = (self.transmit << 8) | u32::from(byte),
            _ => return Err(Error::Length),
        }
        Ok(())
    }
    fn finish_byte(&mut self) -> Result<(), Error> {
        self.have = self.have.checked_add(1).ok_or(Error::Length)?;
        if self.have != self.length {
            return Ok(());
        }
        let echo = Echo {
            identifier: (self.word >> 16) as u16,
            sequence: self.word as u16,
        };
        let timestamp = Timestamp {
            echo,
            originate: self.originate,
            receive: self.receive,
            transmit: self.transmit,
        };
        let code = self.code;
        let message = match (self.family, self.kind) {
            (Family::V4, 0) => Message::V4EchoReply(echo),
            (Family::V4, 3) => Message::V4DestinationUnreachable { code },
            (Family::V4, 4) => Message::V4SourceQuench,
            (Family::V4, 5) => Message::V4Redirect {
                code,
                gateway: self.word.to_be_bytes(),
            },
            (Family::V4, 8) => Message::V4EchoRequest(echo),
            (Family::V4, 11) => Message::V4TimeExceeded { code },
            (Family::V4, 12) => Message::V4ParameterProblem {
                pointer: (self.word >> 24) as u8,
            },
            (Family::V4, 13) => Message::V4TimestampRequest(timestamp),
            (Family::V4, 14) => Message::V4TimestampReply(timestamp),
            (Family::V4, 15) => Message::V4InformationRequest(echo),
            (Family::V4, 16) => Message::V4InformationReply(echo),
            (Family::V6, 1) => Message::V6DestinationUnreachable { code },
            (Family::V6, 2) => Message::V6PacketTooBig { mtu: self.word },
            (Family::V6, 3) => Message::V6TimeExceeded { code },
            (Family::V6, 4) => Message::V6ParameterProblem {
                code,
                pointer: self.word,
            },
            (Family::V6, 128) => Message::V6EchoRequest(echo),
            (Family::V6, 129) => Message::V6EchoReply(echo),
            _ => return Err(Error::Type),
        };
        self.done = true;
        self.out = Some(Ok(Fed::Last(Header {
            checksum: self.checksum,
            message,
        })));
        Ok(())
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
                assert!(read.is_ok() == check_code(family, kind, code).is_ok());
            }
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
