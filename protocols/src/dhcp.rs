//! Messages: DHCPDISCOVER, DHCPOFFER, DHCPREQUEST, DHCPDECLINE, DHCPACK,
//! DHCPNAK, DHCPRELEASE and DHCPINFORM, after RFC 2131 and RFC 2132.
//! Option fragments follow RFC 3396. Options, including repetitions, remain
//! in wire order as a span. The file and server-name fields are preserved,
//! so a caller can interpret overloaded options in their specified order.
//! A message ends at its datagram boundary, supplied by `Parse::end`.

use fictionet_codec::view::{Name, Place, Value as ViewValue, View};

use fictionet_codec::emit::{PutArray, PutBytes};
use fictionet_codec::parse::{Seq, Span};
use fictionet_codec::{Fed, Parse, layout};

pub const SERVER_PORT: u16 = 67;
pub const CLIENT_PORT: u16 = 68;
pub const BOOTREQUEST: u8 = 1;
pub const BOOTREPLY: u8 = 2;
pub const MAGIC: [u8; 4] = [99, 130, 83, 99];
pub const MIN_MESSAGE: usize = 240;
pub const MAX_MESSAGE: usize = 65_507;
pub const PADDED_LEN: usize = 300;
pub const DISCOVER: u8 = 1;
pub const OFFER: u8 = 2;
pub const REQUEST: u8 = 3;
pub const DECLINE: u8 = 4;
pub const ACK: u8 = 5;
pub const NAK: u8 = 6;
pub const RELEASE: u8 = 7;
pub const INFORM: u8 = 8;

pub mod opt {
    pub const PAD: u8 = 0;
    pub const SUBNET_MASK: u8 = 1;
    pub const ROUTER: u8 = 3;
    pub const DNS: u8 = 6;
    pub const INTERFACE_MTU: u8 = 26;
    pub const REQUESTED_IP: u8 = 50;
    pub const LEASE_TIME: u8 = 51;
    pub const MESSAGE_TYPE: u8 = 53;
    pub const SERVER_ID: u8 = 54;
    pub const RENEWAL_TIME: u8 = 58;
    pub const REBINDING_TIME: u8 = 59;
    pub const END: u8 = 255;
}

layout! {
    /// One option fragment, excluding the single-octet Pad and End options.
    /// Its length counts only its value, and is derived by the emitter.
    /// Semantic option values are decoded after concatenating fragments.
    pub struct OptionFragment {
        code: u8 where (1..=254, else Flaw::Tag),
        value: bytes(u8),
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    Cut,
    Length,
    Magic,
    Operation,
    HardwareLength,
    OptionLength,
    MessageType,
    End,
    Padding,
    Span,
}

impl core::fmt::Display for Error {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "DHCP message: {self:?}")
    }
}

impl core::error::Error for Error {}

/// Fixed fields and the options, including End and any explicit padding.
/// Reserved flag bits are ignored on receipt and emitted as zero. Spans
/// count from the beginning of the message. Padding is supplied explicitly.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Message {
    pub op: u8,
    pub htype: u8,
    pub hlen: u8,
    pub hops: u8,
    pub xid: u32,
    pub secs: u16,
    pub broadcast: bool,
    pub ciaddr: [u8; 4],
    pub yiaddr: [u8; 4],
    pub siaddr: [u8; 4],
    pub giaddr: [u8; 4],
    pub chaddr: [u8; 16],
    pub sname: [u8; 64],
    pub file: [u8; 128],
    pub options: Span,
}

impl Message {
    pub const fn parser() -> ReadMessage {
        ReadMessage {
            fixed: [0; MIN_MESSAGE],
            have: 0,
            options: Options::new(),
            done: false,
        }
    }

    pub fn emitter<'a>(
        &self,
        backing: &'a [u8],
    ) -> Result<Seq<PutArray<MIN_MESSAGE>, PutBytes<'a>>, Error> {
        if !matches!(self.op, BOOTREQUEST | BOOTREPLY) {
            return Err(Error::Operation);
        }
        if usize::from(self.hlen) > self.chaddr.len() {
            return Err(Error::HardwareLength);
        }
        let options = self.options.of(backing).ok_or(Error::Span)?;
        if options.len() > MAX_MESSAGE - MIN_MESSAGE {
            return Err(Error::Length);
        }
        let mut check = Options::new();
        for &byte in options {
            check.push(byte)?;
        }
        check.end()?;
        let mut b = [0; MIN_MESSAGE];
        b[0] = self.op;
        b[1] = self.htype;
        b[2] = self.hlen;
        b[3] = self.hops;
        b[4..8].copy_from_slice(&self.xid.to_be_bytes());
        b[8..10].copy_from_slice(&self.secs.to_be_bytes());
        b[10] = u8::from(self.broadcast) << 7;
        b[12..16].copy_from_slice(&self.ciaddr);
        b[16..20].copy_from_slice(&self.yiaddr);
        b[20..24].copy_from_slice(&self.siaddr);
        b[24..28].copy_from_slice(&self.giaddr);
        b[28..44].copy_from_slice(&self.chaddr);
        b[44..108].copy_from_slice(&self.sname);
        b[108..236].copy_from_slice(&self.file);
        b[236..240].copy_from_slice(&MAGIC);
        Ok(Seq::new(PutArray::new(b), PutBytes::new(options)))
    }
}

/// Only framing state is retained for the option range. Long and unknown
/// values are neither copied nor interpreted as individual fragments.
struct Options {
    left: u8,
    length_next: bool,
    code: u8,
    ended: bool,
    type_length: u8,
}

impl Options {
    const fn new() -> Self {
        Self {
            left: 0,
            length_next: false,
            code: 0,
            ended: false,
            type_length: 0,
        }
    }

    fn push(&mut self, byte: u8) -> Result<(), Error> {
        if self.ended {
            return if byte == opt::PAD {
                Ok(())
            } else {
                Err(Error::Padding)
            };
        }
        if self.length_next {
            self.length_next = false;
            self.left = byte;
            if self.code == opt::MESSAGE_TYPE {
                self.type_length = self
                    .type_length
                    .checked_add(byte)
                    .ok_or(Error::MessageType)?;
                if self.type_length > 1 {
                    return Err(Error::MessageType);
                }
            }
        } else if self.left != 0 {
            self.left = self.left.checked_sub(1).ok_or(Error::OptionLength)?;
            if self.code == opt::MESSAGE_TYPE && !(DISCOVER..=INFORM).contains(&byte) {
                return Err(Error::MessageType);
            }
        } else {
            match byte {
                opt::PAD => {}
                opt::END => self.ended = true,
                _ => {
                    self.code = byte;
                    self.length_next = true;
                }
            }
        }
        Ok(())
    }

    fn end(&self) -> Result<(), Error> {
        if self.left != 0 || self.length_next {
            Err(Error::OptionLength)
        } else if !self.ended {
            Err(Error::End)
        } else if self.type_length != 1 {
            Err(Error::MessageType)
        } else {
            Ok(())
        }
    }
}

pub struct ReadMessage {
    fixed: [u8; MIN_MESSAGE],
    have: usize,
    options: Options,
    done: bool,
}

impl Parse for ReadMessage {
    type Out<'a> = Message;
    type Error = Error;

    fn feed(&mut self, input: &[u8]) -> Result<(usize, Fed<Message>), Error> {
        if self.done {
            return Ok((0, Fed::Nothing));
        }
        for &byte in input {
            if self.have >= MAX_MESSAGE {
                return Err(Error::Length);
            }
            if let Some(slot) = self.fixed.get_mut(self.have) {
                *slot = byte;
            } else {
                self.options.push(byte)?;
            }
            self.have = self.have.checked_add(1).ok_or(Error::Length)?;
            match self.have {
                1 if !matches!(byte, BOOTREQUEST | BOOTREPLY) => return Err(Error::Operation),
                3 if usize::from(byte) > 16 => return Err(Error::HardwareLength),
                237..=240 => {
                    let at = self.have.checked_sub(237).ok_or(Error::Length)?;
                    if MAGIC.get(at) != Some(&byte) {
                        return Err(Error::Magic);
                    }
                }
                _ => {}
            }
        }
        Ok((input.len(), Fed::Nothing))
    }

    fn end(&mut self) -> Result<Option<Message>, Error> {
        if self.done || self.have == 0 {
            return Ok(None);
        }
        if self.have < MIN_MESSAGE {
            return Err(Error::Cut);
        }
        self.options.end()?;
        let b = &self.fixed;
        let message = Message {
            op: b[0],
            htype: b[1],
            hlen: b[2],
            hops: b[3],
            xid: u32::from_be_bytes([b[4], b[5], b[6], b[7]]),
            secs: u16::from_be_bytes([b[8], b[9]]),
            broadcast: b[10] & 0x80 != 0,
            ciaddr: [b[12], b[13], b[14], b[15]],
            yiaddr: [b[16], b[17], b[18], b[19]],
            siaddr: [b[20], b[21], b[22], b[23]],
            giaddr: [b[24], b[25], b[26], b[27]],
            chaddr: b
                .get(28..44)
                .and_then(|s| s.try_into().ok())
                .ok_or(Error::Cut)?,
            sname: b
                .get(44..108)
                .and_then(|s| s.try_into().ok())
                .ok_or(Error::Cut)?,
            file: b
                .get(108..236)
                .and_then(|s| s.try_into().ok())
                .ok_or(Error::Cut)?,
            options: Span {
                start: MIN_MESSAGE,
                end: self.have,
            },
        };
        self.done = true;
        Ok(Some(message))
    }

    fn reset(&mut self) {
        *self = Message::parser();
    }

    fn show<V: View>(&self, found: &Self::Out<'_>, place: Place<'_>, view: &mut V) {
        view.open(Name::Is("dhcp"), place.at);
        view.field(
            Name::Is("op"),
            place.at,
            ViewValue::Number(u128::from(found.op)),
        );
        view.field(
            Name::Is("htype"),
            place.at,
            ViewValue::Number(u128::from(found.htype)),
        );
        view.field(
            Name::Is("hlen"),
            place.at,
            ViewValue::Number(u128::from(found.hlen)),
        );
        view.field(
            Name::Is("hops"),
            place.at,
            ViewValue::Number(u128::from(found.hops)),
        );
        view.field(
            Name::Is("xid"),
            place.at,
            ViewValue::Number(u128::from(found.xid)),
        );
        view.field(
            Name::Is("secs"),
            place.at,
            ViewValue::Number(u128::from(found.secs)),
        );
        view.field(
            Name::Is("broadcast"),
            place.at,
            ViewValue::Flag(found.broadcast),
        );
        view.field(
            Name::Is("ciaddr"),
            place.at,
            ViewValue::Bytes(&found.ciaddr),
        );
        view.field(
            Name::Is("yiaddr"),
            place.at,
            ViewValue::Bytes(&found.yiaddr),
        );
        view.field(
            Name::Is("siaddr"),
            place.at,
            ViewValue::Bytes(&found.siaddr),
        );
        view.field(
            Name::Is("giaddr"),
            place.at,
            ViewValue::Bytes(&found.giaddr),
        );
        view.field(
            Name::Is("chaddr"),
            place.at,
            ViewValue::Bytes(&found.chaddr),
        );
        view.field(Name::Is("sname"), place.at, ViewValue::Bytes(&found.sname));
        view.field(Name::Is("file"), place.at, ViewValue::Bytes(&found.file));
        let span = place.span(found.options);
        view.field(Name::Is("options"), span, place.bytes(span));
        view.close();
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::drive::{Token, emit_in, same_however_cut};
    use dhcproto::{Decodable, Decoder, Encodable};
    use fictionet_codec::layout::Layout;
    use std::vec::Vec;

    fn message(op: u8, end: usize) -> Message {
        Message {
            op,
            htype: 1,
            hlen: 6,
            hops: 2,
            xid: 0x19283746,
            secs: 13,
            broadcast: op == BOOTREQUEST,
            ciaddr: [192, 0, 2, 1],
            yiaddr: [192, 0, 2, 2],
            siaddr: [192, 0, 2, 3],
            giaddr: [192, 0, 2, 4],
            chaddr: [2; 16],
            sname: [0; 64],
            file: [0; 128],
            options: Span {
                start: MIN_MESSAGE,
                end,
            },
        }
    }

    fn written(message: &Message, backing: &[u8]) -> Vec<u8> {
        let bytes = emit_in(message.emitter(backing).expect("message"), 4096);
        for room in [1, 2, 7] {
            assert_eq!(
                emit_in(message.emitter(backing).expect("message"), room),
                bytes
            );
        }
        bytes
    }

    fn read(bytes: &[u8]) -> Result<Message, Error> {
        let mut parser = Message::parser();
        assert_eq!(parser.feed(bytes)?, (bytes.len(), Fed::Nothing));
        parser.end()?.ok_or(Error::Cut)
    }

    #[test]
    fn dhcp_messages_round_trip_at_every_cut_in_every_room_and_agree_with_dhcproto() {
        for kind in DISCOVER..=INFORM {
            for padding in [0, PADDED_LEN - MIN_MESSAGE, 312] {
                let op = if matches!(kind, OFFER | ACK | NAK) {
                    BOOTREPLY
                } else {
                    BOOTREQUEST
                };
                let mut backing = vec![0; MIN_MESSAGE];
                backing.extend([
                    opt::MESSAGE_TYPE,
                    1,
                    kind,
                    opt::SERVER_ID,
                    4,
                    192,
                    0,
                    2,
                    3,
                    opt::END,
                ]);
                backing.extend(vec![0; padding]);
                let message = message(op, backing.len());
                let bytes = written(&message, &backing);
                assert_eq!(read(&bytes), Ok(message));
                same_however_cut(Message::parser, &bytes, |_, _, out, _, tokens| {
                    tokens.push(Token::Mark(format!("{out:?}")));
                })
                .expect("all cuts");
                let other = dhcproto::v4::Message::decode(&mut Decoder::new(&bytes))
                    .expect("independent message");
                assert_eq!(u8::from(other.opcode()), message.op);
                assert_eq!(u8::from(other.htype()), message.htype);
                assert_eq!(other.hlen(), message.hlen);
                assert_eq!(other.hops(), message.hops);
                assert_eq!(other.xid(), message.xid);
                assert_eq!(other.secs(), message.secs);
                assert_eq!(other.flags().broadcast(), message.broadcast);
                assert_eq!(other.ciaddr().octets(), message.ciaddr);
                assert_eq!(other.yiaddr().octets(), message.yiaddr);
                assert_eq!(other.siaddr().octets(), message.siaddr);
                assert_eq!(other.giaddr().octets(), message.giaddr);
                assert_eq!(other.chaddr(), &message.chaddr[..usize::from(message.hlen)]);
                assert!(
                    matches!(other.opts().get(dhcproto::v4::OptionCode::MessageType),
                    Some(dhcproto::v4::DhcpOption::MessageType(t)) if u8::from(*t) == kind)
                );
                let independent = other.to_vec().expect("independent encoding");
                let found = read(&independent).expect("independent message");
                assert_eq!(
                    found,
                    Message {
                        options: Span {
                            start: MIN_MESSAGE,
                            end: independent.len()
                        },
                        ..message
                    }
                );
            }
        }
    }

    #[test]
    fn dhcp_option_lengths_count_values_and_fragments_preserve_wire_order() {
        for length in [0, 1, 2, 7, 255] {
            let mut backing = vec![0; 2];
            backing.extend((0..length).map(|n| n as u8));
            let fragment = OptionFragment {
                code: 224,
                value: Span {
                    start: 2,
                    end: backing.len(),
                },
            };
            let bytes = emit_in(
                OptionFragment::emitter(&fragment, &backing).expect("fragment"),
                4096,
            );
            for room in [1, 2, 7] {
                assert_eq!(
                    emit_in(
                        OptionFragment::emitter(&fragment, &backing).expect("fragment"),
                        room
                    ),
                    bytes
                );
            }
            assert_eq!(
                OptionFragment::parser().feed(&bytes).expect("fragment").1,
                Fed::Last(fragment)
            );
            assert_eq!(usize::from(bytes[1]), fragment.value.len());
            let other = dhcproto::v4::DhcpOption::decode(&mut Decoder::new(&bytes))
                .expect("independent option fragment");
            let dhcproto::v4::DhcpOption::Unknown(other) = other else {
                panic!("an unknown option fragment");
            };
            assert_eq!(u8::from(other.code()), fragment.code);
            assert_eq!(Some(other.data()), fragment.value.of(&backing));
            same_however_cut(OptionFragment::parser, &bytes, |_, _, out, _, tokens| {
                tokens.push(Token::Mark(format!("{out:?}")));
            })
            .expect("all cuts");
            let mut backing = vec![0; MIN_MESSAGE];
            backing.extend([opt::MESSAGE_TYPE, 1, DISCOVER]);
            backing.extend(&bytes);
            backing.extend([opt::PAD]);
            // dhcproto keeps only the last duplicate. RFC 3396 section 7
            // requires concatenation, so agreement uses single fragments.
            backing.extend(&bytes);
            backing.push(opt::END);
            let message = message(BOOTREQUEST, backing.len());
            let encoded = written(&message, &backing);
            let found = read(&encoded).expect("fragments");
            assert_eq!(found.options.of(&encoded), message.options.of(&backing));
        }
    }

    #[test]
    fn dhcp_reserved_flag_bits_are_zero_on_send_and_ignored_on_receipt() {
        let mut backing = vec![0; MIN_MESSAGE];
        backing.extend([opt::MESSAGE_TYPE, 1, DISCOVER, opt::END]);
        for broadcast in [false, true] {
            let message = Message {
                broadcast,
                ..message(BOOTREQUEST, backing.len())
            };
            let mut bytes = written(&message, &backing);
            assert_eq!(u16::from_be_bytes([bytes[10], bytes[11]]) & 0x7fff, 0);
            bytes[10] |= 0x7f;
            bytes[11] = 255;
            assert_eq!(read(&bytes), Ok(message));
        }
    }

    #[test]
    fn dhcp_rejects_wrong_cookie_operations_and_hardware_lengths() {
        let mut backing = vec![0; MIN_MESSAGE];
        backing.extend([opt::MESSAGE_TYPE, 1, REQUEST, opt::END]);
        let message = message(BOOTREQUEST, backing.len());
        let bytes = written(&message, &backing);
        for at in 236..240 {
            let mut bad = bytes.clone();
            bad[at] ^= 1;
            assert_eq!(read(&bad), Err(Error::Magic));
        }
        for op in [0, 3, 255] {
            let mut bad = bytes.clone();
            bad[0] = op;
            assert_eq!(read(&bad), Err(Error::Operation));
            assert!(Message { op, ..message }.emitter(&backing).is_err());
        }
        for hlen in [17, 255] {
            let mut bad = bytes.clone();
            bad[2] = hlen;
            assert_eq!(read(&bad), Err(Error::HardwareLength));
            assert!(Message { hlen, ..message }.emitter(&backing).is_err());
        }
        for hlen in [0, 1, 6, 16] {
            let message = Message { hlen, ..message };
            assert_eq!(read(&written(&message, &backing)), Ok(message));
            assert!(usize::from(hlen) <= message.chaddr.len());
        }
    }

    #[test]
    fn dhcp_requires_one_message_type_complete_options_end_and_only_padding_after_end() {
        for (options, error) in [
            (vec![opt::END], Error::MessageType),
            (vec![opt::MESSAGE_TYPE, 1, 0, opt::END], Error::MessageType),
            (
                vec![opt::MESSAGE_TYPE, 2, 1, 2, opt::END],
                Error::MessageType,
            ),
            (vec![opt::MESSAGE_TYPE, 1, REQUEST], Error::End),
            (
                vec![opt::MESSAGE_TYPE, 1, REQUEST, 224],
                Error::OptionLength,
            ),
            (
                vec![opt::MESSAGE_TYPE, 1, REQUEST, 224, 2, 1],
                Error::OptionLength,
            ),
            (
                vec![opt::MESSAGE_TYPE, 1, REQUEST, opt::END, 1],
                Error::Padding,
            ),
            (
                vec![
                    opt::MESSAGE_TYPE,
                    1,
                    REQUEST,
                    opt::MESSAGE_TYPE,
                    1,
                    REQUEST,
                    opt::END,
                ],
                Error::MessageType,
            ),
        ] {
            let mut backing = vec![0; MIN_MESSAGE];
            backing.extend([opt::MESSAGE_TYPE, 1, REQUEST, opt::END]);
            let message = message(BOOTREQUEST, backing.len());
            let mut bytes = written(&message, &backing);
            bytes.truncate(MIN_MESSAGE);
            bytes.extend(options);
            assert_eq!(read(&bytes), Err(error));
            assert!(
                Message {
                    options: Span {
                        start: MIN_MESSAGE,
                        end: bytes.len()
                    },
                    ..message
                }
                .emitter(&bytes)
                .is_err()
            );
        }
        let mut backing = vec![0; MIN_MESSAGE];
        backing.extend([
            opt::MESSAGE_TYPE,
            0,
            opt::MESSAGE_TYPE,
            1,
            REQUEST,
            opt::END,
        ]);
        let message = message(BOOTREQUEST, backing.len());
        assert_eq!(read(&written(&message, &backing)), Ok(message));
        for cut in 1..MIN_MESSAGE {
            assert_eq!(read(&written(&message, &backing)[..cut]), Err(Error::Cut));
        }
    }

    #[test]
    fn dhcp_message_length_is_bounded_and_spans_are_checked() {
        let mut backing = vec![0; MIN_MESSAGE];
        backing.extend([opt::MESSAGE_TYPE, 1, REQUEST, opt::END]);
        backing.resize(MAX_MESSAGE, 0);
        let message = message(BOOTREQUEST, backing.len());
        let bytes = written(&message, &backing);
        assert_eq!(read(&bytes), Ok(message));
        backing.push(0);
        let mut too_long = bytes;
        too_long.push(0);
        assert_eq!(read(&too_long), Err(Error::Length));
        for options in [
            Span {
                start: MIN_MESSAGE,
                end: backing.len(),
            },
            Span {
                start: 1,
                end: usize::MAX,
            },
            Span { start: 2, end: 1 },
        ] {
            assert!(Message { options, ..message }.emitter(&backing).is_err());
        }
    }
}
