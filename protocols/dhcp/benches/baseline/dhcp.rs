//! The DHCP codec as it was on main before the rewrite (dfb6f78995),
//! without its tests: the benchmark baseline only.

// DHCP messages under RFC 2131, RFC 2132 and RFC 3396.
// Options stay in wire order, including repeated fragments. The transport
// supplies the datagram boundary. File and server name are borrowed spans,
// so overloaded options can be interpreted by their owner in wire order.

use fictionet_codec::emit::{PutArray, PutBytes};
use fictionet_codec::parse::Bytewise;
use fictionet_codec::parse::{Seq, Span};
use fictionet_codec::view::{Name, Place, Value, View};
use fictionet_codec::{Fed, Parse};
use fictionet_codec::{SM, Source};
use fictionet_core::{Piece, Time};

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

/// One fragment, excluding the single octet Pad and End options. The
/// baseline declared it with `layout!`, since deleted; this is the same
/// read in provable zerocopy: the code, checked, then the value its
/// one-octet length counts.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct OptionFragment<'a> {
    pub code: u8,
    pub value: &'a [u8],
}

/// Why the octets are not an option fragment.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FragmentError {
    /// A Pad or End code where a fragment starts.
    Tag,
    /// Fewer octets than the code, the length or the value need.
    Cut,
}

impl<'a> fictionet_pz::Read<'a> for OptionFragment<'a> {
    type Error = FragmentError;

    fn read(source: &'a [u8]) -> Result<(Self, &'a [u8]), FragmentError> {
        let Some(([code], rest)) = fictionet_pz::split::<1>(source) else {
            return Err(FragmentError::Cut);
        };
        if !(1..=254).contains(code) {
            return Err(FragmentError::Tag);
        }
        let Some((value, rest)) = fictionet_pz::take_prefixed::<1, u8>(rest) else {
            return Err(FragmentError::Cut);
        };
        Ok((Self { code: *code, value }, rest))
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

/// Numeric fixed fields and positions of the three opaque fields.
/// Reserved flag bits are ignored on receipt and emitted as zero.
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
    pub sname: Span,
    pub file: Span,
    pub options: Span,
}

impl Message {
    pub const fn parser() -> ReadMessage {
        ReadMessage {
            value: Self {
                op: 0,
                htype: 0,
                hlen: 0,
                hops: 0,
                xid: 0,
                secs: 0,
                broadcast: false,
                ciaddr: [0; 4],
                yiaddr: [0; 4],
                siaddr: [0; 4],
                giaddr: [0; 4],
                chaddr: [0; 16],
                sname: Span {
                    start: 44,
                    end: 108,
                },
                file: Span {
                    start: 108,
                    end: 236,
                },
                options: Span {
                    start: MIN_MESSAGE,
                    end: MIN_MESSAGE,
                },
            },
            have: 0,
            options: Options::new(),
            done: false,
            out: None,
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
        let sname = self.sname.of(backing).ok_or(Error::Span)?;
        let file = self.file.of(backing).ok_or(Error::Span)?;
        if sname.len() != 64 || file.len() != 128 {
            return Err(Error::Length);
        }
        let options = self.options.of(backing).ok_or(Error::Span)?;
        if options.len() > MAX_MESSAGE.saturating_sub(MIN_MESSAGE) {
            return Err(Error::Length);
        }
        let mut check = Options::new();
        check.step(Time(0), &mut Piece::new(options));
        check.result?;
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
        b[44..108].copy_from_slice(sname);
        b[108..236].copy_from_slice(file);
        b[236..240].copy_from_slice(&MAGIC);
        Ok(Seq::new(PutArray::new(b), PutBytes::new(options)))
    }
}

struct Options {
    result: Result<(), Error>,
    left: u8,
    length_next: bool,
    code: u8,
    ended: bool,
    type_length: u8,
}

impl Options {
    const fn new() -> Self {
        Self {
            result: Ok(()),
            left: 0,
            length_next: false,
            code: 0,
            ended: false,
            type_length: 0,
        }
    }

    const fn end(&self) -> Result<(), Error> {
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

/// Fixed numbers are assembled as they arrive. Opaque fields are counted.
pub struct ReadMessage {
    value: Message,
    have: usize,
    options: Options,
    done: bool,
    out: Option<Result<Fed<Message>, Error>>,
}

impl ReadMessage {
    fn fixed_byte(&mut self, byte: u8) -> Result<(), Error> {
        match self.have {
            0 => {
                if !matches!(byte, BOOTREQUEST | BOOTREPLY) {
                    return Err(Error::Operation);
                }
                self.value.op = byte;
            }
            1 => {
                self.value.htype = byte;
            }
            2 => {
                if byte > 16 {
                    return Err(Error::HardwareLength);
                }
                self.value.hlen = byte;
            }
            3 => {
                self.value.hops = byte;
            }
            4..=7 => {
                self.value.xid = self.value.xid << 8 | u32::from(byte);
            }
            8..=9 => {
                self.value.secs = self.value.secs << 8 | u16::from(byte);
            }
            10 => {
                self.value.broadcast = byte & 0x80 != 0;
            }
            _ => {}
        }
        Ok(())
    }

    fn address_byte(&mut self, byte: u8) -> Result<(), Error> {
        match self.have {
            12..=15 => {
                let Some(slot) = self.value.ciaddr.get_mut(self.have.saturating_sub(12)) else {
                    return Err(Error::Length);
                };
                *slot = byte;
            }
            16..=19 => {
                let Some(slot) = self.value.yiaddr.get_mut(self.have.saturating_sub(16)) else {
                    return Err(Error::Length);
                };
                *slot = byte;
            }
            20..=23 => {
                let Some(slot) = self.value.siaddr.get_mut(self.have.saturating_sub(20)) else {
                    return Err(Error::Length);
                };
                *slot = byte;
            }
            24..=27 => {
                let Some(slot) = self.value.giaddr.get_mut(self.have.saturating_sub(24)) else {
                    return Err(Error::Length);
                };
                *slot = byte;
            }
            28..=43 => {
                let Some(slot) = self.value.chaddr.get_mut(self.have.saturating_sub(28)) else {
                    return Err(Error::Length);
                };
                *slot = byte;
            }
            _ => {}
        }
        Ok(())
    }

    fn advance_byte(&mut self, byte: u8) -> Result<(), Error> {
        if self.have >= MAX_MESSAGE {
            return Err(Error::Length);
        }
        if self.have < 12 {
            self.fixed_byte(byte)?;
        } else if self.have < 44 {
            self.address_byte(byte)?;
        } else if self.have >= MIN_MESSAGE {
            self.options.step(Time(0), &mut Piece::new([byte]));
            self.options.result?;
        } else if self.have >= 236 && MAGIC.get(self.have.saturating_sub(236)) != Some(&byte) {
            return Err(Error::Magic);
        }
        self.have = self.have.checked_add(1).ok_or(Error::Length)?;
        Ok(())
    }
}

impl Bytewise for ReadMessage {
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

    fn run(&mut self, bytes: &[u8]) -> usize {
        if self.full() {
            return 0;
        }
        let available = if (44..236).contains(&self.have) {
            236usize.saturating_sub(self.have)
        } else if self.have >= MIN_MESSAGE
            && !self.options.ended
            && !self.options.length_next
            && self.options.code != opt::MESSAGE_TYPE
        {
            usize::from(self.options.left)
        } else {
            return 0;
        };
        let count = bytes
            .len()
            .min(available)
            .min(MAX_MESSAGE.saturating_sub(self.have));
        let Some(part) = bytes.get(..count) else {
            return 0;
        };
        let Some((last, before)) = part.split_last() else {
            return 0;
        };
        let skipped = before.len();
        self.have = self.have.saturating_add(skipped);
        if self.have >= MIN_MESSAGE {
            let skipped = u8::try_from(skipped).expect("skip is bounded by the option length");
            self.options.left = self.options.left.saturating_sub(skipped);
        }
        self.byte(*last);
        count
    }
}
impl SM<u8> for ReadMessage {
    fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        fictionet_codec::parse::pull(self, now, inputs)
    }
}

impl Source<Result<Fed<Message>, Error>> for ReadMessage {
    fn next(&mut self) -> Option<Result<Fed<Message>, Error>> {
        self.out.take()
    }
}

impl Parse for ReadMessage {
    type Out = Message;
    type Error = Error;

    fn end(&mut self) -> Result<(), Error> {
        if self.done || self.have == 0 {
            return Ok(());
        }
        self.done = true;
        if self.have < MIN_MESSAGE {
            return Err(Error::Cut);
        }
        self.options.end()?;
        self.value.options.end = self.have;
        self.out = Some(Ok(Fed::Last(self.value)));
        Ok(())
    }

    fn reset(&mut self) {
        *self = Message::parser();
    }

    fn show<V: View>(&self, found: &Message, place: Place<'_>, view: &mut V) {
        view.open(Name::Is("dhcp"), place.at);
        view.field(
            Name::Is("op"),
            place.span(Span { start: 0, end: 1 }),
            Value::Number(u128::from(found.op)),
        );
        view.field(
            Name::Is("htype"),
            place.span(Span { start: 1, end: 2 }),
            Value::Number(u128::from(found.htype)),
        );
        view.field(
            Name::Is("hlen"),
            place.span(Span { start: 2, end: 3 }),
            Value::Number(u128::from(found.hlen)),
        );
        view.field(
            Name::Is("hops"),
            place.span(Span { start: 3, end: 4 }),
            Value::Number(u128::from(found.hops)),
        );
        view.field(
            Name::Is("xid"),
            place.span(Span { start: 4, end: 8 }),
            Value::Number(u128::from(found.xid)),
        );
        view.field(
            Name::Is("secs"),
            place.span(Span { start: 8, end: 10 }),
            Value::Number(u128::from(found.secs)),
        );
        view.field(
            Name::Is("broadcast"),
            place.span(Span { start: 10, end: 12 }),
            Value::Flag(found.broadcast),
        );
        let span = place.span(Span { start: 12, end: 16 });
        view.field(Name::Is("ciaddr"), span, place.bytes(span));
        let span = place.span(Span { start: 16, end: 20 });
        view.field(Name::Is("yiaddr"), span, place.bytes(span));
        let span = place.span(Span { start: 20, end: 24 });
        view.field(Name::Is("siaddr"), span, place.bytes(span));
        let span = place.span(Span { start: 24, end: 28 });
        view.field(Name::Is("giaddr"), span, place.bytes(span));
        let span = place.span(Span { start: 28, end: 44 });
        view.field(Name::Is("chaddr"), span, place.bytes(span));
        let span = place.span(found.sname);
        view.field(Name::Is("sname"), span, place.bytes(span));
        let span = place.span(found.file);
        view.field(Name::Is("file"), span, place.bytes(span));
        let span = place.span(Span {
            start: 236,
            end: 240,
        });
        view.field(Name::Is("magic"), span, place.bytes(span));
        let span = place.span(found.options);
        view.field(Name::Is("options"), span, place.bytes(span));
        view.close();
    }
}

impl SM<u8> for Options {
    fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        let mut did = false;
        while self.result.is_ok() {
            let Some(byte) = inputs.next() else {
                break;
            };
            self.result = (|| {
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
                    self.left = self.left.saturating_sub(1);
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
            })();
            did = true;
        }
        if did { Some(now) } else { None }
    }
}
