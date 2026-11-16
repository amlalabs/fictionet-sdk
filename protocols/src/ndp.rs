//! Messages: router solicitation, router advertisement, neighbor solicitation,
//! neighbor advertisement, redirect, and their options, after RFC 4861.
//! Ethernet link-layer options follow RFC 2464 section 8. Checksums follow
//! RFC 4443 section 2.3. Duplicate address detection follows RFC 4862.
//!
//! `Message` reads a header and then each option. Unknown option data and
//! redirected packets are spans of the message, including their padding.
//! The last event comes from `end`, which checks the checksum. Earlier
//! events are provisional until that succeeds. Reserved fields are ignored
//! on receipt and emitted as zero. IPv6 framing and neighbor state belong
//! to the caller.

use fictionet_codec::parse::Bytewise;
use fictionet_codec::view::{Name, Place, Value as ViewValue, View};

use core::net::Ipv6Addr;

use fictionet_codec::emit::{PutArray, PutBytes, room};
use fictionet_codec::parse::Span;
use fictionet_codec::{Emit, Fed, Parse};
use fictionet_core::{Piece, SM, Source, Time};

/// The hop limit required by RFC 4861.
pub const HOP_LIMIT: u8 = 255;
/// All nodes on the link.
pub const ALL_NODES: Ipv6Addr = Ipv6Addr::new(0xff02, 0, 0, 0, 0, 0, 0, 1);
/// All routers on the link.
pub const ALL_ROUTERS: Ipv6Addr = Ipv6Addr::new(0xff02, 0, 0, 0, 0, 0, 0, 2);
/// The most a non-jumbo IPv6 payload can hold.
pub const MAX_MESSAGE: usize = 65_535;

/// ICMPv6 neighbor discovery types, from RFC 4861 section 4.
pub mod kind {
    pub const ROUTER_SOLICITATION: u8 = 133;
    pub const ROUTER_ADVERTISEMENT: u8 = 134;
    pub const NEIGHBOR_SOLICITATION: u8 = 135;
    pub const NEIGHBOR_ADVERTISEMENT: u8 = 136;
    pub const REDIRECT: u8 = 137;
}

/// Neighbor discovery option types, from RFC 4861 section 4.6.
pub mod option {
    pub const SOURCE_LINK_LAYER: u8 = 1;
    pub const TARGET_LINK_LAYER: u8 = 2;
    pub const PREFIX_INFORMATION: u8 = 3;
    pub const REDIRECTED_HEADER: u8 = 4;
    pub const MTU: u8 = 5;
}

/// IPv6 fields needed to check a neighbor discovery message.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Envelope {
    pub source: Ipv6Addr,
    pub destination: Ipv6Addr,
    pub hop_limit: u8,
}

/// Fixed fields of the five messages, without code, checksum or reserved bits.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Header {
    RouterSolicitation,
    RouterAdvertisement {
        cur_hop_limit: u8,
        managed: bool,
        other: bool,
        router_lifetime: u16,
        reachable_time: u32,
        retrans_timer: u32,
    },
    NeighborSolicitation {
        target: Ipv6Addr,
    },
    NeighborAdvertisement {
        router: bool,
        solicited: bool,
        overrides: bool,
        target: Ipv6Addr,
    },
    Redirect {
        target: Ipv6Addr,
        destination: Ipv6Addr,
    },
}

/// Prefix information. Invalid prefix lengths and lifetimes are retained:
/// RFC 4862 section 5.5.3 makes the host ignore that option, not the message.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct PrefixInformation {
    pub prefix_len: u8,
    pub on_link: bool,
    pub autonomous: bool,
    pub valid_lifetime: u32,
    pub preferred_lifetime: u32,
    pub prefix: Ipv6Addr,
}

/// An option. Data spans are counted from the first byte of the message.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum NdOption {
    SourceLinkLayer([u8; 6]),
    TargetLinkLayer([u8; 6]),
    PrefixInformation(PrefixInformation),
    RedirectedHeader(Span),
    Mtu(u32),
    Unknown { kind: u8, data: Span },
}

/// Outputs of one message. `End` confirms its checksum and completeness.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Event {
    Header(Header),
    Option(NdOption),
    End,
}

/// Why a message cannot be read or written.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    Cut,
    Length,
    Type,
    Code,
    Checksum,
    OptionLength,
    HopLimit,
    Source,
    Destination,
    Target,
    SourceLinkLayer,
    SolicitedToMulticast,
    Reserved,
    Span,
}

impl core::fmt::Display for Error {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        write!(f, "neighbor discovery: {self:?}")
    }
}

impl core::error::Error for Error {}

// Folding each pair bounds the accumulator independently of input length.
#[derive(Clone, Copy)]
struct Checksum {
    sum: u32,
    high: Option<u8>,
}

impl Checksum {
    fn new(envelope: Envelope) -> Self {
        let mut sum = Self {
            sum: 58,
            high: None,
        };
        for byte in envelope.source.octets() {
            sum.push(byte);
        }
        for byte in envelope.destination.octets() {
            sum.push(byte);
        }
        sum
    }

    fn push(&mut self, byte: u8) {
        match self.high.take() {
            None => self.high = Some(byte),
            Some(high) => self.word(u16::from_be_bytes([high, byte])),
        }
    }

    fn word(&mut self, word: u16) {
        let sum = self.sum + u32::from(word);
        self.sum = (sum & 0xffff) + (sum >> 16);
    }

    fn finish(mut self, length: usize) -> Result<u16, Error> {
        let length = u16::try_from(length).map_err(|_| Error::Length)?;
        if let Some(high) = self.high.take() {
            self.word(u16::from(high) << 8);
        }
        self.word(length);
        Ok(!(self.sum as u16))
    }
}

#[derive(Clone)]
pub struct Message {
    envelope: Envelope,
    sum: Checksum,
    total: usize,
    header: Header,
    have: usize,
    need: usize,
    header_done: bool,
    option: NdOption,
    option_have: usize,
    option_size: usize,
    option_start: usize,
    out: Option<Result<Fed<Event>, Error>>,
    done: bool,
    ended: bool,
}
impl Message {
    pub fn new(envelope: Envelope) -> Result<Self, Error> {
        if envelope.hop_limit != HOP_LIMIT {
            return Err(Error::HopLimit);
        }
        Ok(Self {
            envelope,
            sum: Checksum::new(envelope),
            total: 0,
            header: Header::RouterSolicitation,
            have: 0,
            need: 1,
            header_done: false,
            option: NdOption::Mtu(0),
            option_have: 0,
            option_size: 0,
            option_start: 0,
            out: None,
            done: false,
            ended: false,
        })
    }
    fn header_byte(&mut self, byte: u8) -> Result<(), Error> {
        if self.have == 0 {
            self.header = match byte {
                kind::ROUTER_SOLICITATION => {
                    self.need = 8;
                    Header::RouterSolicitation
                }
                kind::ROUTER_ADVERTISEMENT => {
                    self.need = 16;
                    Header::RouterAdvertisement {
                        cur_hop_limit: 0,
                        managed: false,
                        other: false,
                        router_lifetime: 0,
                        reachable_time: 0,
                        retrans_timer: 0,
                    }
                }
                kind::NEIGHBOR_SOLICITATION => {
                    self.need = 24;
                    Header::NeighborSolicitation {
                        target: Ipv6Addr::UNSPECIFIED,
                    }
                }
                kind::NEIGHBOR_ADVERTISEMENT => {
                    self.need = 24;
                    Header::NeighborAdvertisement {
                        router: false,
                        solicited: false,
                        overrides: false,
                        target: Ipv6Addr::UNSPECIFIED,
                    }
                }
                kind::REDIRECT => {
                    self.need = 40;
                    Header::Redirect {
                        target: Ipv6Addr::UNSPECIFIED,
                        destination: Ipv6Addr::UNSPECIFIED,
                    }
                }
                _ => return Err(Error::Type),
            };
        } else if self.have == 1 {
            if byte != 0 {
                return Err(Error::Code);
            }
        } else {
            match &mut self.header {
                Header::RouterSolicitation => {}
                Header::RouterAdvertisement {
                    cur_hop_limit,
                    managed,
                    other,
                    router_lifetime,
                    reachable_time,
                    retrans_timer,
                } => match self.have {
                    4 => *cur_hop_limit = byte,
                    5 => {
                        *managed = byte & 0x80 != 0;
                        *other = byte & 0x40 != 0;
                    }
                    6..=7 => *router_lifetime = (*router_lifetime << 8) | u16::from(byte),
                    8..=11 => *reachable_time = (*reachable_time << 8) | u32::from(byte),
                    12..=15 => *retrans_timer = (*retrans_timer << 8) | u32::from(byte),
                    _ => {}
                },
                Header::NeighborSolicitation { target } => {
                    if self.have >= 8 {
                        push_address(target, byte);
                    }
                }
                Header::NeighborAdvertisement {
                    router,
                    solicited,
                    overrides,
                    target,
                } => {
                    if self.have == 4 {
                        *router = byte & 0x80 != 0;
                        *solicited = byte & 0x40 != 0;
                        *overrides = byte & 0x20 != 0;
                    }
                    if self.have >= 8 {
                        push_address(target, byte);
                    }
                }
                Header::Redirect {
                    target,
                    destination,
                } => match self.have {
                    8..=23 => push_address(target, byte),
                    24..=39 => push_address(destination, byte),
                    _ => {}
                },
            }
        }
        self.have = self.have.checked_add(1).ok_or(Error::Length)?;
        if self.have == self.need {
            validate_header(self.header, self.envelope)?;
            self.header_done = true;
            self.out = Some(Ok(Fed::More(Event::Header(self.header))));
        }
        Ok(())
    }
    fn option_byte(&mut self, byte: u8) -> Result<(), Error> {
        match self.option_have {
            0 => {
                self.option_start = self.total.checked_sub(1).ok_or(Error::Length)?;
                self.option = match byte {
                    option::SOURCE_LINK_LAYER => {
                        if self.envelope.source.is_unspecified()
                            && matches!(
                                self.header,
                                Header::RouterSolicitation | Header::NeighborSolicitation { .. }
                            )
                        {
                            return Err(Error::SourceLinkLayer);
                        }
                        NdOption::SourceLinkLayer([0; 6])
                    }
                    option::TARGET_LINK_LAYER => NdOption::TargetLinkLayer([0; 6]),
                    option::PREFIX_INFORMATION => NdOption::PrefixInformation(PrefixInformation {
                        prefix_len: 0,
                        on_link: false,
                        autonomous: false,
                        valid_lifetime: 0,
                        preferred_lifetime: 0,
                        prefix: Ipv6Addr::UNSPECIFIED,
                    }),
                    option::REDIRECTED_HEADER => NdOption::RedirectedHeader(Span::EMPTY),
                    option::MTU => NdOption::Mtu(0),
                    kind => NdOption::Unknown {
                        kind,
                        data: Span::EMPTY,
                    },
                };
            }
            1 => {
                match self.option {
                    NdOption::SourceLinkLayer(_)
                    | NdOption::TargetLinkLayer(_)
                    | NdOption::Mtu(_)
                        if byte != 1 =>
                    {
                        return Err(Error::OptionLength);
                    }
                    NdOption::PrefixInformation(_) if byte != 4 => return Err(Error::OptionLength),
                    NdOption::RedirectedHeader(_) | NdOption::Unknown { .. } if byte == 0 => {
                        return Err(Error::OptionLength);
                    }
                    _ => {}
                }
                self.option_size = usize::from(byte).checked_mul(8).ok_or(Error::Length)?;
                let end = self
                    .option_start
                    .checked_add(self.option_size)
                    .ok_or(Error::Length)?;
                match &mut self.option {
                    NdOption::RedirectedHeader(span) => {
                        *span = Span {
                            start: self.option_start.checked_add(8).ok_or(Error::Length)?,
                            end,
                        }
                    }
                    NdOption::Unknown { data, .. } => {
                        *data = Span {
                            start: self.option_start.checked_add(2).ok_or(Error::Length)?,
                            end,
                        }
                    }
                    _ => {}
                }
            }
            at => match &mut self.option {
                NdOption::SourceLinkLayer(address) | NdOption::TargetLinkLayer(address) => {
                    let index = at.checked_sub(2).ok_or(Error::Length)?;
                    let Some(slot) = address.get_mut(index) else {
                        return Err(Error::Length);
                    };
                    *slot = byte;
                }
                NdOption::PrefixInformation(prefix) => match at {
                    2 => prefix.prefix_len = byte,
                    3 => {
                        prefix.on_link = byte & 0x80 != 0;
                        prefix.autonomous = byte & 0x40 != 0;
                    }
                    4..=7 => prefix.valid_lifetime = (prefix.valid_lifetime << 8) | u32::from(byte),
                    8..=11 => {
                        prefix.preferred_lifetime =
                            (prefix.preferred_lifetime << 8) | u32::from(byte)
                    }
                    16..=31 => push_address(&mut prefix.prefix, byte),
                    _ => {}
                },
                NdOption::Mtu(mtu) => {
                    if at >= 4 {
                        *mtu = (*mtu << 8) | u32::from(byte);
                    }
                }
                NdOption::RedirectedHeader(_) | NdOption::Unknown { .. } => {}
            },
        }
        self.option_have = self.option_have.checked_add(1).ok_or(Error::Length)?;
        if self.option_have >= 2 && self.option_have == self.option_size {
            self.option_have = 0;
            self.out = Some(Ok(Fed::More(Event::Option(self.option))));
        }
        Ok(())
    }
    fn advance_byte(&mut self, byte: u8) -> Result<(), Error> {
        self.total = self
            .total
            .checked_add(1)
            .filter(|total| *total <= MAX_MESSAGE)
            .ok_or(Error::Length)?;
        self.sum.push(byte);
        if self.header_done {
            self.option_byte(byte)
        } else {
            self.header_byte(byte)
        }
    }
}
fn push_address(address: &mut Ipv6Addr, byte: u8) {
    *address = Ipv6Addr::from((u128::from(*address) << 8) | u128::from(byte));
}
impl Bytewise for Message {
    fn full(&self) -> bool {
        (self.done) || self.out.is_some()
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
impl SM<u8> for Message {
    fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        fictionet_codec::parse::pull(self, now, inputs)
    }
}
impl Source<Result<Fed<Event>, Error>> for Message {
    fn next(&mut self) -> Option<Result<Fed<Event>, Error>> {
        if let Some(output) = self.out.take() {
            return Some(output);
        }
        if self.ended {
            self.ended = false;
            Some(Ok(Fed::Last(Event::End)))
        } else {
            None
        }
    }
}
impl Parse for Message {
    type Out = Event;
    type Error = Error;
    fn end(&mut self) -> Result<(), Error> {
        if self.done {
            return Ok(());
        }
        if !self.header_done || self.option_have != 0 {
            return Err(Error::Cut);
        }
        if self.sum.finish(self.total)? != 0 {
            return Err(Error::Checksum);
        }
        self.done = true;
        self.ended = true;
        Ok(())
    }
    fn reset(&mut self) {
        self.sum = Checksum::new(self.envelope);
        self.total = 0;
        self.header = Header::RouterSolicitation;
        self.have = 0;
        self.need = 1;
        self.header_done = false;
        self.option = NdOption::Mtu(0);
        self.option_have = 0;
        self.option_size = 0;
        self.option_start = 0;
        self.out = None;
        self.done = false;
        self.ended = false;
    }
    fn show<V: View>(&self, found: &Event, place: Place<'_>, view: &mut V) {
        match found {
            Event::Header(header) => match header {
                Header::RouterSolicitation => {
                    view.field(
                        Name::Is("router_solicitation"),
                        place.at,
                        ViewValue::Word("router_solicitation"),
                    );
                }
                Header::RouterAdvertisement {
                    cur_hop_limit,
                    managed,
                    other,
                    router_lifetime,
                    reachable_time,
                    retrans_timer,
                } => {
                    view.open(Name::Is("router_advertisement"), place.at);
                    view.field(
                        Name::Is("cur_hop_limit"),
                        place.at,
                        ViewValue::Number(u128::from(*cur_hop_limit)),
                    );
                    view.field(
                        Name::Is("router_lifetime"),
                        place.at,
                        ViewValue::Number(u128::from(*router_lifetime)),
                    );
                    view.field(
                        Name::Is("reachable_time"),
                        place.at,
                        ViewValue::Number(u128::from(*reachable_time)),
                    );
                    view.field(
                        Name::Is("retrans_timer"),
                        place.at,
                        ViewValue::Number(u128::from(*retrans_timer)),
                    );
                    view.field(Name::Is("managed"), place.at, ViewValue::Flag(*managed));
                    view.field(Name::Is("other"), place.at, ViewValue::Flag(*other));
                    view.close();
                }
                Header::NeighborSolicitation { target } => {
                    view.open(Name::Is("neighbor_solicitation"), place.at);
                    view.field(
                        Name::Is("target"),
                        place.at,
                        ViewValue::Bytes(&target.octets()),
                    );
                    view.close();
                }
                Header::NeighborAdvertisement {
                    router,
                    solicited,
                    overrides,
                    target,
                } => {
                    view.open(Name::Is("neighbor_advertisement"), place.at);
                    view.field(Name::Is("router"), place.at, ViewValue::Flag(*router));
                    view.field(Name::Is("solicited"), place.at, ViewValue::Flag(*solicited));
                    view.field(Name::Is("overrides"), place.at, ViewValue::Flag(*overrides));
                    view.field(
                        Name::Is("target"),
                        place.at,
                        ViewValue::Bytes(&target.octets()),
                    );
                    view.close();
                }
                Header::Redirect {
                    target,
                    destination,
                } => {
                    view.open(Name::Is("redirect"), place.at);
                    view.field(
                        Name::Is("target"),
                        place.at,
                        ViewValue::Bytes(&target.octets()),
                    );
                    view.field(
                        Name::Is("destination"),
                        place.at,
                        ViewValue::Bytes(&destination.octets()),
                    );
                    view.close();
                }
            },
            Event::Option(option) => match option {
                NdOption::SourceLinkLayer(address) => {
                    view.field(
                        Name::Is("source_link_layer"),
                        place.at,
                        ViewValue::Bytes(address),
                    );
                }
                NdOption::TargetLinkLayer(address) => {
                    view.field(
                        Name::Is("target_link_layer"),
                        place.at,
                        ViewValue::Bytes(address),
                    );
                }
                NdOption::PrefixInformation(prefix) => {
                    view.open(Name::Is("prefix_information"), place.at);
                    view.field(
                        Name::Is("prefix_len"),
                        place.at,
                        ViewValue::Number(u128::from(prefix.prefix_len)),
                    );
                    view.field(
                        Name::Is("valid_lifetime"),
                        place.at,
                        ViewValue::Number(u128::from(prefix.valid_lifetime)),
                    );
                    view.field(
                        Name::Is("preferred_lifetime"),
                        place.at,
                        ViewValue::Number(u128::from(prefix.preferred_lifetime)),
                    );
                    view.field(
                        Name::Is("on_link"),
                        place.at,
                        ViewValue::Flag(prefix.on_link),
                    );
                    view.field(
                        Name::Is("autonomous"),
                        place.at,
                        ViewValue::Flag(prefix.autonomous),
                    );
                    view.field(
                        Name::Is("prefix"),
                        place.at,
                        ViewValue::Bytes(&prefix.prefix.octets()),
                    );
                    view.close();
                }
                NdOption::RedirectedHeader(span) => {
                    let span = place.span(*span);
                    view.field(Name::Is("redirected_header"), span, place.bytes(span));
                }
                NdOption::Mtu(mtu) => {
                    view.field(
                        Name::Is("mtu"),
                        place.at,
                        ViewValue::Number(u128::from(*mtu)),
                    );
                }
                NdOption::Unknown { kind, data } => {
                    view.open(Name::Is("unknown"), place.at);
                    view.field(
                        Name::Is("kind"),
                        Span {
                            start: place.at.start,
                            end: place.at.start.saturating_add(1),
                        },
                        ViewValue::Number(u128::from(*kind)),
                    );
                    let span = place.span(*data);
                    view.field(Name::Is("data"), span, place.bytes(span));
                    view.close();
                }
            },
            Event::End => {
                view.field(Name::Is("end"), place.at, ViewValue::Word("end"));
            }
        }
    }
}
fn validate_header(header: Header, envelope: Envelope) -> Result<(), Error> {
    match header {
        Header::RouterSolicitation => {}
        Header::RouterAdvertisement { .. } => {
            if !envelope.source.is_unicast_link_local() {
                return Err(Error::Source);
            }
        }
        Header::NeighborSolicitation { target } => {
            if target.is_multicast() {
                return Err(Error::Target);
            }
            if envelope.source.is_unspecified() {
                let a = target.octets();
                let wanted = Ipv6Addr::from([
                    0xff, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0xff, a[13], a[14], a[15],
                ]);
                if envelope.destination != wanted {
                    return Err(Error::Destination);
                }
            }
        }
        Header::NeighborAdvertisement {
            target, solicited, ..
        } => {
            if target.is_multicast() {
                return Err(Error::Target);
            }
            if solicited && envelope.destination.is_multicast() {
                return Err(Error::SolicitedToMulticast);
            }
        }
        Header::Redirect {
            target,
            destination,
        } => {
            if !envelope.source.is_unicast_link_local() {
                return Err(Error::Source);
            }
            if destination.is_multicast() {
                return Err(Error::Destination);
            }
            if !target.is_unicast_link_local() && target != destination {
                return Err(Error::Target);
            }
        }
    }
    Ok(())
}

/// An encoder for one option. Payload is borrowed from the span's backing bytes.
pub enum PutOption<'a> {
    LinkOrMtu(PutArray<8>),
    Prefix(PutArray<32>),
    Redirected {
        head: PutArray<8>,
        data: PutBytes<'a>,
    },
    Unknown {
        head: PutArray<2>,
        data: PutBytes<'a>,
    },
}

impl<'a> PutOption<'a> {
    pub fn new(option: NdOption, bytes: &'a [u8]) -> Result<Self, Error> {
        Ok(match option {
            NdOption::SourceLinkLayer(mac) | NdOption::TargetLinkLayer(mac) => {
                let kind = if matches!(option, NdOption::SourceLinkLayer(_)) {
                    option::SOURCE_LINK_LAYER
                } else {
                    option::TARGET_LINK_LAYER
                };
                Self::LinkOrMtu(PutArray::new([
                    kind, 1, mac[0], mac[1], mac[2], mac[3], mac[4], mac[5],
                ]))
            }
            NdOption::Mtu(mtu) => {
                let b = mtu.to_be_bytes();
                Self::LinkOrMtu(PutArray::new([
                    option::MTU,
                    1,
                    0,
                    0,
                    b[0],
                    b[1],
                    b[2],
                    b[3],
                ]))
            }
            NdOption::PrefixInformation(prefix) => {
                let mut b = [0; 32];
                b[0] = option::PREFIX_INFORMATION;
                b[1] = 4;
                b[2] = prefix.prefix_len;
                b[3] = (u8::from(prefix.on_link) << 7) | (u8::from(prefix.autonomous) << 6);
                b[4..8].copy_from_slice(&prefix.valid_lifetime.to_be_bytes());
                b[8..12].copy_from_slice(&prefix.preferred_lifetime.to_be_bytes());
                b[16..32].copy_from_slice(&prefix.prefix.octets());
                Self::Prefix(PutArray::new(b))
            }
            NdOption::RedirectedHeader(span) => {
                let data = span.of(bytes).ok_or(Error::Span)?;
                let size = data.len().checked_add(8).ok_or(Error::Length)?;
                if !size.is_multiple_of(8) {
                    return Err(Error::OptionLength);
                }
                let units = u8::try_from(size / 8).map_err(|_| Error::OptionLength)?;
                Self::Redirected {
                    head: PutArray::new([option::REDIRECTED_HEADER, units, 0, 0, 0, 0, 0, 0]),
                    data: PutBytes::new(data),
                }
            }
            NdOption::Unknown { kind, data } => {
                if (option::SOURCE_LINK_LAYER..=option::MTU).contains(&kind) {
                    return Err(Error::Type);
                }
                let data = data.of(bytes).ok_or(Error::Span)?;
                let size = data.len().checked_add(2).ok_or(Error::Length)?;
                if !size.is_multiple_of(8) {
                    return Err(Error::OptionLength);
                }
                let units = u8::try_from(size / 8).map_err(|_| Error::OptionLength)?;
                Self::Unknown {
                    head: PutArray::new([kind, units]),
                    data: PutBytes::new(data),
                }
            }
        })
    }
}

impl Emit for PutOption<'_> {
    fn emit(&mut self, out: &mut [u8]) -> (usize, bool) {
        let (used, done, data) = match self {
            Self::LinkOrMtu(head) => return head.emit(out),
            Self::Prefix(head) => return head.emit(out),
            Self::Redirected { head, data } => {
                let (used, done) = head.emit(out);
                (used, done, data)
            }
            Self::Unknown { head, data } => {
                let (used, done) = head.emit(out);
                (used, done, data)
            }
        };
        if !done {
            return (used, false);
        }
        let (more, done) = data.emit(room(out, used));
        (used.saturating_add(more), done)
    }
}

fn check_reserved(
    option: NdOption,
    options: &[u8],
    at: usize,
    size: usize,
    header_length: usize,
) -> Result<(), Error> {
    let start = at.checked_sub(header_length).ok_or(Error::Length)?;
    let end = start.checked_add(size).ok_or(Error::Length)?;
    let encoded = options.get(start..end).ok_or(Error::Length)?;
    let reserved = match option {
        NdOption::PrefixInformation(_) => {
            if encoded.get(3).ok_or(Error::Cut)? & 0x3f != 0 {
                return Err(Error::Reserved);
            }
            encoded.get(12..16).ok_or(Error::Cut)?
        }
        NdOption::RedirectedHeader(_) => encoded.get(2..8).ok_or(Error::Cut)?,
        NdOption::Mtu(_) => encoded.get(2..4).ok_or(Error::Cut)?,
        _ => &[],
    };
    if reserved.iter().any(|byte| *byte != 0) {
        Err(Error::Reserved)
    } else {
        Ok(())
    }
}

/// A whole message encoder, borrowing its encoded options. Options may be
/// assembled with `PutOption`. The constructor checks every option and
/// the envelope, and calculates the checksum before writing any bytes.
pub struct PutMessage<'a> {
    header: [u8; 40],
    length: usize,
    at: usize,
    options: PutBytes<'a>,
}

impl<'a> PutMessage<'a> {
    pub fn new(envelope: Envelope, header: Header, options: &'a [u8]) -> Result<Self, Error> {
        validate_header(header, envelope)?;
        let mut b = [0; 40];
        let length: usize = match header {
            Header::RouterSolicitation => {
                b[0] = kind::ROUTER_SOLICITATION;
                8
            }
            Header::RouterAdvertisement {
                cur_hop_limit,
                managed,
                other,
                router_lifetime,
                reachable_time,
                retrans_timer,
            } => {
                b[0] = kind::ROUTER_ADVERTISEMENT;
                b[4] = cur_hop_limit;
                b[5] = (u8::from(managed) << 7) | (u8::from(other) << 6);
                b[6..8].copy_from_slice(&router_lifetime.to_be_bytes());
                b[8..12].copy_from_slice(&reachable_time.to_be_bytes());
                b[12..16].copy_from_slice(&retrans_timer.to_be_bytes());
                16
            }
            Header::NeighborSolicitation { target } => {
                b[0] = kind::NEIGHBOR_SOLICITATION;
                b[8..24].copy_from_slice(&target.octets());
                24
            }
            Header::NeighborAdvertisement {
                router,
                solicited,
                overrides,
                target,
            } => {
                b[0] = kind::NEIGHBOR_ADVERTISEMENT;
                b[4] = (u8::from(router) << 7)
                    | (u8::from(solicited) << 6)
                    | (u8::from(overrides) << 5);
                b[8..24].copy_from_slice(&target.octets());
                24
            }
            Header::Redirect {
                target,
                destination,
            } => {
                b[0] = kind::REDIRECT;
                b[8..24].copy_from_slice(&target.octets());
                b[24..40].copy_from_slice(&destination.octets());
                40
            }
        };
        let total = length
            .checked_add(options.len())
            .filter(|n| *n <= MAX_MESSAGE)
            .ok_or(Error::Length)?;
        let mut sum = Checksum::new(envelope);
        for &byte in b.get(..length).ok_or(Error::Length)? {
            sum.push(byte);
        }
        for &byte in options {
            sum.push(byte);
        }
        b[2..4].copy_from_slice(&sum.finish(total)?.to_be_bytes());
        let mut parser = Message::new(envelope)?;
        let mut result = Ok(());
        for part in [b.get(..length).ok_or(Error::Length)?, options] {
            let mut piece = Piece::new(part);
            while !piece.is_empty() && result.is_ok() {
                parser.step(Time(0), &mut piece);
                if let Some(fed) = parser.next() {
                    result = match fed {
                        Ok(Fed::More(Event::Option(option))) => check_reserved(
                            option,
                            options,
                            parser.option_start,
                            parser.option_size,
                            length,
                        ),
                        Ok(_) => Ok(()),
                        Err(error) => Err(error),
                    };
                }
            }
        }
        result?;
        parser.end()?;
        Ok(Self {
            header: b,
            length,
            at: 0,
            options: PutBytes::new(options),
        })
    }
}

impl Emit for PutMessage<'_> {
    fn emit(&mut self, out: &mut [u8]) -> (usize, bool) {
        let count = self.length.saturating_sub(self.at).min(out.len());
        let end = self.at.saturating_add(count);
        if let (Some(from), Some(to)) = (self.header.get(self.at..end), out.get_mut(..count)) {
            to.copy_from_slice(from);
        }
        self.at = end;
        if self.at < self.length {
            return (count, false);
        }
        let (more, done) = self.options.emit(room(out, count));
        (count.saturating_add(more), done)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::drive::{emit_in, run, same_however_cut};
    use std::vec::Vec;
    fn envelope() -> Envelope {
        Envelope {
            source: Ipv6Addr::new(0xfe80, 0, 0, 0, 0, 0, 0, 1),
            destination: Ipv6Addr::new(0xfe80, 0, 0, 0, 0, 0, 0, 2),
            hop_limit: HOP_LIMIT,
        }
    }

    fn headers() -> Vec<Header> {
        let mut headers = vec![Header::RouterSolicitation];
        for high in [false, true] {
            headers.push(Header::RouterAdvertisement {
                cur_hop_limit: if high { 255 } else { 0 },
                managed: high,
                other: !high,
                router_lifetime: if high { u16::MAX } else { 0 },
                reachable_time: if high { u32::MAX } else { 0 },
                retrans_timer: 1000,
            });
            let target = if high {
                envelope().source
            } else {
                envelope().destination
            };
            headers.push(Header::NeighborSolicitation { target });
            headers.push(Header::NeighborAdvertisement {
                router: high,
                solicited: high,
                overrides: !high,
                target,
            });
            headers.push(Header::Redirect {
                target,
                destination: target,
            });
        }
        headers
    }

    fn options() -> Vec<NdOption> {
        vec![
            NdOption::SourceLinkLayer([2, 1, 2, 3, 4, 5]),
            NdOption::SourceLinkLayer([0xfe; 6]),
            NdOption::TargetLinkLayer([2, 6, 7, 8, 9, 10]),
            NdOption::TargetLinkLayer([0; 6]),
            NdOption::PrefixInformation(PrefixInformation {
                prefix_len: 64,
                on_link: true,
                autonomous: true,
                valid_lifetime: u32::MAX,
                preferred_lifetime: 600,
                prefix: Ipv6Addr::new(0x2001, 0xdb8, 1, 0, 0, 0, 0, 0),
            }),
            NdOption::PrefixInformation(PrefixInformation {
                prefix_len: 255,
                on_link: false,
                autonomous: false,
                valid_lifetime: 0,
                preferred_lifetime: u32::MAX,
                prefix: Ipv6Addr::UNSPECIFIED,
            }),
            NdOption::Mtu(1280),
            NdOption::Mtu(u32::MAX),
            NdOption::RedirectedHeader(Span { start: 0, end: 0 }),
            NdOption::RedirectedHeader(Span { start: 0, end: 40 }),
            NdOption::Unknown {
                kind: 0,
                data: Span { start: 1, end: 7 },
            },
            NdOption::Unknown {
                kind: 255,
                data: Span { start: 0, end: 14 },
            },
        ]
    }

    #[test]
    fn headers_options_and_checksums_survive_every_cut() -> Result<(), Error> {
        let mut encoded_options = Vec::new();
        for option in options() {
            encoded_options.extend(emit_in(PutOption::new(option, &[0; 64])?, 1));
        }
        for header in headers() {
            let bytes = emit_in(PutMessage::new(envelope(), header, &encoded_options)?, 1);
            let mut tree = crate::drive::Tree::default();
            assert!(
                fictionet_codec::view::read(&mut Message::new(envelope())?, &bytes, 0, &mut tree)?
                    == bytes.len()
            );
            tree.closed();
            let parser = Message::new(envelope())?;
            let found = same_however_cut(|| parser.clone(), &bytes)?;
            assert!(
                found
                    .iter()
                    .any(|fed| matches!(fed, Fed::More(Event::Header(value)) if *value == header))
            );
            assert!(
                found
                    .last()
                    .is_some_and(|fed| matches!(fed, Fed::Last(Event::End)))
            );
            assert!(
                found
                    .iter()
                    .filter(|fed| matches!(fed, Fed::More(Event::Option(_))))
                    .count()
                    == options().len()
            );
            let mut offset = bytes
                .len()
                .checked_sub(encoded_options.len())
                .ok_or(Error::Length)?;
            let mut actual = found.iter().filter_map(|fed| match fed {
                Fed::More(Event::Option(option)) => Some(*option),
                _ => None,
            });
            for mut expected in options() {
                let length = emit_in(PutOption::new(expected, &[0; 64])?, 7).len();
                let end = offset.checked_add(length).ok_or(Error::Length)?;
                match &mut expected {
                    NdOption::RedirectedHeader(span) => {
                        *span = Span {
                            start: offset.checked_add(8).ok_or(Error::Length)?,
                            end,
                        };
                    }
                    NdOption::Unknown { data, .. } => {
                        *data = Span {
                            start: offset.checked_add(2).ok_or(Error::Length)?,
                            end,
                        };
                    }
                    _ => {}
                }
                assert!(actual.next() == Some(expected));
                offset = end;
            }
            assert!(actual.next().is_none() && offset == bytes.len());
            let packet = pnet_packet::icmpv6::Icmpv6Packet::new(&bytes).ok_or(Error::Length)?;
            assert!(
                pnet_packet::icmpv6::checksum(&packet, &envelope().source, &envelope().destination)
                    == packet.get_checksum()
            );
            let mut changed = bytes.clone();
            let last = changed.last_mut().ok_or(Error::Length)?;
            *last ^= 1;
            assert!(run(Message::new(envelope())?, &[&changed]).is_err());
            for cut in 1..bytes.len() {
                let prefix = bytes.get(..cut).ok_or(Error::Length)?;
                assert!(run(Message::new(envelope())?, &[prefix]).is_err());
            }
        }
        Ok(())
    }

    #[test]
    fn pending_header_is_preserved_when_end_makes_the_final_event() -> Result<(), Error> {
        let bytes = emit_in(
            PutMessage::new(envelope(), Header::RouterSolicitation, &[])?,
            1,
        );
        let mut parser = Message::new(envelope())?;
        let mut piece = Piece::new(bytes.as_slice());
        parser.step(Time(0), &mut piece);
        let mut unread = Piece::new([1; 8]);
        assert!(parser.step(Time(0), &mut unread).is_none() && unread.start() == 0);
        parser.end()?;
        assert!(matches!(
            parser.next(),
            Some(Ok(Fed::More(Event::Header(Header::RouterSolicitation))))
        ));
        assert!(matches!(parser.next(), Some(Ok(Fed::Last(Event::End)))));
        assert!(parser.next().is_none());
        parser.reset();
        assert!(run(parser, &[&bytes]).is_ok());
        Ok(())
    }

    #[test]
    fn option_units_type_and_code_are_checked() -> Result<(), Error> {
        let bytes = emit_in(
            PutMessage::new(envelope(), Header::RouterSolicitation, &[])?,
            1,
        );
        for option_kind in [1, 2, 3, 4, 5, 255] {
            let mut changed = bytes.clone();
            changed.extend([option_kind, 0]);
            assert!(run(Message::new(envelope())?, &[&changed]).is_err());
        }
        for at in [0, 1] {
            let mut changed = bytes.clone();
            *changed.get_mut(at).ok_or(Error::Length)? = 255;
            assert!(run(Message::new(envelope())?, &[&changed]).is_err());
        }
        let mut invalid = envelope();
        invalid.hop_limit = 254;
        assert!(Message::new(invalid).is_err());
        Ok(())
    }

    #[test]
    fn reserved_fields_are_ignored_on_input_and_rejected_in_encoded_options() -> Result<(), Error> {
        let mut opts = emit_in(PutOption::new(NdOption::Mtu(1280), &[])?, 1);
        let original = emit_in(
            PutMessage::new(envelope(), Header::RouterSolicitation, &opts)?,
            1,
        );
        *opts.get_mut(2).ok_or(Error::Length)? = 255;
        assert!(PutMessage::new(envelope(), Header::RouterSolicitation, &opts).is_err());
        let mut changed = original.clone();
        *changed.get_mut(4).ok_or(Error::Length)? = 255;
        *changed.get_mut(10).ok_or(Error::Length)? = 255;
        changed.get_mut(2..4).ok_or(Error::Length)?.fill(0);
        let mut sum = Checksum::new(envelope());
        for byte in &changed {
            sum.push(*byte);
        }
        let checksum = sum.finish(changed.len())?;
        changed
            .get_mut(2..4)
            .ok_or(Error::Length)?
            .copy_from_slice(&checksum.to_be_bytes());
        assert!(
            run(Message::new(envelope())?, &[&changed])?
                == run(Message::new(envelope())?, &[&original])?
        );
        Ok(())
    }

    #[test]
    fn neighbor_discovery_address_constraints_are_enforced() -> Result<(), Error> {
        let mut env = envelope();
        env.source = Ipv6Addr::LOCALHOST;
        assert!(
            PutMessage::new(
                env,
                Header::RouterAdvertisement {
                    cur_hop_limit: 0,
                    managed: false,
                    other: false,
                    router_lifetime: 0,
                    reachable_time: 0,
                    retrans_timer: 0,
                },
                &[]
            )
            .is_err()
        );
        assert!(
            PutMessage::new(
                env,
                Header::Redirect {
                    target: env.destination,
                    destination: env.destination
                },
                &[]
            )
            .is_err()
        );
        assert!(
            PutMessage::new(
                envelope(),
                Header::NeighborSolicitation { target: ALL_NODES },
                &[]
            )
            .is_err()
        );
        env = envelope();
        env.destination = ALL_NODES;
        assert!(
            PutMessage::new(
                env,
                Header::NeighborAdvertisement {
                    router: false,
                    solicited: true,
                    overrides: false,
                    target: env.source,
                },
                &[]
            )
            .is_err()
        );
        env = envelope();
        env.source = Ipv6Addr::UNSPECIFIED;
        let target = env.destination;
        assert!(PutMessage::new(env, Header::NeighborSolicitation { target }, &[]).is_err());
        let octets = target.octets();
        let low = octets.get(13..).ok_or(Error::Length)?;
        let mut destination = [0xff, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0xff, 0, 0, 0];
        destination
            .get_mut(13..)
            .ok_or(Error::Length)?
            .copy_from_slice(low);
        env.destination = Ipv6Addr::from(destination);
        assert!(PutMessage::new(env, Header::NeighborSolicitation { target }, &[]).is_ok());
        let slla = emit_in(PutOption::new(NdOption::SourceLinkLayer([0; 6]), &[])?, 1);
        assert!(PutMessage::new(env, Header::NeighborSolicitation { target }, &slla).is_err());
        assert!(PutMessage::new(env, Header::RouterSolicitation, &slla).is_err());
        Ok(())
    }
}
