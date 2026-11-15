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

use fictionet_codec::view::{Name, Place, Value as ViewValue, View};

use core::net::Ipv6Addr;

use fictionet_codec::emit::{PutArray, PutBytes, room};
use fictionet_codec::parse::Span;
use fictionet_codec::{Emit, Fed, Parse};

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
        for byte in envelope
            .source
            .octets()
            .into_iter()
            .chain(envelope.destination.octets())
        {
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

/// A streaming reader for one ICMPv6 neighbor discovery message.
pub struct Message {
    envelope: Envelope,
    sum: Checksum,
    total: usize,
    header: [u8; 40],
    have: usize,
    need: usize,
    header_done: bool,
    option: [u8; 32],
    option_have: usize,
    option_size: usize,
    option_start: usize,
    done: bool,
}

impl Message {
    /// Starts a message carried by `envelope`. Feed only its ICMPv6 bytes.
    pub fn new(envelope: Envelope) -> Result<Self, Error> {
        if envelope.hop_limit != HOP_LIMIT {
            return Err(Error::HopLimit);
        }
        Ok(Self {
            envelope,
            sum: Checksum::new(envelope),
            total: 0,
            header: [0; 40],
            have: 0,
            need: 1,
            header_done: false,
            option: [0; 32],
            option_have: 0,
            option_size: 0,
            option_start: 0,
            done: false,
        })
    }
}

impl Parse for Message {
    type Out<'a> = Event;
    type Error = Error;

    fn feed(&mut self, input: &[u8]) -> Result<(usize, Fed<Event>), Error> {
        if self.done {
            return Ok((0, Fed::Nothing));
        }
        let mut used = 0usize;
        for &byte in input {
            self.total = self
                .total
                .checked_add(1)
                .filter(|n| *n <= MAX_MESSAGE)
                .ok_or(Error::Length)?;
            used = used.checked_add(1).ok_or(Error::Length)?;
            self.sum.push(byte);
            if !self.header_done {
                *self.header.get_mut(self.have).ok_or(Error::Length)? = byte;
                self.have = self.have.checked_add(1).ok_or(Error::Length)?;
                if self.have == 1 {
                    self.need = match byte {
                        kind::ROUTER_SOLICITATION => 8,
                        kind::ROUTER_ADVERTISEMENT => 16,
                        kind::NEIGHBOR_SOLICITATION | kind::NEIGHBOR_ADVERTISEMENT => 24,
                        kind::REDIRECT => 40,
                        _ => return Err(Error::Type),
                    };
                }
                if self.have == 2 && byte != 0 {
                    return Err(Error::Code);
                }
                if self.have != self.need {
                    continue;
                }
                let b = &self.header;
                let target =
                    Ipv6Addr::from(<[u8; 16]>::try_from(&b[8..24]).map_err(|_| Error::Cut)?);
                let header = match b[0] {
                    kind::ROUTER_SOLICITATION => Header::RouterSolicitation,
                    kind::ROUTER_ADVERTISEMENT => Header::RouterAdvertisement {
                        cur_hop_limit: b[4],
                        managed: b[5] & 0x80 != 0,
                        other: b[5] & 0x40 != 0,
                        router_lifetime: u16::from_be_bytes([b[6], b[7]]),
                        reachable_time: u32::from_be_bytes([b[8], b[9], b[10], b[11]]),
                        retrans_timer: u32::from_be_bytes([b[12], b[13], b[14], b[15]]),
                    },
                    kind::NEIGHBOR_SOLICITATION => Header::NeighborSolicitation { target },
                    kind::NEIGHBOR_ADVERTISEMENT => Header::NeighborAdvertisement {
                        router: b[4] & 0x80 != 0,
                        solicited: b[4] & 0x40 != 0,
                        overrides: b[4] & 0x20 != 0,
                        target,
                    },
                    kind::REDIRECT => Header::Redirect {
                        target,
                        destination: Ipv6Addr::from(
                            <[u8; 16]>::try_from(&b[24..40]).map_err(|_| Error::Cut)?,
                        ),
                    },
                    _ => return Err(Error::Type),
                };
                validate_header(header, self.envelope)?;
                self.header_done = true;
                return Ok((used, Fed::More(Event::Header(header))));
            }

            if self.option_have == 0 {
                self.option_start = self.total.checked_sub(1).ok_or(Error::Length)?;
            }
            if let Some(slot) = self.option.get_mut(self.option_have) {
                *slot = byte;
            }
            self.option_have = self.option_have.checked_add(1).ok_or(Error::Length)?;
            if self.option_have == 2 {
                let (kind, units) = (self.option[0], self.option[1]);
                if units == 0
                    || match kind {
                        option::SOURCE_LINK_LAYER | option::TARGET_LINK_LAYER | option::MTU => {
                            units != 1
                        }
                        option::PREFIX_INFORMATION => units != 4,
                        _ => false,
                    }
                {
                    return Err(Error::OptionLength);
                }
                self.option_size = usize::from(units) * 8;
            }
            if self.option_have < 2 || self.option_have != self.option_size {
                continue;
            }
            let b = &self.option;
            let data = Span {
                start: self.option_start.checked_add(2).ok_or(Error::Length)?,
                end: self.total,
            };
            let option = match b[0] {
                option::SOURCE_LINK_LAYER => {
                    if self.envelope.source.is_unspecified()
                        && matches!(
                            self.header[0],
                            kind::ROUTER_SOLICITATION | kind::NEIGHBOR_SOLICITATION
                        )
                    {
                        return Err(Error::SourceLinkLayer);
                    }
                    NdOption::SourceLinkLayer([b[2], b[3], b[4], b[5], b[6], b[7]])
                }
                option::TARGET_LINK_LAYER => {
                    NdOption::TargetLinkLayer([b[2], b[3], b[4], b[5], b[6], b[7]])
                }
                option::PREFIX_INFORMATION => NdOption::PrefixInformation(PrefixInformation {
                    prefix_len: b[2],
                    on_link: b[3] & 0x80 != 0,
                    autonomous: b[3] & 0x40 != 0,
                    valid_lifetime: u32::from_be_bytes([b[4], b[5], b[6], b[7]]),
                    preferred_lifetime: u32::from_be_bytes([b[8], b[9], b[10], b[11]]),
                    prefix: Ipv6Addr::from(
                        <[u8; 16]>::try_from(&b[16..32]).map_err(|_| Error::Cut)?,
                    ),
                }),
                option::REDIRECTED_HEADER => NdOption::RedirectedHeader(Span {
                    start: self.option_start.checked_add(8).ok_or(Error::Length)?,
                    end: self.total,
                }),
                option::MTU => NdOption::Mtu(u32::from_be_bytes([b[4], b[5], b[6], b[7]])),
                kind => NdOption::Unknown { kind, data },
            };
            self.option_have = 0;
            return Ok((used, Fed::More(Event::Option(option))));
        }
        Ok((used, Fed::Nothing))
    }

    fn end(&mut self) -> Result<Option<Event>, Error> {
        if self.done {
            return Ok(None);
        }
        if !self.header_done || self.option_have != 0 {
            return Err(Error::Cut);
        }
        if self.sum.finish(self.total)? != 0 {
            return Err(Error::Checksum);
        }
        self.done = true;
        Ok(Some(Event::End))
    }

    fn reset(&mut self) {
        self.sum = Checksum::new(self.envelope);
        self.total = 0;
        self.header = [0; 40];
        self.have = 0;
        self.need = 1;
        self.header_done = false;
        self.option_have = 0;
        self.option_size = 0;
        self.option_start = 0;
        self.done = false;
    }

    fn show<V: View>(&self, found: &Self::Out<'_>, place: Place<'_>, view: &mut V) {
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
                        place.at,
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
        for &byte in b.get(..length).ok_or(Error::Length)?.iter().chain(options) {
            sum.push(byte);
        }
        b[2..4].copy_from_slice(&sum.finish(total)?.to_be_bytes());
        let mut parser = Message::new(envelope)?;
        for mut part in [b.get(..length).ok_or(Error::Length)?, options] {
            while !part.is_empty() {
                let (used, fed) = parser.feed(part)?;
                if let Fed::More(Event::Option(option)) = fed {
                    let start = parser
                        .option_start
                        .checked_sub(length)
                        .ok_or(Error::Length)?;
                    let end = start.checked_add(parser.option_size).ok_or(Error::Length)?;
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
                        return Err(Error::Reserved);
                    }
                }
                part = part.get(used..).ok_or(Error::Length)?;
            }
        }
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
    use pnet_packet::Packet;
    use pnet_packet::icmpv6::{self, Icmpv6Packet, ndp};
    use std::vec::Vec;

    use super::*;
    use crate::drive::{Token, emit_in, run, same_however_cut};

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

    fn option_bytes(option: NdOption, data: &[u8]) -> Vec<u8> {
        let bytes = emit_in(PutOption::new(option, data).expect("an option"), 4096);
        for room in [1, 2, 7] {
            assert_eq!(
                emit_in(PutOption::new(option, data).expect("an option"), room),
                bytes
            );
        }
        bytes
    }

    fn written(envelope: Envelope, header: Header, options: &[u8]) -> Vec<u8> {
        let bytes = emit_in(
            PutMessage::new(envelope, header, options).expect("a message"),
            4096,
        );
        for room in [1, 2, 7] {
            assert_eq!(
                emit_in(
                    PutMessage::new(envelope, header, options).expect("a message"),
                    room
                ),
                bytes
            );
        }
        bytes
    }

    fn events(bytes: &[u8], envelope: Envelope) -> Result<Vec<Event>, Error> {
        let mut parser = Message::new(envelope)?;
        let mut events = Vec::new();
        let mut rest = bytes;
        while !rest.is_empty() {
            let (used, fed) = parser.feed(rest)?;
            if let Some(event) = fed.found() {
                events.push(event);
            }
            rest = &rest[used..];
        }
        if let Some(event) = parser.end()? {
            events.push(event);
        }
        Ok(events)
    }

    fn resign(bytes: &mut [u8], envelope: Envelope) {
        let packet = Icmpv6Packet::new(bytes).expect("ICMPv6");
        let checksum = icmpv6::checksum(
            &packet,
            &envelope.source.octets().into(),
            &envelope.destination.octets().into(),
        );
        bytes[2..4].copy_from_slice(&checksum.to_be_bytes());
    }

    #[test]
    fn ndp_messages_and_options_round_trip_at_every_cut_and_in_every_room() {
        let backing: Vec<u8> = (0..40).collect();
        for header in headers() {
            for option in options() {
                let encoded = option_bytes(option, &backing);
                let bytes = written(envelope(), header, &encoded);
                let found = events(&bytes, envelope()).expect("a message");
                assert_eq!(found.first(), Some(&Event::Header(header)));
                assert_eq!(found.last(), Some(&Event::End));
                let Event::Option(parsed) = found[1] else {
                    panic!("an option");
                };
                match (option, parsed) {
                    (NdOption::RedirectedHeader(original), NdOption::RedirectedHeader(parsed))
                    | (
                        NdOption::Unknown { data: original, .. },
                        NdOption::Unknown { data: parsed, .. },
                    ) => {
                        assert_eq!(original.of(&backing), parsed.of(&bytes));
                    }
                    (original, parsed) => assert_eq!(original, parsed),
                }
                same_however_cut(
                    || Message::new(envelope()).expect("an envelope"),
                    &bytes,
                    |_, _, out, _, tokens| tokens.push(Token::Mark(format!("{out:?}"))),
                )
                .expect("a message however cut");
            }
            let bytes = written(envelope(), header, &[]);
            assert_eq!(
                events(&bytes, envelope()).expect("no options"),
                [Event::Header(header), Event::End]
            );
        }
        let bytes = written(envelope(), Header::RouterSolicitation, &[]);
        let mut parser = Message::new(envelope()).expect("an envelope");
        let joined = run(&mut parser, &[&bytes, &bytes], |_, _, event, _, tokens| {
            tokens.push(Token::Mark(format!("{event:?}")));
        });
        // Each ICMPv6 message is bounded by its IPv6 payload, not by its type.
        assert!(joined.is_err());
        parser.reset();
        assert!(run(&mut parser, &[&bytes], |_, _, _, _, _| {}).is_ok());
    }

    #[test]
    fn ndp_agrees_with_pnet_on_every_header_and_option_length() {
        let backing = [0x35; 40];
        for header in headers() {
            for option in options() {
                let encoded = option_bytes(option, &backing);
                let bytes = written(envelope(), header, &encoded);
                let packet = Icmpv6Packet::new(&bytes).expect("ICMPv6");
                assert_eq!(
                    icmpv6::checksum(
                        &packet,
                        &envelope().source.octets().into(),
                        &envelope().destination.octets().into()
                    ),
                    packet.get_checksum()
                );
                let (kind, other_options) = match header {
                    Header::RouterSolicitation => {
                        let other = ndp::RouterSolicitPacket::new(&bytes).expect("a solicitation");
                        assert_eq!(other.get_reserved(), 0);
                        (kind::ROUTER_SOLICITATION, other.get_options())
                    }
                    Header::RouterAdvertisement {
                        cur_hop_limit,
                        managed,
                        other,
                        router_lifetime,
                        reachable_time,
                        retrans_timer,
                    } => {
                        let packet =
                            ndp::RouterAdvertPacket::new(&bytes).expect("an advertisement");
                        assert_eq!(packet.get_hop_limit(), cur_hop_limit);
                        assert_eq!(packet.get_flags() & 0x80 != 0, managed);
                        assert_eq!(packet.get_flags() & 0x40 != 0, other);
                        assert_eq!(packet.get_lifetime(), router_lifetime);
                        assert_eq!(packet.get_reachable_time(), reachable_time);
                        assert_eq!(packet.get_retrans_time(), retrans_timer);
                        (kind::ROUTER_ADVERTISEMENT, packet.get_options())
                    }
                    Header::NeighborSolicitation { target } => {
                        let other =
                            ndp::NeighborSolicitPacket::new(&bytes).expect("a solicitation");
                        assert_eq!(other.get_target_addr().octets(), target.octets());
                        (kind::NEIGHBOR_SOLICITATION, other.get_options())
                    }
                    Header::NeighborAdvertisement {
                        router,
                        solicited,
                        overrides,
                        target,
                    } => {
                        let other =
                            ndp::NeighborAdvertPacket::new(&bytes).expect("an advertisement");
                        assert_eq!(other.get_target_addr().octets(), target.octets());
                        assert_eq!(other.get_flags() & 0x80 != 0, router);
                        assert_eq!(other.get_flags() & 0x40 != 0, solicited);
                        assert_eq!(other.get_flags() & 0x20 != 0, overrides);
                        (kind::NEIGHBOR_ADVERTISEMENT, other.get_options())
                    }
                    Header::Redirect {
                        target,
                        destination,
                    } => {
                        let other = ndp::RedirectPacket::new(&bytes).expect("a redirect");
                        assert_eq!(other.get_target_addr().octets(), target.octets());
                        assert_eq!(other.get_dest_addr().octets(), destination.octets());
                        (kind::REDIRECT, other.get_options())
                    }
                };
                assert_eq!(packet.get_icmpv6_type().0, kind);
                assert_eq!(packet.get_icmpv6_code().0, 0);
                let other = other_options.first().expect("an option");
                assert_eq!(other_options.len(), 1);
                assert_eq!(usize::from(other.length) * 8, encoded.len());
                assert_eq!(other.data.len() + 2, encoded.len());
                let raw = ndp::NdpOptionPacket::new(&encoded).expect("an independent option");
                assert_eq!(raw.get_option_type(), other.option_type);
                assert_eq!(raw.payload(), other.data);
                match option {
                    NdOption::SourceLinkLayer(mac) | NdOption::TargetLinkLayer(mac) => {
                        assert_eq!(other.data, mac)
                    }
                    NdOption::Mtu(mtu) => assert_eq!(
                        u32::from_be_bytes(other.data[2..6].try_into().expect("MTU")),
                        mtu
                    ),
                    NdOption::PrefixInformation(prefix) => {
                        assert_eq!(other.data[0], prefix.prefix_len);
                        assert_eq!(other.data[1] & 0x80 != 0, prefix.on_link);
                        assert_eq!(other.data[1] & 0x40 != 0, prefix.autonomous);
                        assert_eq!(&other.data[14..30], &prefix.prefix.octets());
                    }
                    NdOption::RedirectedHeader(span) => {
                        assert_eq!(&other.data[6..], span.of(&backing).expect("data"))
                    }
                    NdOption::Unknown { kind, data } => {
                        assert_eq!(other.option_type.0, kind);
                        assert_eq!(other.data, data.of(&backing).expect("data"));
                    }
                }
            }
        }
    }

    #[test]
    fn ndp_checksum_covers_all_message_octets_and_both_ipv6_addresses() {
        let encoded = option_bytes(
            NdOption::Unknown {
                kind: 99,
                data: Span { start: 0, end: 14 },
            },
            &[1; 14],
        );
        for header in headers() {
            let bytes = written(envelope(), header, &encoded);
            for at in 0..bytes.len() {
                let mut corrupt = bytes.clone();
                corrupt[at] ^= 1;
                assert!(events(&corrupt, envelope()).is_err());
            }
            let mut changed = envelope();
            changed.source = Ipv6Addr::new(0xfe80, 0, 0, 0, 0, 0, 0, 3);
            assert!(events(&bytes, changed).is_err());
            changed = envelope();
            changed.destination = changed.source;
            assert!(events(&bytes, changed).is_err());
        }
    }

    #[test]
    fn ndp_reserved_header_fields_are_zero_on_send_and_ignored_on_receipt() {
        for header in headers() {
            let mut bytes = written(envelope(), header, &[]);
            let positions: Vec<usize> = match header {
                Header::RouterSolicitation
                | Header::NeighborSolicitation { .. }
                | Header::Redirect { .. } => (4..8).collect(),
                Header::RouterAdvertisement { .. } => {
                    assert_eq!(bytes[5] & 0x3f, 0);
                    bytes[5] |= 0x3f;
                    Vec::new()
                }
                Header::NeighborAdvertisement { .. } => {
                    assert_eq!(bytes[4] & 0x1f, 0);
                    bytes[4] |= 0x1f;
                    (5..8).collect()
                }
            };
            for at in positions {
                assert_eq!(bytes[at], 0);
                bytes[at] = 0xff;
            }
            resign(&mut bytes, envelope());
            assert_eq!(
                events(&bytes, envelope()).expect("ignored reserved bits"),
                [Event::Header(header), Event::End]
            );
        }
    }

    #[test]
    fn ndp_reserved_option_fields_are_zero_on_send_and_ignored_on_receipt() {
        let backing = [0x35; 40];
        for option in options() {
            let mut encoded = option_bytes(option, &backing);
            let positions: Vec<usize> = match option {
                NdOption::PrefixInformation(_) => {
                    assert_eq!(encoded[3] & 0x3f, 0);
                    encoded[3] |= 0x3f;
                    (12..16).collect()
                }
                NdOption::RedirectedHeader(_) => (2..8).collect(),
                NdOption::Mtu(_) => (2..4).collect(),
                _ => continue,
            };
            for at in positions {
                assert_eq!(encoded[at], 0);
                encoded[at] = 0xff;
            }
            assert!(PutMessage::new(envelope(), Header::RouterSolicitation, &encoded).is_err());
            let mut bytes = written(envelope(), Header::RouterSolicitation, &[]);
            bytes.extend(encoded);
            resign(&mut bytes, envelope());
            let found = events(&bytes, envelope()).expect("ignored reserved bits");
            if let Event::Option(parsed) = found[1] {
                match (option, parsed) {
                    (NdOption::RedirectedHeader(before), NdOption::RedirectedHeader(after)) => {
                        assert_eq!(before.of(&backing), after.of(&bytes))
                    }
                    (before, after) => assert_eq!(before, after),
                }
            } else {
                panic!("an option");
            }
        }
    }

    #[test]
    fn ndp_type_code_and_option_lengths_are_checked() {
        let mut bytes = written(envelope(), Header::RouterSolicitation, &[]);
        for kind in [0, 1, 132, 138, 255] {
            bytes[0] = kind;
            assert_eq!(events(&bytes, envelope()).err(), Some(Error::Type));
        }
        bytes[0] = kind::ROUTER_SOLICITATION;
        for code in 1..=u8::MAX {
            bytes[1] = code;
            assert_eq!(events(&bytes, envelope()).err(), Some(Error::Code));
        }
        for kind in 0..=u8::MAX {
            assert!(PutMessage::new(envelope(), Header::RouterSolicitation, &[kind, 0]).is_err());
        }
        for kind in [
            option::SOURCE_LINK_LAYER,
            option::TARGET_LINK_LAYER,
            option::MTU,
            option::PREFIX_INFORMATION,
        ] {
            let required = if kind == option::PREFIX_INFORMATION {
                4
            } else {
                1
            };
            for units in 1..=u8::MAX {
                if units != required {
                    let mut options = vec![0; usize::from(units) * 8];
                    options[0] = kind;
                    options[1] = units;
                    assert!(
                        PutMessage::new(envelope(), Header::RouterSolicitation, &options).is_err()
                    );
                }
            }
        }
        for end in [1, 7, 9, 2040] {
            let backing = vec![0; end];
            assert!(
                PutOption::new(NdOption::RedirectedHeader(Span { start: 0, end }), &backing)
                    .is_err()
            );
        }
        assert!(
            PutOption::new(
                NdOption::Unknown {
                    kind: 1,
                    data: Span { start: 0, end: 6 }
                },
                &[0; 6]
            )
            .is_err()
        );
        assert!(
            PutOption::new(NdOption::RedirectedHeader(Span { start: 1, end: 0 }), &[]).is_err()
        );
    }

    #[test]
    fn ndp_hop_limit_and_router_sources_are_checked() {
        for hop_limit in 0..HOP_LIMIT {
            assert!(
                Message::new(Envelope {
                    hop_limit,
                    ..envelope()
                })
                .is_err()
            );
            assert!(
                PutMessage::new(
                    Envelope {
                        hop_limit,
                        ..envelope()
                    },
                    Header::RouterSolicitation,
                    &[]
                )
                .is_err()
            );
        }
        for header in headers().into_iter().filter(|h| {
            matches!(
                h,
                Header::RouterAdvertisement { .. } | Header::Redirect { .. }
            )
        }) {
            let bytes = written(envelope(), header, &[]);
            for source in [Ipv6Addr::UNSPECIFIED, Ipv6Addr::LOCALHOST, ALL_NODES] {
                let envelope = Envelope {
                    source,
                    ..envelope()
                };
                assert!(PutMessage::new(envelope, header, &[]).is_err());
                assert_eq!(events(&bytes, envelope).err(), Some(Error::Source));
            }
        }
    }

    #[test]
    fn ndp_unspecified_sources_omit_source_link_layer_and_use_solicited_node() {
        let target = envelope().destination;
        let mut e = Envelope {
            source: Ipv6Addr::UNSPECIFIED,
            destination: ALL_ROUTERS,
            ..envelope()
        };
        let source_option = option_bytes(NdOption::SourceLinkLayer([2; 6]), &[]);
        assert!(PutMessage::new(e, Header::RouterSolicitation, &source_option).is_err());
        assert!(PutMessage::new(e, Header::RouterSolicitation, &[]).is_ok());
        let header = Header::NeighborSolicitation { target };
        assert!(PutMessage::new(e, header, &[]).is_err());
        e.destination = Ipv6Addr::new(0xff02, 0, 0, 0, 0, 1, 0xff00, 2);
        let bytes = written(e, header, &[]);
        assert!(events(&bytes, e).is_ok());
        assert!(PutMessage::new(e, header, &source_option).is_err());
        let mut bytes = bytes;
        bytes.extend(source_option);
        resign(&mut bytes, e);
        assert_eq!(events(&bytes, e).err(), Some(Error::SourceLinkLayer));
    }

    #[test]
    fn ndp_neighbor_targets_are_not_multicast_and_multicast_replies_are_unsolicited() {
        for target in [ALL_NODES, ALL_ROUTERS] {
            for header in [
                Header::NeighborSolicitation { target },
                Header::NeighborAdvertisement {
                    router: false,
                    solicited: false,
                    overrides: false,
                    target,
                },
            ] {
                assert!(PutMessage::new(envelope(), header, &[]).is_err());
            }
        }
        let mut header = Header::NeighborAdvertisement {
            router: true,
            solicited: true,
            overrides: true,
            target: envelope().source,
        };
        let e = Envelope {
            destination: ALL_NODES,
            ..envelope()
        };
        assert!(PutMessage::new(e, header, &[]).is_err());
        if let Header::NeighborAdvertisement {
            ref mut solicited, ..
        } = header
        {
            *solicited = false;
        }
        assert!(PutMessage::new(e, header, &[]).is_ok());
    }

    #[test]
    fn ndp_redirect_target_is_link_local_or_the_unicast_destination() {
        let global = Ipv6Addr::new(0x2001, 0xdb8, 0, 0, 0, 0, 0, 1);
        assert!(
            PutMessage::new(
                envelope(),
                Header::Redirect {
                    target: global,
                    destination: envelope().destination
                },
                &[]
            )
            .is_err()
        );
        assert!(
            PutMessage::new(
                envelope(),
                Header::Redirect {
                    target: global,
                    destination: global
                },
                &[]
            )
            .is_ok()
        );
        assert!(
            PutMessage::new(
                envelope(),
                Header::Redirect {
                    target: envelope().source,
                    destination: global
                },
                &[]
            )
            .is_ok()
        );
        assert!(
            PutMessage::new(
                envelope(),
                Header::Redirect {
                    target: envelope().source,
                    destination: ALL_NODES
                },
                &[]
            )
            .is_err()
        );
    }

    #[test]
    fn ndp_truncated_headers_and_options_fail_and_total_length_is_bounded() {
        let encoded = option_bytes(NdOption::Mtu(1500), &[]);
        for header in headers() {
            let plain = written(envelope(), header, &[]);
            for cut in 0..plain.len() {
                assert!(events(&plain[..cut], envelope()).is_err());
            }
            let bytes = written(envelope(), header, &encoded);
            for cut in plain.len() + 1..bytes.len() {
                assert!(events(&bytes[..cut], envelope()).is_err());
            }
        }
        let data = vec![0; 2038];
        let option = option_bytes(
            NdOption::Unknown {
                kind: 99,
                data: Span {
                    start: 0,
                    end: data.len(),
                },
            },
            &data,
        );
        let mut options = option.repeat(32);
        let data = [0; 238];
        options.extend(option_bytes(
            NdOption::Unknown {
                kind: 99,
                data: Span {
                    start: 0,
                    end: data.len(),
                },
            },
            &data,
        ));
        let bytes = emit_in(
            PutMessage::new(envelope(), Header::RouterSolicitation, &options)
                .expect("largest message"),
            4096,
        );
        assert!(events(&bytes, envelope()).is_ok());
        options.extend_from_slice(&encoded);
        assert!(PutMessage::new(envelope(), Header::RouterSolicitation, &options).is_err());
        let mut oversized = bytes;
        oversized.extend(encoded);
        assert_eq!(events(&oversized, envelope()).err(), Some(Error::Length));
    }
}
