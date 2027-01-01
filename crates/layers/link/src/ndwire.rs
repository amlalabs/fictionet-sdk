//! Neighbor Discovery messages on the wire, read in place from an IPv6
//! packet and written behind its header, through the proved codec of
//! `fictionet-proto-link` (RFC 4861 sections 4, 6.1, 7.1 and 8.1).

use fictionet_codec::parse::Feed;
use fictionet_codec::parse::{Borrowed, Fed};
use fictionet_codec::{emit::Emit, parse::Parse};
use fictionet_core::Piece;
use fictionet_proto_link::ndp;

use crate::nd::{Dest6, Neighbour6, Own, OwnState, Router6, first_hop_router_in, own_in};

/// The IPv6 fixed header.
pub const IPV6_HEADER: usize = 40;
/// `ICMPv6`'s next-header value.
const ICMP6: u8 = 58;
/// Hop-by-Hop Options.
const HOP_BY_HOP: u8 = 0;
/// Routing.
const ROUTING: u8 = 43;
/// Destination Options.
const DESTINATION: u8 = 60;

/// Big-endian 128 bits at `at`.
#[must_use]
pub const fn be128(b: &[u8], at: usize) -> u128 {
    let mut value = 0u128;
    let mut i = 0;
    while i < 16 {
        value = (value << 8) | (b[at + i] as u128);
        i += 1;
    }
    value
}

/// Where a Neighbor Discovery message lies in an IPv6 packet, and the IPv6
/// fields its checks read.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Envelope {
    /// Source Address.
    pub source: u128,
    /// Destination Address.
    pub destination: u128,
    /// Hop Limit.
    pub hop_limit: u8,
    /// Where the message starts.
    pub start: usize,
    /// Where the packet ends (forty octets and the Payload Length).
    pub end: usize,
}

/// No Next Header (RFC 8200 section 4.7): where the walk stops on a
/// header this link does not pass.
const NO_NEXT: u8 = 59;

/// Whether `next` is an extension header the walk passes.
const fn passed(next: u8) -> bool {
    (next == HOP_BY_HOP) | (next == DESTINATION) | (next == ROUTING)
}

/// Whether every option in the Options area `p[at..end]` of a Hop-by-Hop or
/// Destination Options header fits in it and is one to skip over (RFC 8200
/// section 4.2): Pad1 is one octet of zero; any other option is a type, a
/// length and that many octets of data, and its type's two highest-order
/// bits are the action for a node that does not recognize it. This link
/// recognizes Pad1 and `PadN` alone, both with action 00; under any other
/// action the packet is discarded, and the Parameter Problem the RFC asks
/// for is IP's to send.
const fn options_skip(p: &[u8], at: usize, end: usize) -> bool {
    let mut at = at;
    while at < end {
        let kind = p[at];
        if kind == 0 {
            at += 1;
        } else {
            if kind >> 6 != 0 {
                return false;
            }
            if end - at < 2 {
                return false;
            }
            let length = p[at + 1] as usize;
            if end - at - 2 < length {
                return false;
            }
            at += 2 + length;
        }
    }
    true
}

/// One extension header passed on the way to the message (RFC 8200
/// section 4): the next header's type and where it starts, or `NO_NEXT`
/// when the packet carries no Neighbor Discovery message this link takes.
const fn skip(p: &[u8], end: usize, next: u8, at: usize) -> (u8, usize) {
    if (next == HOP_BY_HOP) & (at != IPV6_HEADER) {
        return (NO_NEXT, at);
    }
    if end - at < 8 {
        return (NO_NEXT, at);
    }
    let length = 8 * (p[at + 1] as usize + 1);
    if end - at < length {
        return (NO_NEXT, at);
    }
    if next == ROUTING {
        if p[at + 3] != 0 {
            return (NO_NEXT, at);
        }
    } else if !options_skip(p, at + 2, at + length) {
        return (NO_NEXT, at);
    }
    (p[at], at + length)
}

/// The Neighbor Discovery message of the IPv6 packet `p`.
///
/// It is an `ICMPv6` message of a Neighbor Discovery type (RFC 4861
/// section 4), directly
/// after the fixed header or behind Hop-by-Hop, Destination Options and
/// Routing headers with no segments left. `None` for any other packet,
/// which goes to IP.
#[must_use]
pub const fn envelope(p: &[u8]) -> Option<Envelope> {
    if p.len() < IPV6_HEADER {
        return None;
    }
    let mut next = p[6];
    if (next != ICMP6) & (next != HOP_BY_HOP) & (next != DESTINATION) & (next != ROUTING) {
        return None;
    }
    if p[0] >> 4 != 6 {
        return None;
    }
    let size = ((p[4] as usize) << 8) | (p[5] as usize);
    if p.len() - IPV6_HEADER < size {
        return None;
    }
    let end = IPV6_HEADER + size;
    let mut at = IPV6_HEADER;
    while passed(next) {
        let (n, a) = skip(p, end, next, at);
        next = n;
        at = a;
    }
    if (next != ICMP6) | (at >= end) {
        return None;
    }
    let kind = p[at];
    if (kind < ndp::kind::ROUTER_SOLICITATION) | (kind > ndp::kind::REDIRECT) {
        return None;
    }
    Some(Envelope {
        source: be128(p, 8),
        destination: be128(p, 24),
        hop_limit: p[7],
        start: at,
        end,
    })
}

/// The interface as the codec's checks ask about it (RFC 4861 section 8.1).
///
/// Reports the role, assigned and tentative addresses, no proxied ones,
/// first-hop routers verified against the Default Router List and Neighbor
/// Cache, and the configured MTU `max_mtu`.
pub struct View<'a> {
    pub(crate) role: ndp::Role,
    /// The configured MTU (RFC 2464 section 2).
    pub(crate) max_mtu: u32,
    /// The interface's addresses held.
    pub own: &'a [Own],
    /// The Destination Cache.
    pub dests: &'a [Dest6],
    /// The Neighbor Cache.
    pub cache: &'a [Neighbour6],
    /// The Default Router List.
    pub routers: &'a [Router6],
}

impl ndp::ReceiverView for View<'_> {
    fn role(&self) -> ndp::Role {
        self.role
    }
    fn valid(&self, target: u128) -> bool {
        own_in(self.own, target, OwnState::Assigned)
    }
    fn proxied(&self, _: u128) -> bool {
        false
    }
    fn tentative(&self, target: u128) -> bool {
        own_in(self.own, target, OwnState::Tentative)
    }
    fn first_hop(&self, destination: u128) -> Option<u128> {
        first_hop_router_in(self.dests, self.cache, self.routers, destination)
    }
    fn configured_mtu(&self) -> Option<u32> {
        Some(self.max_mtu)
    }
}

/// A valid message, as the codec gave it: its fixed fields and the options
/// a host uses (RFC 4861 sections 4 and 9). Of several options of a kind
/// the first link-layer address is kept, and the last MTU.
#[derive(Clone, Copy, Debug)]
pub struct Read {
    /// The fixed fields.
    pub header: ndp::Header,
    /// The Source Link-Layer Address option.
    pub slla: Option<[u8; 6]>,
    /// The Target Link-Layer Address option.
    pub tlla: Option<[u8; 6]>,
    /// The MTU option's value; zero for none.
    pub mtu: u32,
    /// The six octets of the first Nonce option when its body is six octets
    /// (RFC 7527 section 4.1; as Linux reads it, `ndisc_recv_ns`); zero
    /// otherwise.
    pub nonce: u64,
}

/// The fields gathered from the codec's events so far.
struct Gathered {
    header: Option<ndp::Header>,
    slla: Option<[u8; 6]>,
    tlla: Option<[u8; 6]>,
    mtu: u32,
    /// Where the first Nonce option's data starts and ends in the message;
    /// zero and zero for none (an option's data never starts at zero).
    nonce_start: usize,
    nonce_end: usize,
}

/// Feeds the parser what `input` holds until it gives an event, and takes
/// that event into `got`. False when the message is refused.
fn parse_step(
    parser: &mut ndp::Message<View<'_>>,
    input: &mut Piece<Borrowed<'_>>,
    got: &mut Gathered,
) -> bool {
    parser.feed(input);
    match parser.next() {
        Some(Ok(Fed::More(event) | Fed::Last(event))) => {
            gather(got, event);
            true
        }
        Some(Err(_)) => false,
        None => true,
    }
}

/// One event's fields into `got`.
#[allow(
    clippy::collapsible_match,
    reason = "a guarded arm is a guarded join, after which Charon copies the rest of the function"
)]
const fn gather(got: &mut Gathered, event: ndp::Event) {
    match event {
        ndp::Event::Header(header) => got.header = Some(header),
        ndp::Event::Option(option) => match option {
            ndp::NdOption::SourceLinkLayer(link) => {
                if got.slla.is_none() {
                    got.slla = Some(link);
                }
            }
            ndp::NdOption::TargetLinkLayer(link) => {
                if got.tlla.is_none() {
                    got.tlla = Some(link);
                }
            }
            ndp::NdOption::Mtu(mtu) => got.mtu = mtu,
            ndp::NdOption::Unknown { kind, data } => {
                if (kind == ndp::option::NONCE) & (got.nonce_start == 0) {
                    got.nonce_start = data.start;
                    got.nonce_end = data.end;
                }
            }
            _ => {}
        },
        ndp::Event::End => {}
    }
}

/// Decodes the ND message that `envelope` locates in `p`.
///
/// Checks the message against `own`, Destination Cache `dests`, Neighbor Cache
/// `cache`, and Default Router List `routers`, with `max_mtu` the configured
/// MTU above which an MTU option is ignored; returns `None` on discard.
#[must_use]
pub fn read(
    p: &[u8],
    envelope: &Envelope,
    own: &[Own],
    dests: &[Dest6],
    cache: &[Neighbour6],
    routers: &[Router6],
    max_mtu: u32,
) -> Option<Read> {
    read_as(
        p,
        envelope,
        View {
            role: ndp::Role::Host,
            max_mtu,
            own,
            dests,
            cache,
            routers,
        },
    )
}

/// Check the message for the receiving interface's role.
pub(crate) fn read_as(p: &[u8], envelope: &Envelope, view: View<'_>) -> Option<Read> {
    let codec = ndp::Envelope {
        source: envelope.source,
        destination: envelope.destination,
        hop_limit: envelope.hop_limit,
        extension_length: envelope.start - IPV6_HEADER,
        security_overhead: 0,
        checksum_destination: None,
    };
    let Ok(mut parser) = ndp::Message::receiving(codec, view) else {
        return None;
    };
    let icmp = &p[envelope.start..envelope.end];
    let mut input = Piece::new(Borrowed(icmp));
    let mut got = Gathered {
        header: None,
        slla: None,
        tlla: None,
        mtu: 0,
        nonce_start: 0,
        nonce_end: 0,
    };
    let mut valid = true;
    while valid & !input.is_empty() {
        valid = parse_step(&mut parser, &mut input, &mut got);
    }
    if !valid {
        return None;
    }
    let Ok(()) = parser.end() else {
        return None;
    };
    let Some(Ok(Fed::Last(ndp::Event::End))) = parser.next() else {
        return None;
    };
    let nonce = nonce_at(icmp, got.nonce_start, got.nonce_end);
    match got.header {
        Some(header) => Some(Read {
            header,
            slla: got.slla,
            tlla: got.tlla,
            mtu: got.mtu,
            nonce,
        }),
        None => None,
    }
}

/// The nonce whose data lies at `start..end` of `message`, as a big-endian
/// number, when its body is six octets; zero otherwise. Longer Nonce bodies
/// (RFC 3971 section 5.3.2) are not rejected and yield zero here.
const fn nonce_at(message: &[u8], start: usize, end: usize) -> u64 {
    if (start == 0) | (end < start) | (end > message.len()) {
        return 0;
    }
    if end - start != 6 {
        return 0;
    }
    u64::from_be_bytes([
        0,
        0,
        message[start],
        message[start + 1],
        message[start + 2],
        message[start + 3],
        message[start + 4],
        message[start + 5],
    ])
}

/// Which option a message this host sends carries.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LinkOption {
    /// None.
    Nothing,
    /// The Source Link-Layer Address (type 1).
    Source,
    /// The Target Link-Layer Address (type 2).
    Target,
    /// A six-octet Nonce (type 14, RFC 7527
    /// section 4.1).
    Nonce,
}

/// A message this host owes: its fixed fields, its IPv6 addresses, the
/// link address its frame goes to, and its option.
#[derive(Clone, Copy, Debug)]
pub struct NdOut {
    /// The fixed fields.
    pub header: ndp::Header,
    /// The IPv6 source.
    pub source: u128,
    /// The IPv6 destination.
    pub destination: u128,
    /// The frame's destination.
    pub to: [u8; 6],
    /// The option carried by the message, if any.
    pub option: LinkOption,
    /// When an anycast solicitation this NA answers arrived (`Never` for non-anycast).
    pub anycast_at: crate::When,
}

/// The octets of a message's fixed part (RFC 4861 sections 4.1 to 4.4).
#[must_use]
pub const fn fixed_len(header: &ndp::Header) -> usize {
    match header {
        ndp::Header::RouterSolicitation => 8,
        ndp::Header::RouterAdvertisement { .. } => 16,
        ndp::Header::Redirect { .. } => 40,
        _ => 24,
    }
}

/// The octets of the IPv6 packet holding `out`.
#[must_use]
pub const fn packet_len(out: &NdOut) -> usize {
    let option = match out.option {
        LinkOption::Nothing => 0,
        _ => 8,
    };
    IPV6_HEADER + fixed_len(&out.header) + option
}

/// The option of `out` with its six data octets, and its length.
const fn option_octets(out: &NdOut, data: [u8; 6]) -> ([u8; 8], usize) {
    match out.option {
        LinkOption::Nothing => ([0; 8], 0),
        LinkOption::Source => (six_octet_option(ndp::option::SOURCE_LINK_LAYER, data), 8),
        LinkOption::Target => (six_octet_option(ndp::option::TARGET_LINK_LAYER, data), 8),
        LinkOption::Nonce => (six_octet_option(ndp::option::NONCE, data), 8),
    }
}

/// An option of one unit: `kind`, length 1, and `data`.
const fn six_octet_option(kind: u8, data: [u8; 6]) -> [u8; 8] {
    [
        kind, 1, data[0], data[1], data[2], data[3], data[4], data[5],
    ]
}

/// The low 48 bits of `nonce`, most significant first.
pub(crate) const fn nonce_octets(nonce: u64) -> [u8; 6] {
    let bytes = nonce.to_be_bytes();
    [bytes[2], bytes[3], bytes[4], bytes[5], bytes[6], bytes[7]]
}

/// The codec's envelope of a message this host sends.
const fn sent_envelope(out: &NdOut) -> ndp::Envelope {
    ndp::Envelope {
        source: out.source,
        destination: out.destination,
        hop_limit: ndp::HOP_LIMIT,
        extension_length: 0,
        security_overhead: 0,
        checksum_destination: None,
    }
}

/// Whether the codec writes `out` from the option data: every
/// sender rule of RFC 4861 section 4 it checks holds.
#[must_use]
pub fn writable(out: &NdOut, data: [u8; 6]) -> bool {
    let (option, len) = option_octets(out, data);
    ndp::PutMessage::new(sent_envelope(out), out.header, &option[..len]).is_ok()
}

/// Writes the IPv6 packet holding `out` with the option data into
/// `p`, exactly `packet_len(out)` octets.
///
/// It is the fixed header with Hop Limit
/// 255 (RFC 4861 section 4), then the message through the codec, which
/// sets its checksum (RFC 4443 section 2.3).
pub fn write(out: &NdOut, data: [u8; 6], p: &mut [u8]) {
    let (option, len) = option_octets(out, data);
    let Ok(mut message) = ndp::PutMessage::new(sent_envelope(out), out.header, &option[..len])
    else {
        p.fill(0);
        return;
    };
    let payload = (p.len() - IPV6_HEADER) as u16;
    p[0..4].copy_from_slice(&0x6000_0000u32.to_be_bytes());
    p[4..6].copy_from_slice(&payload.to_be_bytes());
    p[6] = ICMP6;
    p[7] = ndp::HOP_LIMIT;
    p[8..24].copy_from_slice(&out.source.to_be_bytes());
    p[24..40].copy_from_slice(&out.destination.to_be_bytes());
    let _ = message.emit(&mut p[IPV6_HEADER..]);
}
