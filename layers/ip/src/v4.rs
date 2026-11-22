//! IPv4 (RFC 791, RFC 1122 section 3.2) and `ICMPv4` (RFC 792).

use fictionet_codec::checksum::internet;
use fictionet_core::layer::{Arrival, PairRefusal, Range};
use fictionet_interface_datagrams::{Datagram, PortUnreachable, Specific, Up, Upward};
use fictionet_interface_packets::{LinkCast, Taken};

use crate::{Above, Cidr4, Ip, mask4};

/// The header this host writes: twenty octets, no options.
pub const HEADER: usize = 20;
/// ICMP's protocol number.
const ICMP: u8 = 1;

/// Big-endian 16 bits at `at`.
const fn be16(b: &[u8], at: usize) -> u16 {
    ((b[at] as u16) << 8) | (b[at + 1] as u16)
}

/// Big-endian 32 bits at `at`.
const fn be32(b: &[u8], at: usize) -> u32 {
    ((b[at] as u32) << 24)
        | ((b[at + 1] as u32) << 16)
        | ((b[at + 2] as u32) << 8)
        | (b[at + 3] as u32)
}

/// Writes `value` big-endian at `at`.
fn put16(b: &mut [u8], at: usize, value: u16) {
    b[at..at + 2].copy_from_slice(&value.to_be_bytes());
}

/// Writes `value` big-endian at `at`.
fn put32(b: &mut [u8], at: usize, value: u32) {
    b[at..at + 4].copy_from_slice(&value.to_be_bytes());
}

/// What an IPv4 header says, once its form is checked.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct V4 {
    /// The header's length in octets (IHL times four).
    pub header: usize,
    /// Total Length.
    pub total: usize,
    /// More Fragments, or a nonzero Fragment Offset: a fragment.
    pub fragment: bool,
    /// Protocol.
    pub protocol: u8,
    /// Source Address.
    pub source: u32,
    /// Destination Address.
    pub destination: u32,
}

/// The header of `p` when its form is one RFC 791 allows.
///
/// That is: at least twenty octets, version 4, IHL at least five and within the packet, Total
/// Length at least the header and at most the packet, the header checksum
/// right (RFC 1122 section 3.2.1.1 and 3.2.1.2: "MUST silently discard"),
/// and options of a form RFC 791 allows.
#[must_use]
pub fn header_ok4(p: &[u8]) -> Option<V4> {
    if p.len() < HEADER {
        return None;
    }
    let first = p[0];
    if first >> 4 != 4 {
        return None;
    }
    let header = ((first & 15) as usize) * 4;
    if (header < HEADER) | (header > p.len()) {
        return None;
    }
    let total = be16(p, 2) as usize;
    if (total < header) | (total > p.len()) {
        return None;
    }
    if internet(&p[..header]) != 0 {
        return None;
    }
    if header > HEADER && !options_ok(&p[HEADER..header]) {
        return None;
    }
    let flags = be16(p, 6);
    Some(V4 {
        header,
        total,
        fragment: (flags & 0x3fff) != 0,
        protocol: p[9],
        source: be32(p, 12),
        destination: be32(p, 16),
    })
}

/// Whether an option area has the form RFC 791 section 3.1 gives: each
/// option one octet (End of Option List, No Operation) or a type, a length
/// of at least two within the area, and its data; no source route, which a
/// host that does not forward cannot follow on (RFC 1122 section 3.2.1.8).
const fn options_ok(area: &[u8]) -> bool {
    let mut at = 0;
    while at < area.len() {
        let kind = area[at];
        if kind == 0 {
            return true;
        }
        if kind == 1 {
            at += 1;
        } else {
            if at + 1 >= area.len() {
                return false;
            }
            let length = area[at + 1] as usize;
            if (length < 2) | (at + length > area.len()) {
                return false;
            }
            if (kind == 131) | (kind == 137) {
                let pointer = if length > 2 { area[at + 2] as usize } else { 0 };
                if pointer <= length {
                    return false;
                }
            }
            at += length;
        }
    }
    true
}

/// How an IPv4 destination stands to this host.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Cast4 {
    /// One of its addresses.
    Ours,
    /// A broadcast it receives.
    Broadcast,
    /// A group it belongs to.
    Multicast,
    /// Not for it.
    Not,
}

/// The broadcast address of the prefix `cidr`, when it has one: a prefix
/// shorter than 31 bits (RFC 1122 section 3.2.1.3 (c); RFC 3021 gives a
/// 31-bit prefix none).
const fn broadcast_of(cidr: Cidr4) -> Option<u32> {
    if cidr.prefix >= 31 {
        return None;
    }
    let mask = mask4(cidr.prefix);
    Some((cidr.address & mask) | !mask)
}

/// How `destination` stands to this host after the interface address
/// `cidr`, given how it stood before it (`cast`): one of the host's
/// addresses, or the broadcast address of its prefix.
const fn classify4(cast: Cast4, cidr: Cidr4, destination: u32) -> Cast4 {
    if !matches!(cast, Cast4::Not) {
        return cast;
    }
    if cidr.address == destination {
        return Cast4::Ours;
    }
    if let Some(b) = broadcast_of(cidr)
        && b == destination
    {
        return Cast4::Broadcast;
    }
    Cast4::Not
}

impl Ip {
    /// How a datagram from `source` to `destination`, from the link as
    /// `link`, stands to this host, or `Not` when it is to be discarded
    /// (RFC 1122 section 3.2.1.3: "A host MUST silently discard an incoming
    /// datagram that is not destined for the host", and one "containing an
    /// IP source address that is invalid by the rules of this section";
    /// section 3.3.6: one "received via a link-layer broadcast ... but does
    /// not specify an IP multicast or broadcast destination address").
    ///
    /// Destined for the host: one of its addresses, the limited broadcast
    /// or its {0, 0} form, a directed broadcast of one of its prefixes, or
    /// the all-hosts group (RFC 1122 sections 3.2.1.3 and 3.3.6, RFC 1112);
    /// never a loopback address, which "MUST NOT appear outside a host"
    /// (section 3.2.1.3 (g)). A valid source: not the limited broadcast, a
    /// directed broadcast of one of the host's prefixes, a multicast group,
    /// a loopback address or class E; {0, 0} stays valid, the source of a
    /// host learning its address.
    #[must_use]
    pub const fn addressed4(&self, source: u32, destination: u32, link: LinkCast) -> Cast4 {
        if (source >> 28 >= 14) | (source >> 24 == 127) | (destination >> 24 == 127) {
            return Cast4::Not;
        }
        let mut cast = if (destination == u32::MAX) | (destination == 0) {
            Cast4::Broadcast
        } else if destination == 0xe000_0001 {
            Cast4::Multicast
        } else {
            Cast4::Not
        };
        let mut at = 0;
        while at < self.config.v4_len {
            let cidr = self.config.v4[at];
            if let Some(b) = broadcast_of(cidr)
                && b == source
            {
                return Cast4::Not;
            }
            cast = classify4(cast, cidr, destination);
            at += 1;
        }
        if matches!(cast, Cast4::Ours) & matches!(link, LinkCast::Broadcast) {
            return Cast4::Not;
        }
        cast
    }
}

/// Whether an ICMP error may answer a datagram from `source` that this host
/// took whole, that stands to it as `cast` (`addressed4`, not `Not`), came
/// from the link as `link`, and is not itself an ICMP message (RFC 1122
/// section 3.2.2: no error for a datagram to a broadcast or multicast
/// destination, sent as a link-layer broadcast, or from a source that does
/// not define a single host; `addressed4` has refused the other such
/// sources).
#[must_use]
const fn may_report4(source: u32, cast: Cast4, link: LinkCast) -> bool {
    matches!(cast, Cast4::Ours) & !matches!(link, LinkCast::Broadcast) & (source >> 24 != 0)
}

/// An IPv4 packet from the link (RFC 791 section 3.2, RFC 1122 section
/// 3.2.1): its header checked; the whole datagram handed up with IP's facts
/// about it (`interfaces/datagrams`' `Datagram`, its octets read in place),
/// ICMP answered here.
pub fn arrive(ip: &mut Ip, now: u64, link: LinkCast, p: &[u8]) -> Arrival<Above, Taken> {
    let _ = now;
    let Some(h) = header_ok4(p) else {
        return Arrival::Done;
    };
    let cast = ip.addressed4(h.source, h.destination, link);
    if matches!(cast, Cast4::Not) {
        return Arrival::Done;
    }
    if h.fragment {
        // Reassembly is not yet in this layer: a fragment is dropped, as
        // one lost on the way.
        return Arrival::Done;
    }
    if h.protocol == ICMP {
        // RFC 1122 3.2.2.6: an Echo to a broadcast or multicast destination
        // MAY be discarded; RFC 792: the reply goes to the request's source,
        // which a this-network source ({0, n}) cannot be (RFC 1122 3.2.1.3).
        if matches!(cast, Cast4::Ours) & (h.source >> 24 != 0) {
            echo(ip, &h, p);
        }
        return Arrival::Done;
    }
    let d = datagram(ip, &h, cast, link);
    Arrival::Up(Range {
        start: 0,
        end: h.total,
        said: Up::Upward(Upward::Transport {
            protocol: h.protocol,
            d,
        }),
    })
}

/// IP's facts about a datagram for this host (RFC 1122 3.4: `SpecDest`;
/// 3.2.2: whether an ICMP error may answer it; 3.2.1.3: broadcasts).
const fn datagram(ip: &Ip, h: &V4, cast: Cast4, link: LinkCast) -> Datagram<()> {
    let ours = matches!(cast, Cast4::Ours);
    let specific = if ours {
        Specific::Destination
    } else if ip.config.v4_len > 0 {
        Specific::Own4(ip.config.v4[0].address.to_be_bytes())
    } else {
        Specific::Unknown
    };
    let directed = matches!(cast, Cast4::Broadcast) & (h.destination != u32::MAX);
    Datagram {
        packet: (),
        start: h.header as u32,
        end: h.total as u32,
        specific,
        link,
        reply_allowed: may_report4(h.source, cast, link),
        directed_broadcast: directed,
        // `addressed4` refused a directed-broadcast source.
        source_directed_broadcast: false,
        from_outside: true,
        source_anycast: false,
    }
}

/// An ICMP Echo to this host, answered with an Echo Reply of the same
/// identifier, sequence number and data (RFC 792, RFC 1122 section
/// 3.2.2.6), from the address it was sent to.
fn echo(ip: &mut Ip, h: &V4, p: &[u8]) {
    let message = &p[h.header..h.total];
    if (message.len() < 8) || internet(message) != 0 {
        return;
    }
    if (message[0] != 8) | (message[1] != 0) {
        return;
    }
    let length = HEADER + message.len();
    let Some(hop) = ip.next_hop4(h.source) else {
        return;
    };
    let id = ip.identification;
    ip.identification = id.wrapping_add(1);
    let ttl = ip.config.hop_limit;
    let Some(slot) = ip.icmp.slot() else {
        return;
    };
    if length > slot.bytes.len() {
        return;
    }
    let out = &mut slot.bytes[..length];
    out[HEADER..].copy_from_slice(message);
    out[HEADER] = 0;
    out[HEADER + 2] = 0;
    out[HEADER + 3] = 0;
    let sum = internet(&out[HEADER..]);
    put16(out, HEADER + 2, sum);
    write_header(out, ICMP, ttl, id, h.destination, h.source);
    slot.len = length;
    slot.hop = hop;
    ip.icmp.push();
}

/// A transport refused the datagram `p`: Destination Unreachable, code 2
/// (protocol) when no transport takes its protocol, 3 (port) when the
/// transport has no port for it (RFC 1122 sections 3.2.2.1 and 4.1.3.1),
/// unless RFC 1122 section 3.2.2 forbids an error for it (`may_report4`; a
/// datagram handed up is whole and not ICMP).
pub fn refused(
    ip: &mut Ip,
    now: u64,
    link: LinkCast,
    p: &[u8],
    why: PairRefusal<PortUnreachable<()>>,
) {
    let _ = now;
    let Some(h) = header_ok4(p) else {
        return;
    };
    let cast = ip.addressed4(h.source, h.destination, link);
    if !may_report4(h.source, cast, link) {
        return;
    }
    let code = match why {
        PairRefusal::Neither => 2,
        PairRefusal::Refused(_) => 3,
    };
    unreachable(ip, &h, p, code);
}

/// Destination Unreachable with `code` for the datagram `p`: the ICMP
/// header and the datagram's header and first eight octets of its data
/// (RFC 792).
fn unreachable(ip: &mut Ip, h: &V4, p: &[u8], code: u8) {
    let quoted = if h.total < h.header + 8 {
        h.total
    } else {
        h.header + 8
    };
    let length = HEADER + 8 + quoted;
    let Some(hop) = ip.next_hop4(h.source) else {
        return;
    };
    let id = ip.identification;
    ip.identification = id.wrapping_add(1);
    let ttl = ip.config.hop_limit;
    let Some(slot) = ip.icmp.slot() else {
        return;
    };
    let out = &mut slot.bytes[..length];
    out[HEADER] = 3;
    out[HEADER + 1] = code;
    out[HEADER + 2] = 0;
    out[HEADER + 3] = 0;
    put32(out, HEADER + 4, 0);
    out[HEADER + 8..].copy_from_slice(&p[..quoted]);
    let sum = internet(&out[HEADER..]);
    put16(out, HEADER + 2, sum);
    write_header(out, ICMP, ttl, id, h.destination, h.source);
    slot.len = length;
    slot.hop = hop;
    ip.icmp.push();
}

/// Writes a twenty-octet header into the front of `out`, a datagram of
/// `out.len()` octets: version 4, IHL 5, no type of service, Total Length,
/// `id`, no flags and offset 0, `ttl`, `protocol`, the addresses and the
/// header checksum (RFC 791 section 3.1).
#[inline]
pub fn write_header(out: &mut [u8], protocol: u8, ttl: u8, id: u16, source: u32, destination: u32) {
    let total = out.len() as u16;
    out[0] = 0x45;
    out[1] = 0;
    put16(out, 2, total);
    put16(out, 4, id);
    put16(out, 6, 0);
    out[8] = ttl;
    out[9] = protocol;
    put16(out, 10, 0);
    put32(out, 12, source);
    put32(out, 16, destination);
    let sum = internet(&out[..HEADER]);
    put16(out, 10, sum);
}
