//! IPv4 (RFC 791, RFC 1122 section 3.2) and `ICMPv4` (RFC 792).

use fictionet_codec::checksum::internet;
use fictionet_core::Address;
use fictionet_core::layer::Arrival;
use fictionet_interface_datagrams::{
    Control, Datagram, IcmpMessage, Specific, TransportError, Up, Upward,
};
use fictionet_interface_packets::{LinkCast, Taken};

use crate::reasm::{Key, Overlaps, Phase, Reasm, Version, ecn_of};
use crate::{Above, Cidr4, Host, Ip, Refused, SLOTS, mask4};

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

impl Host {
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

/// Whether `source` defines a single host, so an ICMP error may go to it
/// (RFC 1122 section 3.2.2: not "a zero address, a loopback address, a
/// broadcast address, a multicast address, or a Class E address").
const fn single_host(source: u32) -> bool {
    let top = source >> 24;
    (source != 0) & (top != 127) & (top != 0) & (source >> 28 < 14)
}

/// An IPv4 packet from the link (RFC 791 section 3.2, RFC 1122 section
/// 3.2.1), its frame addressed as `link`: its header checked, a fragment
/// reassembled, the whole datagram handed up with IP's facts about it
/// (`interfaces/datagrams`' `Datagram`, its octets read in place), ICMP
/// answered here.
pub fn arrive<'a, B: AsRef<[u8]> + AsMut<[u8]>>(
    ip: &mut Ip<B>,
    now: u64,
    link: LinkCast,
    p: &'a [u8],
) -> Arrival<Above<'a>, Taken> {
    let Some(h) = header_ok4(p) else {
        return Arrival::Done;
    };
    let cast = ip.host.addressed4(h.source, h.destination, link);
    if matches!(cast, Cast4::Not) {
        return Arrival::Done;
    }
    if h.fragment {
        return fragment(ip, now, link, p);
    }
    let arrived = Arrived {
        cast,
        link,
        fragments: false,
    };
    deliver(&mut ip.host, now, &h, arrived, p)
}

/// How a whole datagram came: how its destination stands to this host,
/// how the link addressed its frame (the offset-zero fragment's), and
/// whether it was reassembled.
#[derive(Clone, Copy, Debug)]
pub struct Arrived {
    /// How the destination stands to this host.
    pub cast: Cast4,
    /// How the link addressed the frame.
    pub link: LinkCast,
    /// Whether it came in fragments.
    pub fragments: bool,
}

/// A whole datagram `d` for this host: ICMP answered here, an ICMP error
/// handed to the transport it quotes, anything else handed up.
// Called by the datagram path and by reassembly: inlined into both, so
// the datagram path is one body.
#[inline(always)]
fn deliver<'a>(
    host: &mut Host,
    now: u64,
    h: &V4,
    arrived: Arrived,
    d: &'a [u8],
) -> Arrival<Above<'a>, Taken> {
    if h.protocol == ICMP {
        if matches!(arrived.cast, Cast4::Ours) {
            return icmp(host, now, arrived, d);
        }
        return Arrival::Done;
    }
    let datagram = datagram(host, h, arrived.cast, arrived.link, &d[..h.total]);
    Arrival::Up(Up::Upward(Upward::Transport {
        protocol: h.protocol,
        d: datagram,
    }))
}

/// IP's facts about a datagram for this host (RFC 1122 3.4: `SpecDest`;
/// 3.2.2: whether an ICMP error may answer it; 3.2.1.3: broadcasts).
const fn datagram<'a>(
    host: &Host,
    h: &V4,
    cast: Cast4,
    link: LinkCast,
    packet: &'a [u8],
) -> Datagram<&'a [u8]> {
    let ours = matches!(cast, Cast4::Ours);
    let directed = matches!(cast, Cast4::Broadcast) & (h.destination != u32::MAX);
    Datagram {
        packet,
        start: h.header as u32,
        end: h.total as u32,
        specific: specific(host, ours),
        link,
        reply_allowed: may_report4(h.source, cast, link),
        directed_broadcast: directed,
        // `addressed4` refused a directed-broadcast source.
        source_directed_broadcast: false,
        from_outside: true,
        source_anycast: false,
    }
}

/// The specific destination of a datagram to this host (RFC 1122
/// 3.2.1.3): its destination when that is one of the host's addresses,
/// else the host's first address.
const fn specific(host: &Host, ours: bool) -> Specific {
    if ours {
        Specific::Destination
    } else if host.config.v4_len > 0 {
        Specific::Own4(host.config.v4[0].address.to_be_bytes())
    } else {
        Specific::Unknown
    }
}

/// An ICMP message to this host, checked (RFC 792: its checksum; RFC
/// 1122 section 3.2.2): an Echo answered, an error handed to the
/// transport whose datagram it quotes (RFC 1122 section 3.2.2: "the IP
/// protocol number MUST be extracted from the original header and used to
/// select the appropriate transport protocol entity"), anything else
/// dropped.
// Off the datagram path: kept out of line so `deliver` stays small enough
// to inline wherever it is called.
#[inline(never)]
fn icmp<'a>(host: &mut Host, now: u64, arrived: Arrived, d: &'a [u8]) -> Arrival<Above<'a>, Taken> {
    // Read again here rather than handed over: the datagram path keeps its
    // header in registers.
    let Some(h) = header_ok4(d) else {
        return Arrival::Done;
    };
    let message = &d[h.header..h.total];
    if message.len() < 8 {
        return Arrival::Done;
    }
    if internet(message) != 0 {
        return Arrival::Done;
    }
    let kind = message[0];
    if kind == 8 {
        if message[1] == 0 {
            echo(host, &h, d);
        }
        return Arrival::Done;
    }
    let _ = now;
    // Destination Unreachable, Source Quench, Time Exceeded and Parameter
    // Problem go to the transport (RFC 1122 sections 3.2.2.1 to 3.2.2.5;
    // RFC 6633 3 lets IP pass a Source Quench on, for the transport to
    // discard).
    if !error_kind(kind) {
        return Arrival::Done;
    }
    match quoted(&h, arrived.fragments, d) {
        Some(e) => Arrival::Up(e),
        None => Arrival::Done,
    }
}

/// Whether an ICMP message of type `kind` is an error IP hands to a
/// transport: Destination Unreachable, Source Quench, Time Exceeded,
/// Parameter Problem.
const fn error_kind(kind: u8) -> bool {
    (kind == 3) | (kind == 4) | (kind == 11) | (kind == 12)
}

/// An ICMP error in the datagram `d` that `h` describes: it goes up to the
/// transport of the quoted datagram's protocol, its octets read in place
/// (RFC 792: "Internet Header + 64 bits of Original Data Datagram").
fn quoted<'a>(h: &V4, fragments: bool, d: &'a [u8]) -> Option<Above<'a>> {
    let quote = &d[h.header + 8..h.total];
    if quote.len() < HEADER {
        return None;
    }
    if quote[0] >> 4 != 4 {
        return None;
    }
    let header = ((quote[0] & 15) as usize) * 4;
    if (header < HEADER) | (header + 8 > quote.len()) {
        return None;
    }
    let protocol = quote[9];
    let message = &d[h.header..h.total];
    let destination = Address::v4(h.destination);
    Some(Up::Upward(Upward::Error {
        protocol,
        e: TransportError {
            control: Control {
                source: Address::v4(h.source),
                destination,
                hop_limit: d[8],
                fragment_header: fragments,
                header: &d[..h.header],
                spec_dest: Some(destination),
                bytes: message,
            },
            protocol,
            original_header: &quote[..header],
            quoted: &quote[header..],
            message: IcmpMessage {
                kind: message[0],
                code: message[1],
                rest: [message[4], message[5], message[6], message[7]],
            },
        },
    }))
}

/// An ICMP Echo to this host, answered with an Echo Reply of the same
/// identifier, sequence number and data (RFC 792, RFC 1122 section
/// 3.2.2.6), from the address it was sent to.
fn echo(host: &mut Host, h: &V4, p: &[u8]) {
    // RFC 792: the reply goes to the request's source, which a
    // this-network source ({0, n}) cannot be (RFC 1122 3.2.1.3 (a), (b)).
    if h.source >> 24 == 0 {
        return;
    }
    let message = &p[h.header..h.total];
    let length = HEADER + message.len();
    let Some(hop) = host.next_hop4(h.source) else {
        return;
    };
    let id = host.identification;
    host.identification = id.wrapping_add(1);
    let ttl = host.config.hop_limit;
    let Some(slot) = host.icmp.slot() else {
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
    host.icmp.push();
}

/// A fragment `p` of a datagram to this host (RFC 791 section 3.2): its
/// data placed in the slot of its key, and the datagram it completes
/// handed up from the slot.
#[cold]
#[inline(never)]
fn fragment<'a, B: AsRef<[u8]> + AsMut<[u8]>>(
    ip: &mut Ip<B>,
    now: u64,
    link: LinkCast,
    p: &[u8],
) -> Arrival<Above<'a>, Taken> {
    // Read again here rather than handed over: the datagram path keeps its
    // header in registers.
    let Some(h) = header_ok4(p) else {
        return Arrival::Done;
    };
    let flags = be16(p, 6);
    let more = (flags & 0x2000) != 0;
    let start = ((flags & 0x1fff) as usize) * 8;
    let data = &p[h.header..h.total];
    // RFC 791 section 3.2: every fragment but the last carries a
    // multiple of eight octets; one that does not is refused.
    if more & !data.len().is_multiple_of(8) {
        return Arrival::Done;
    }
    let end = start + data.len();
    if end > ip.reasm.data_max {
        return Arrival::Done;
    }
    let key = Key {
        version: Version::V4,
        source: u128::from(h.source),
        destination: u128::from(h.destination),
        protocol: h.protocol,
        id: u32::from(be16(p, 4)),
    };
    let at = slot_for(
        &mut ip.reasm,
        &key,
        now,
        ip.host.config.reassembly_timeout_ms,
    );
    if at == SLOTS {
        return Arrival::Done;
    }
    // RFC 791 section 3.2: one total length; RFC 3168 section 5.3: no CE
    // with Not-ECT. A set that breaks either is not reassembled.
    if !ip.reasm.ends(at, end, more) {
        ip.reasm.free(at);
        return Arrival::Done;
    }
    if !ip.reasm.mark_ecn(at, p[1] & 3) {
        ip.reasm.free(at);
        return Arrival::Done;
    }
    let _ = ip.reasm.place(at, start, data, Overlaps::Allowed);
    if start == 0 {
        ip.reasm.keep_headers(at, &p[..h.header]);
        ip.reasm.slots[at].zero = data.len();
        ip.reasm.slots[at].cast = link;
    }
    if !ip.reasm.complete(at) {
        return Arrival::Done;
    }
    reassembled(ip, now, at)
}

/// The slot gathering `key`'s fragments, opened with a deadline of
/// `timeout_ms` from `now` when none is; [`SLOTS`] when there is no room,
/// or the slot was given up.
pub fn slot_for<B: AsRef<[u8]> + AsMut<[u8]>>(
    gathered: &mut Reasm<B>,
    key: &Key,
    now: u64,
    timeout_ms: u64,
) -> usize {
    let found = gathered.find(key);
    if found < SLOTS {
        if matches!(gathered.slots[found].phase, Phase::Abandoned) {
            return SLOTS;
        }
        return found;
    }
    gathered.open(*key, now.saturating_add(timeout_ms))
}

/// The datagram slot `at` completed: its header made the whole
/// datagram's (RFC 791 section 3.2: the offset-zero fragment's header with
/// More Fragments and the offset cleared and "TL <- TDL+(IHL*4)"; RFC 3168
/// section 5.3's ECN), then handled as a datagram that came whole.
fn reassembled<'a, B: AsRef<[u8]> + AsMut<[u8]>>(
    ip: &mut Ip<B>,
    now: u64,
    at: usize,
) -> Arrival<Above<'a>, Taken> {
    let slot = ip.reasm.slots[at];
    let header = slot.head;
    let unit = ip.reasm.unit_mut(at);
    let total = unit.len() as u16;
    put16(unit, 2, total);
    let df = be16(unit, 6) & 0x4000;
    put16(unit, 6, df);
    unit[1] = (unit[1] & 0xfc) | ecn_of(slot.ecn, unit[1]);
    put16(unit, 10, 0);
    let sum = internet(&unit[..header]);
    put16(unit, 10, sum);
    let h = V4 {
        header,
        total: unit.len(),
        fragment: false,
        protocol: unit[9],
        source: be32(unit, 12),
        destination: be32(unit, 16),
    };
    let arrived = Arrived {
        cast: ip.host.addressed4(h.source, h.destination, slot.cast),
        link: slot.cast,
        fragments: true,
    };
    let _ = now;
    if held(&ip.host, slot.cast, ip.reasm.unit(at)).is_some() {
        ip.reasm.hold(at);
        return Arrival::Held;
    }
    // Not for a transport: an Echo to this host is answered, as `deliver`
    // answers one that came whole; anything else is dropped.
    if (h.protocol == ICMP) & matches!(arrived.cast, Cast4::Ours) {
        echo_whole(&mut ip.host, &h, ip.reasm.unit(at));
    }
    ip.reasm.free(at);
    Arrival::Done
}

/// An Echo Request `d` to this host, its header `h`, answered as `icmp`
/// answers one: its message checked, then the Echo Reply owed.
fn echo_whole(host: &mut Host, h: &V4, d: &[u8]) {
    let message = &d[h.header..h.total];
    if message.len() < 8 {
        return;
    }
    if internet(message) != 0 {
        return;
    }
    if (message[0] == 8) & (message[1] == 0) {
        echo(host, h, d);
    }
}

/// The record of the datagram reassembly completed, `unit`, its octets
/// in IP's reassembly memory, its first fragment's frame addressed as
/// `cast`: what `deliver` handed up when it completed (`reassembled`), read
/// again. An Echo is answered when it completes and goes no further, so
/// what is read here is a datagram for a transport or an ICMP error.
pub fn held<'a>(host: &Host, cast: LinkCast, unit: &'a [u8]) -> Option<Above<'a>> {
    let Some(h) = header_ok4(unit) else {
        return None;
    };
    let arrived = Arrived {
        cast: host.addressed4(h.source, h.destination, cast),
        link: cast,
        fragments: true,
    };
    if h.protocol != ICMP {
        return Some(Up::Upward(Upward::Transport {
            protocol: h.protocol,
            d: datagram(host, &h, arrived.cast, arrived.link, &unit[..h.total]),
        }));
    }
    let message = &unit[h.header..h.total];
    if !matches!(arrived.cast, Cast4::Ours) | (message.len() < 8) {
        return None;
    }
    if (internet(message) != 0) | !error_kind(message[0]) {
        return None;
    }
    quoted(&h, true, unit)
}

/// Reassembly of slot `at` timed out with its first fragment in hand:
/// Time Exceeded, code 1, about that fragment (RFC 1122 section 3.3.2: "an
/// ICMP Time Exceeded message sent to the source host (if fragment zero
/// has been received)"; RFC 792).
pub fn timed_out<B: AsRef<[u8]> + AsMut<[u8]>>(
    host: &mut Host,
    gathered: &Reasm<B>,
    at: usize,
    now: u64,
) {
    let slot = gathered.slots[at];
    let unit = gathered.unit(at);
    let quoted = if slot.zero < 8 { slot.zero } else { 8 };
    let first = &unit[..slot.head + quoted];
    let error = Error {
        kind: 11,
        code: 1,
        rest: 0,
    };
    report(host, now, slot.cast, first, slot.head, error);
}

/// An ICMP error's type, code and the four octets after its checksum.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Error {
    /// The type.
    pub kind: u8,
    /// The code.
    pub code: u8,
    /// The four octets after the checksum.
    pub rest: u32,
}

/// A transport refused the datagram `p`, which came as `cast`: Destination
/// Unreachable, code 2 (protocol) when no transport takes its protocol, 3
/// (port) when the transport has no port for it (RFC 1122 sections
/// 3.2.2.1 and 4.1.3.1).
pub fn refused(host: &mut Host, now: u64, cast: LinkCast, p: &[u8], why: Refused) {
    let Some(h) = header_ok4(p) else {
        return;
    };
    if !matches!(host.addressed4(h.source, h.destination, cast), Cast4::Ours) {
        return;
    }
    let code = match why {
        Refused::Protocol => 2,
        Refused::Port => 3,
    };
    let error = Error {
        kind: 3,
        code,
        rest: 0,
    };
    report(host, now, cast, &p[..h.total], h.header, error);
}

/// The ICMP error `error` about the datagram `d` (its header `header`
/// octets), which came as `cast`: the ICMP header and the datagram's
/// header and first eight octets of its data (RFC 792), to its source;
/// unless RFC 1122 section 3.2.2 forbids an error for it ("An ICMP error
/// message MUST NOT be sent as the result of receiving: an ICMP error
/// message, or a datagram destined to an IP broadcast or IP multicast
/// address, or a datagram sent as a link-layer broadcast, or a non-initial
/// fragment, or a datagram whose source address does not define a single
/// host"), or the rate limit holds it back.
fn report(host: &mut Host, now: u64, cast: LinkCast, d: &[u8], header: usize, error: Error) {
    let source = be32(d, 12);
    let destination = be32(d, 16);
    if !single_host(source) {
        return;
    }
    if !may_report4(source, host.addressed4(source, destination, cast), cast) {
        return;
    }
    if (be16(d, 6) & 0x1fff) != 0 {
        return;
    }
    if (d[9] == ICMP) & !is_query(d, header) {
        return;
    }
    if !host.limit.take(now) {
        return;
    }
    send(host, source, destination, d, header, error);
}

/// Whether the ICMP message in `d` after its header `header` is a query
/// (Echo, Timestamp and their replies), about which an error may be sent;
/// an error, or one too short to tell, is not.
const fn is_query(d: &[u8], header: usize) -> bool {
    if d.len() <= header {
        return false;
    }
    matches!(d[header], 0 | 8 | 13 | 14 | 15 | 16)
}

/// Writes the ICMP error `error` about `d` to `to`, from `from`.
fn send(host: &mut Host, to: u32, from: u32, d: &[u8], header: usize, error: Error) {
    let quoted = if d.len() < header + 8 {
        d.len()
    } else {
        header + 8
    };
    let length = HEADER + 8 + quoted;
    let Some(hop) = host.next_hop4(to) else {
        return;
    };
    let id = host.identification;
    host.identification = id.wrapping_add(1);
    let ttl = host.config.hop_limit;
    let Some(slot) = host.icmp.slot() else {
        return;
    };
    let out = &mut slot.bytes[..length];
    out[HEADER] = error.kind;
    out[HEADER + 1] = error.code;
    out[HEADER + 2] = 0;
    out[HEADER + 3] = 0;
    put32(out, HEADER + 4, error.rest);
    out[HEADER + 8..].copy_from_slice(&d[..quoted]);
    let sum = internet(&out[HEADER..]);
    put16(out, HEADER + 2, sum);
    write_header(out, ICMP, ttl, id, from, to);
    slot.len = length;
    slot.hop = hop;
    host.icmp.push();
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
