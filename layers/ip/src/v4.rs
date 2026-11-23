//! IPv4 (RFC 791, RFC 1122 section 3.2) and `ICMPv4` (RFC 792), its
//! headers read and written by `fictionet_proto_ip`'s IPv4 and ICMP codecs.

use fictionet_codec::checksum::internet;
use fictionet_core::Address;
use fictionet_core::layer::Arrival;
use fictionet_interface_datagrams::{
    Control, Datagram, IcmpMessage, Specific, TransportError, Up, Upward,
};
use fictionet_interface_packets::{LinkCast, Taken};
use fictionet_proto_ip::icmp::{self, Echo, Family, NextHopMtu};
use fictionet_proto_ip::ip::Direction;
use fictionet_proto_ip::ipv4::{self, Header as V4, Outgoing};

use crate::reasm::{Key, Overlaps, Phase, Reasm, Version, ecn_of};
use crate::routes::{is_unicast4, lookup4};
use crate::{Above, Cidr4, Host, Ip, Memory, Refused, mask4};

/// The header this host writes: twenty octets, no options.
pub const HEADER: usize = ipv4::HEADER_MIN;
/// ICMP's protocol number.
const ICMP: u8 = 1;

/// The header of a datagram `p` that came for this host, when it is one it
/// takes: one the IPv4 codec reads on delivery (RFC 1122 sections 3.2.1.1
/// and 3.2.1.2: "MUST silently discard"; RFC 791 3.1, its options; RFC
/// 1122 3.2.1.8 (c), no source route that is not complete).
#[inline(always)]
fn taken(p: &[u8]) -> Option<V4> {
    match ipv4::decode(p, Direction::Deliver) {
        Ok(h) => Some(h),
        Err(_) => None,
    }
}

/// Whether the datagram `h` describes is a fragment: More Fragments, or a
/// nonzero Fragment Offset.
const fn is_fragment(h: &V4) -> bool {
    h.more_fragments | (h.fragment_offset != 0)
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

/// The directed broadcast address of `cidr`, when its prefix has one
/// (prefixes shorter than 31 bits; RFC 3021 /31 has none).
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

impl<M: Memory> Host<M> {
    /// Whether `destination` is accepted via `any_ip`: `any_ip` is enabled,
    /// `destination` is a valid IPv4 unicast address, and its longest-prefix
    /// unexpired static route points to one of this host's own IPv4 addresses.
    #[cold]
    #[inline(never)]
    fn any_ip_ours4(&self, destination: u32) -> bool {
        if !self.config.any_ip {
            return false;
        }
        if !is_unicast4(destination) {
            return false;
        }
        let Some(gw) = lookup4(
            self.routes4.as_ref(),
            self.routes4_len,
            destination,
            self.now,
        ) else {
            return false;
        };
        self.holds4(gw)
    }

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
    pub fn addressed4(&self, source: u32, destination: u32, link: LinkCast) -> Cast4 {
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
        let addresses = self.v4.as_ref();
        let mut at = 0;
        while at < self.v4_len {
            let cidr = addresses[at];
            if let Some(b) = broadcast_of(cidr)
                && b == source
            {
                return Cast4::Not;
            }
            cast = classify4(cast, cidr, destination);
            at += 1;
        }
        if matches!(cast, Cast4::Not) && self.any_ip_ours4(destination) {
            cast = Cast4::Ours;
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
/// 3.2.1), its frame addressed as `link`: its header checked, a fragment
/// reassembled, the whole datagram handed up with IP's facts about it
/// (`interfaces/datagrams`' `Datagram`, its octets read in place), ICMP
/// answered here.
pub fn arrive<'a, M: Memory>(
    ip: &mut Ip<M>,
    now: u64,
    link: LinkCast,
    p: &'a [u8],
) -> Arrival<Above<'a>, Taken> {
    let Some(h) = taken(p) else {
        return Arrival::Done;
    };
    let cast = ip.host.addressed4(h.source, h.destination, link);
    if matches!(cast, Cast4::Not) {
        return Arrival::Done;
    }
    if is_fragment(&h) {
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
fn deliver<'a, M: Memory>(
    host: &mut Host<M>,
    now: u64,
    h: &V4,
    arrived: Arrived,
    d: &'a [u8],
) -> Arrival<Above<'a>, Taken> {
    if h.protocol == ICMP {
        return icmp(host, now, arrived, d);
    }
    let datagram = datagram(host, h, arrived.cast, arrived.link, &d[..h.total_len]);
    Arrival::Up(Up::Upward(Upward::Transport {
        protocol: h.protocol,
        d: datagram,
    }))
}

/// IP's facts about a datagram for this host (RFC 1122 3.4: `SpecDest`;
/// 3.2.2: whether an ICMP error may answer it; 3.2.1.3: broadcasts).
fn datagram<'a, M: Memory>(
    host: &Host<M>,
    h: &V4,
    cast: Cast4,
    link: LinkCast,
    packet: &'a [u8],
) -> Datagram<&'a [u8]> {
    let ours = matches!(cast, Cast4::Ours);
    let directed = matches!(cast, Cast4::Broadcast) & (h.destination != u32::MAX);
    Datagram {
        packet,
        start: h.header_len as u32,
        end: h.total_len as u32,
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
fn specific<M: Memory>(host: &Host<M>, ours: bool) -> Specific {
    if ours {
        Specific::Destination
    } else if host.v4_len > 0 {
        Specific::Own4(host.v4.as_ref()[0].address.to_be_bytes())
    } else {
        Specific::Unknown
    }
}

/// The ICMP message of a datagram `d` its header `h` describes, its header
/// read by the ICMP codec when the message is all there and its checksum
/// verifies (RFC 792: "The checksum is the 16-bit ones's complement of the
/// one's complement sum of the ICMP message"; RFC 1122 section 3.2.2: a
/// message with a code other than 0 where its format says "Code 0" goes no
/// further).
fn message_of(h: &V4, d: &[u8]) -> Option<icmp::Message> {
    let message = &d[h.header_len..h.total_len];
    if internet(message) != 0 {
        return None;
    }
    match icmp::read(Family::V4, message) {
        Ok(read) => Some(read.message),
        Err(_) => None,
    }
}

/// Whether an ICMP message is an error IP hands to a transport:
/// Destination Unreachable, Time Exceeded, Parameter Problem (RFC 1122
/// sections 3.2.2.1, 3.2.2.4, 3.2.2.5; RFC 6633 section 8 requires hosts
/// to silently discard received Source Quench messages).
const fn error_kind(message: icmp::Message) -> bool {
    matches!(
        message,
        icmp::Message::V4DestinationUnreachable { .. }
            | icmp::Message::V4TimeExceeded { .. }
            | icmp::Message::V4ParameterProblem { .. }
    )
}

/// An ICMP message to this host, checked (RFC 792: its checksum; RFC
/// 1122 section 3.2.2): an Echo to one of this host's addresses answered,
/// an error handed to the transport whose datagram it quotes (RFC 1122
/// section 3.2.2: "the IP protocol number MUST be extracted from the
/// original header and used to select the appropriate transport protocol
/// entity"), anything else dropped.
// Off the datagram path: kept out of line so `deliver` stays small enough
// to inline wherever it is called.
#[inline(never)]
fn icmp<'a, M: Memory>(
    host: &mut Host<M>,
    now: u64,
    arrived: Arrived,
    d: &'a [u8],
) -> Arrival<Above<'a>, Taken> {
    // Read again here rather than handed over: the datagram path keeps its
    // header in registers.
    let Some(h) = taken(d) else {
        return Arrival::Done;
    };
    let _ = now;
    let Some(message) = message_of(&h, d) else {
        return Arrival::Done;
    };
    if let icmp::Message::V4EchoRequest(request) = message {
        if matches!(arrived.cast, Cast4::Ours) {
            echo(host, &h, request, d);
        }
        return Arrival::Done;
    }
    if !error_kind(message) {
        return Arrival::Done;
    }
    match quoted(host, &h, arrived, d) {
        Some(e) => Arrival::Up(e),
        None => Arrival::Done,
    }
}

/// An ICMP error in the datagram `d` that `h` describes: it goes up to the
/// transport of the quoted datagram's protocol, its octets read in place
/// (RFC 1122 section 3.2.2: "the IP protocol number MUST be extracted from
/// the original header and used to select the appropriate transport
/// protocol entity").
fn quoted<'a, M: Memory>(
    host: &Host<M>,
    h: &V4,
    arrived: Arrived,
    d: &'a [u8],
) -> Option<Above<'a>> {
    let quote = &d[h.header_len + 8..h.total_len];
    let Some(original) = ipv4::quoted(quote) else {
        return None;
    };
    let header = original.header_len;
    let protocol = original.protocol;
    let message = &d[h.header_len..h.total_len];
    let destination = Address::v4(h.destination);
    let spec_dest = if matches!(arrived.cast, Cast4::Ours) {
        Some(destination)
    } else if host.v4_len > 0 {
        Some(Address::v4(host.v4.as_ref()[0].address))
    } else {
        None
    };
    Some(Up::Upward(Upward::Error {
        protocol,
        e: TransportError {
            control: Control {
                source: Address::v4(h.source),
                destination,
                hop_limit: h.ttl,
                fragment_header: arrived.fragments,
                header: &d[..h.header_len],
                spec_dest,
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

/// The ICMP message `message` from this host's `from` to `to`, the
/// datagram written into the next place of the ICMP queue and queued for
/// the next hop to `to`: its octets after the IP and ICMP headers, `data`,
/// copied in first, then the ICMP header and its checksum, then the IP
/// header (RFC 792; RFC 791 3.1).
fn send<M: Memory>(host: &mut Host<M>, ends: (u32, u32), message: icmp::Message, data: &[u8]) {
    let (from, to) = ends;
    let length = HEADER + 8 + data.len();
    let Some(hop) = host.next_hop4(to) else {
        return;
    };
    let id = host.identification;
    host.identification = id.wrapping_add(1);
    let ttl = host.config.hop_limit;
    let Some(place) = host.icmp.slot() else {
        return;
    };
    if length > place.len() {
        return;
    }
    let out = &mut place[..length];
    out[HEADER + 8..].copy_from_slice(data);
    let header = icmp::Header {
        checksum: 0,
        message,
    };
    if !matches!(icmp::write(&header, &mut out[HEADER..]), Ok(8)) {
        return;
    }
    let _ = icmp::seal4(&mut out[HEADER..]);
    let outgoing = Outgoing {
        tos: 0,
        identification: id,
        dont_fragment: false,
        ttl,
        protocol: ICMP,
        source: from,
        destination: to,
    };
    if !ipv4::write(out, &outgoing) {
        return;
    }
    host.icmp.push(length, hop);
}

/// An ICMP Echo `request` in the datagram `p` to this host, its header `h`,
/// answered with an Echo Reply of the same identifier, sequence number and
/// data (RFC 792, RFC 1122 section 3.2.2.6), from the address it was sent
/// to.
fn echo<M: Memory>(host: &mut Host<M>, h: &V4, request: Echo, p: &[u8]) {
    // RFC 1122 3.2.1.3 (a), (b): a this-network source ({0, n}) names no
    // host a reply can go to.
    if h.source >> 24 == 0 {
        return;
    }
    let data = &p[h.header_len + 8..h.total_len];
    // RFC 1122 3.2.2.6: "if sending the Echo Reply requires intentional
    // fragmentation that is not implemented, the datagram MUST be
    // truncated to maximum transmission size ... and sent". This host does
    // not fragment: the reply's data is cut to what one datagram it sends
    // carries.
    let slot = host.icmp.size.saturating_sub(HEADER);
    let max = host.payload_max.0 as usize;
    let most = if max < slot { max } else { slot };
    let room = most.saturating_sub(8);
    let data = if data.len() > room {
        &data[..room]
    } else {
        data
    };
    let reply = icmp::Message::V4EchoReply(request);
    send(host, (h.destination, h.source), reply, data);
}

/// A fragment `p` of a datagram to this host (RFC 791 section 3.2): its
/// data placed in the slot of its key, and the datagram it completes
/// handed up from the slot.
#[cold]
#[inline(never)]
fn fragment<'a, M: Memory>(
    ip: &mut Ip<M>,
    now: u64,
    link: LinkCast,
    p: &[u8],
) -> Arrival<Above<'a>, Taken> {
    // Read again here rather than handed over: the datagram path keeps its
    // header in registers.
    let Some(h) = taken(p) else {
        return Arrival::Done;
    };
    let more = h.more_fragments;
    let start = (h.fragment_offset as usize) * 8;
    let data = &p[h.header_len..h.total_len];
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
        id: u32::from(h.identification),
    };
    let at = slot_for(
        &mut ip.reasm,
        &key,
        now,
        ip.host.config.reassembly_timeout_ms,
    );
    if at == ip.reasm.count {
        return Arrival::Done;
    }
    // RFC 791 section 3.2: one total length; RFC 3168 section 5.3: no CE
    // with Not-ECT. A set that breaks either is not reassembled.
    if !ip.reasm.ends(at, end, more) {
        ip.reasm.free(at);
        return Arrival::Done;
    }
    if !ip.reasm.mark_ecn(at, h.tos & 3) {
        ip.reasm.free(at);
        return Arrival::Done;
    }
    let _ = ip.reasm.place(at, start, data, Overlaps::Allowed);
    if start == 0 {
        ip.reasm.keep_headers(at, &p[..h.header_len]);
        let slot = &mut ip.reasm.slots.as_mut()[at];
        slot.zero = data.len();
        slot.cast = link;
    }
    if !ip.reasm.complete(at) {
        return Arrival::Done;
    }
    reassembled(ip, now, at)
}

/// The slot gathering `key`'s fragments, opened with a deadline of
/// `timeout_ms` from `now` when none is; the slots' count when there is no
/// room, or the slot was given up.
pub fn slot_for<M: Memory>(gathered: &mut Reasm<M>, key: &Key, now: u64, timeout_ms: u64) -> usize {
    let found = gathered.find(key);
    if found < gathered.count {
        if matches!(gathered.slot(found).phase, Phase::Abandoned) {
            return gathered.count;
        }
        return found;
    }
    gathered.open(*key, now.saturating_add(timeout_ms))
}

/// The datagram slot `at` completed: its header made the whole
/// datagram's (RFC 791 section 3.2: the offset-zero fragment's header with
/// More Fragments and the offset cleared and "TL <- TDL+(IHL*4)"; RFC 3168
/// section 5.3's ECN), then handled as a datagram that came whole.
fn reassembled<'a, M: Memory>(ip: &mut Ip<M>, now: u64, at: usize) -> Arrival<Above<'a>, Taken> {
    let slot = ip.reasm.slot(at);
    let unit = ip.reasm.unit_mut(at);
    let ecn = ecn_of(slot.ecn, unit[1]);
    if !ipv4::rejoin(unit, slot.head, ecn) {
        ip.reasm.free(at);
        return Arrival::Done;
    }
    let _ = now;
    if held(&ip.host, slot.cast, ip.reasm.unit(at)).is_some() {
        ip.reasm.hold(at);
        return Arrival::Held;
    }
    // Not for a transport: an Echo to this host is answered, as `deliver`
    // answers one that came whole; anything else is dropped.
    if let Some(h) = taken(ip.reasm.unit(at))
        && (h.protocol == ICMP)
        && matches!(
            ip.host.addressed4(h.source, h.destination, slot.cast),
            Cast4::Ours
        )
    {
        echo_whole(&mut ip.host, &h, ip.reasm.unit(at));
    }
    ip.reasm.free(at);
    Arrival::Done
}

/// An Echo Request `d` to this host, its header `h`, answered as `icmp`
/// answers one: its message checked, then the Echo Reply owed.
fn echo_whole<M: Memory>(host: &mut Host<M>, h: &V4, d: &[u8]) {
    if let Some(icmp::Message::V4EchoRequest(request)) = message_of(h, d) {
        echo(host, h, request, d);
    }
}

/// The record of the datagram reassembly completed, `unit`, its octets
/// in IP's reassembly memory, its first fragment's frame addressed as
/// `cast`: what `deliver` handed up when it completed (`reassembled`), read
/// again. An Echo is answered when it completes and goes no further, so
/// what is read here is a datagram for a transport or an ICMP error.
pub fn held<'a, M: Memory>(host: &Host<M>, cast: LinkCast, unit: &'a [u8]) -> Option<Above<'a>> {
    let Some(h) = taken(unit) else {
        return None;
    };
    let arrived = Arrived {
        cast: host.addressed4(h.source, h.destination, cast),
        link: cast,
        fragments: true,
    };
    if matches!(arrived.cast, Cast4::Not) {
        return None;
    }
    if h.protocol != ICMP {
        return Some(Up::Upward(Upward::Transport {
            protocol: h.protocol,
            d: datagram(host, &h, arrived.cast, arrived.link, &unit[..h.total_len]),
        }));
    }
    let Some(message) = message_of(&h, unit) else {
        return None;
    };
    if !error_kind(message) {
        return None;
    }
    quoted(host, &h, arrived, unit)
}

/// Reassembly of slot `at` timed out with its first fragment in hand:
/// Time Exceeded, code 1, about that fragment (RFC 1122 section 3.3.2: "an
/// ICMP Time Exceeded message sent to the source host (if fragment zero
/// has been received)"; RFC 792).
pub fn timed_out<M: Memory>(host: &mut Host<M>, gathered: &Reasm<M>, at: usize, now: u64) {
    let slot = gathered.slot(at);
    let unit = gathered.unit(at);
    // The first fragment as it came: its header, which says its Total
    // Length, and its data.
    let Ok(h) = ipv4::decode(&unit[..slot.head + slot.zero], Direction::Receive) else {
        return;
    };
    let error = icmp::Message::V4TimeExceeded { code: 1 };
    report(
        host,
        now,
        slot.cast,
        &h,
        &unit[..slot.head + slot.zero],
        error,
    );
}

/// A transport refused the datagram `p`, which came as `cast`: Destination
/// Unreachable, code 2 (protocol) when no transport takes its protocol, 3
/// (port) when the transport has no port for it (RFC 1122 sections
/// 3.2.2.1 and 4.1.3.1).
pub fn refused<M: Memory>(host: &mut Host<M>, now: u64, cast: LinkCast, p: &[u8], why: Refused) {
    let Some(h) = taken(p) else {
        return;
    };
    if h.protocol == ICMP {
        return;
    }
    let code = match why {
        Refused::Protocol => 2,
        Refused::Port => 3,
    };
    let error = icmp::Message::V4DestinationUnreachable {
        code,
        next_hop_mtu: NextHopMtu::Unused,
    };
    report(host, now, cast, &h, &p[..h.total_len], error);
}

/// The ICMP error `error` about the datagram whose header `h` describes and
/// whose octets begin `d`, which came as `cast`: the ICMP header and the
/// datagram's header and first eight octets of its data (RFC 792), to its
/// source; unless RFC 1122 section 3.2.2 forbids an error for it ("An ICMP
/// error message MUST NOT be sent as the result of receiving: an ICMP error
/// message, or a datagram destined to an IP broadcast or IP multicast
/// address, or a datagram sent as a link-layer broadcast, or a non-initial
/// fragment, or a datagram whose source address does not define a single
/// host"), or the rate limit holds it back.
fn report<M: Memory>(
    host: &mut Host<M>,
    now: u64,
    cast: LinkCast,
    h: &V4,
    d: &[u8],
    error: icmp::Message,
) {
    let addr_cast = host.addressed4(h.source, h.destination, cast);
    if !may_report4(h.source, addr_cast, cast) {
        return;
    }
    if h.fragment_offset != 0 {
        return;
    }
    if (h.protocol == ICMP) & !is_query(&d[h.header_len..]) {
        return;
    }
    if !host.limit.take(now) {
        return;
    }
    let quoted = if d.len() < h.header_len + 8 {
        d.len()
    } else {
        h.header_len + 8
    };
    send(host, (h.destination, h.source), error, &d[..quoted]);
}

/// Whether the ICMP message `message` is a query (Echo, Timestamp,
/// Information and their replies), about which an error may be sent; an
/// error, or one the ICMP codec cannot read, is not.
const fn is_query(message: &[u8]) -> bool {
    matches!(
        icmp::read(Family::V4, message),
        Ok(icmp::Header {
            message: icmp::Message::V4EchoReply(_)
                | icmp::Message::V4EchoRequest(_)
                | icmp::Message::V4TimestampRequest(_)
                | icmp::Message::V4TimestampReply(_)
                | icmp::Message::V4InformationRequest(_)
                | icmp::Message::V4InformationReply(_),
            ..
        })
    )
}
