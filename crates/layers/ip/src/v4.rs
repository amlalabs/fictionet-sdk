//! IPv4 (RFC 791, RFC 1122 section 3.2) and `ICMPv4` (RFC 792), its
//! headers read and written by `fictionet_proto_ip`'s IPv4 and ICMP codecs.

use fictionet_codec::checksum::internet;
use fictionet_core::layer::Arrival;
use fictionet_interface_datagrams::{
    Datagram, DatagramDelivery, DatagramEndpoints, DatagramSource, Errored, IcmpMessage, Specific,
    TooBig, Up, Upward,
};
use fictionet_interface_packets::{LinkCast, Taken};
use fictionet_proto_ip::icmp::{self, Echo, NextHopMtu};
use fictionet_proto_ip::ip::{Direction, protocol};
use fictionet_proto_ip::ipv4::{self, Header as V4, Outgoing};

use crate::id4::Tuple;
use crate::reasm::{Key, Phase, Placed, Reasm, Version, ecn_of};
use crate::routes::{is_unicast4, lookup4};
use crate::{
    Above, Acquiring, Address, Cidr4, Host, Ip, LINK_LOCAL_BROADCAST, Memory, Refused, UDP, mask4,
};

/// The header this host writes: twenty octets, no options.
pub const HEADER: usize = ipv4::HEADER_MIN;
/// ICMP's protocol number.
const ICMP: u8 = 1;

/// The header of a datagram `p` that came for this host, when it is one it
/// takes: one the IPv4 codec reads on delivery (RFC 1122 sections 3.2.1.1
/// and 3.2.1.2: "MUST silently discard"; RFC 791 3.1, its options; RFC
/// 1122 3.2.1.8 (c), no source route that is not complete).
#[cfg_attr(not(feature = "small"), inline(always))]
pub fn taken(p: &[u8]) -> Option<V4> {
    match ipv4::decode(p, Direction::Deliver) {
        Ok(h) => Some(h),
        Err(_) => None,
    }
}

/// Reads an incoming header after applying the host's source-route policy.
#[cfg_attr(not(feature = "small"), inline(always))]
fn taken_ingress(p: &[u8]) -> Option<V4> {
    let Some(h) = taken(p) else {
        return None;
    };
    if source_routed(&h, p) { None } else { Some(h) }
}

/// Whether the datagram `h` describes is a fragment: More Fragments, or a
/// nonzero Fragment Offset.
#[cfg_attr(not(feature = "small"), inline(always))]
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
    /// Not for it, but taken for the binding that acquires the host's
    /// address ([`Host::acquired4`]): never one of its addresses.
    Acquiring,
}

/// The directed broadcast address of `cidr`, when its prefix has one
/// (prefixes shorter than 31 bits; RFC 3021 /31 has none).
#[cfg_attr(not(feature = "small"), inline(always))]
const fn broadcast_of(cidr: Cidr4) -> Option<u32> {
    if cidr.prefix >= 31 {
        return None;
    }
    let mask = mask4(cidr.prefix);
    Some((cidr.address & mask) | !mask)
}

/// Whether this prefix accepts a source seen on the link.
#[cfg_attr(not(feature = "small"), inline(always))]
const fn source_allowed_by_prefix4(cidr: Cidr4, source: u32, loopback: bool) -> bool {
    if let Some(broadcast) = broadcast_of(cidr)
        && broadcast == source
    {
        return false;
    }
    (cidr.address != source) | loopback
}

/// How `destination` stands to this host after the interface address
/// `cidr`, given how it stood before it (`cast`): one of the host's
/// addresses, or the broadcast address of its prefix.
#[cfg_attr(not(feature = "small"), inline(always))]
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
    pub(crate) fn any_ip_ours4(&self, destination: u32) -> bool {
        self.any_ip_ours4_at(destination, self.now)
    }

    /// `any_ip_ours4` by the routes unexpired at `now`.
    pub(crate) fn any_ip_ours4_at(&self, destination: u32, now: u64) -> bool {
        if !self.config.any_ip {
            return false;
        }
        if !is_unicast4(destination) {
            return false;
        }
        let Some(gw) = lookup4(
            self.routes4.as_ref(),
            self.routes4_len,
            self.default4,
            destination,
            now,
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
    /// directed broadcast of one of the host's prefixes, a multicast group
    /// or a loopback address. Class E, which the RFC reserves "for
    /// experimental use", is taken, as Linux's `ip_route_input_slow` takes
    /// it. One of the host's addresses is allowed as a source on a loopback
    /// link. {0, 0} stays valid for a host learning its address.
    #[cfg_attr(not(feature = "small"), inline(always))]
    #[must_use]
    pub fn addressed4(&self, source: u32, destination: u32, link: LinkCast) -> Cast4 {
        self.addressed4_from(source, destination, link, self.config.loopback)
    }

    /// [`Self::addressed4`], where `own` says whether one of the host's
    /// addresses is allowed as the source: on a loopback link, and for a
    /// packet the host sent to itself.
    #[allow(
        clippy::inline_always,
        reason = "`addressed4` is this, asked for every packet"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn addressed4_from(&self, source: u32, destination: u32, link: LinkCast, own: bool) -> Cast4 {
        if (source >> 28 == 14)
            | broadcast_everywhere4(source)
            | (source >> 24 == 127)
            | (destination >> 24 == 127)
        {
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
            if !source_allowed_by_prefix4(cidr, source, own) {
                return Cast4::Not;
            }
            cast = classify4(cast, cidr, destination);
            at += 1;
        }
        if matches!(cast, Cast4::Ours) {
            if matches!(link, LinkCast::Broadcast) {
                return Cast4::Not;
            }
            return Cast4::Ours;
        }
        if matches!(cast, Cast4::Not) && (destination >> 28 == 14) && self.has_group4(destination) {
            return Cast4::Multicast;
        }
        if matches!(cast, Cast4::Not)
            && self.config.any_ip
            && !matches!(link, LinkCast::Broadcast)
            && self.any_ip_ours4(destination)
        {
            return Cast4::Ours;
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
/// sources). Nor for one sent as a link-layer multicast, which RFC 1122
/// leaves open: Linux's `__icmp_send` answers only a frame to this host
/// alone (`if (skb_in->pkt_type != PACKET_HOST) goto out;`).
#[cfg_attr(not(feature = "small"), inline(always))]
#[must_use]
const fn may_report4(source: u32, cast: Cast4, link: LinkCast) -> bool {
    matches!(cast, Cast4::Ours)
        & matches!(link, LinkCast::Unicast)
        & (source >> 24 != 0)
        & (source >> 28 != 15)
}

/// An IPv4 packet from the link (RFC 791 section 3.2, RFC 1122 section
/// 3.2.1), its frame addressed as `link`: its header checked, a fragment
/// reassembled, the whole datagram handed up with IP's facts about it
/// (`crates/interfaces/datagrams`' `Datagram`, its octets read in place), ICMP
/// answered here.
#[allow(
    clippy::inline_always,
    reason = "fusing IPv4 arrival with Chain::arrive lets LLVM thread Transport straight to TCP/UDP"
)]
#[cfg_attr(not(feature = "small"), inline(always))]
pub fn arrive<'a, M: Memory>(
    ip: &mut Ip<M>,
    now: u64,
    link: LinkCast,
    p: &'a [u8],
) -> Arrival<Above<'a>, Taken> {
    let Some(h) = taken_ingress(p) else {
        return Arrival::Done;
    };
    let cast = ip.host.addressed4(h.source, h.destination, link);
    if matches!(cast, Cast4::Not) {
        if matches!(ip.host.acquiring4, Acquiring::OnLink) {
            return acquired(&ip.host, link, p);
        }
        return Arrival::Done;
    }
    if is_fragment(&h) {
        return fragment(ip, now, link, p);
    }
    let arrived = Arrived { cast, link };
    deliver(&mut ip.host, now, &h, arrived, p)
}

/// A whole IPv4 packet the host sent to one of its own addresses, delivered
/// inside the host without going to the link: its own source address is
/// accepted even on an ordinary link.
#[cold]
#[inline(never)]
pub fn arrive_local<'a, M: Memory>(
    host: &mut Host<M>,
    now: u64,
    p: &'a [u8],
) -> Arrival<Above<'a>, Taken> {
    let Some(h) = taken_ingress(p) else {
        return Arrival::Done;
    };
    let cast = host.addressed4_from(h.source, h.destination, LinkCast::Unicast, true);
    if matches!(cast, Cast4::Not) || is_fragment(&h) {
        return Arrival::Done;
    }
    let arrived = Arrived {
        cast,
        link: LinkCast::Unicast,
    };
    deliver(host, now, &h, arrived, p)
}

/// Whether the validated IPv4 header carries a loose or strict source route.
#[cold]
#[inline(never)]
fn source_routed(h: &V4, p: &[u8]) -> bool {
    if h.header_len <= HEADER {
        return false;
    }
    let options = &p[HEADER..h.header_len];
    let mut at = 0;
    while at < options.len() {
        let kind = options[at];
        if kind == 0 {
            return false;
        }
        if kind == 1 {
            at += 1;
            continue;
        }
        if at + 1 >= options.len() {
            return false;
        }
        if (kind == 131) | (kind == 137) {
            return true;
        }
        let len = options[at + 1] as usize;
        at += if len < 2 { 2 } else { len };
    }
    false
}

/// A datagram `addressed4` found not destined for the host while a
/// binding acquires its address: handed up for that binding when the host
/// takes it for the acquisition ([`Host::acquired4`]), else discarded
/// (RFC 1122 section 3.2.1.3).
#[cold]
#[inline(never)]
fn acquired<'a, M: Memory>(
    host: &Host<M>,
    link: LinkCast,
    p: &'a [u8],
) -> Arrival<Above<'a>, Taken> {
    // Read again here, off the path every datagram takes.
    let Some(h) = taken_ingress(p) else {
        return Arrival::Done;
    };
    if !host.acquired4(&h, link) {
        return Arrival::Done;
    }
    Arrival::Up(Up::Upward(Upward::Transport {
        protocol: h.protocol,
        d: datagram(host, &h, Cast4::Acquiring, link, &p[..h.total_len]),
    }))
}

impl<M: Memory> Host<M> {
    /// Whether the host takes the datagram `h`, which is not destined for
    /// it, for the binding that acquires its address (`acquiring4`): a
    /// binding acquires it on a link that addresses its frames, the frame
    /// came to this interface's own link address, the datagram is UDP and
    /// whole, its destination a unicast address (RFC 2131 section 4.1: the
    /// server "unicasts DHCPOFFER and DHCPACK messages to the client's
    /// hardware address and 'yiaddr' address"), and its source valid as
    /// `addressed4` requires.
    #[must_use]
    pub fn acquired4(&self, h: &V4, link: LinkCast) -> bool {
        if !matches!(self.acquiring4, Acquiring::OnLink)
            | !matches!(link, LinkCast::Unicast)
            | (h.protocol != UDP)
            | is_fragment(h)
            | !is_unicast4(h.destination)
            | (h.source >> 28 == 14)
            | broadcast_everywhere4(h.source)
            | (h.source >> 24 == 127)
        {
            return false;
        }
        let addresses = self.v4.as_ref();
        let mut at = 0;
        while at < self.v4_len {
            let cidr = addresses[at];
            if !source_allowed_by_prefix4(cidr, h.source, self.config.loopback) {
                return false;
            }
            if let Some(b) = broadcast_of(cidr)
                && b == h.destination
            {
                return false;
            }
            at += 1;
        }
        true
    }
}

/// How a whole datagram came: how its destination stands to this host and
/// how the link addressed its frame (the offset-zero fragment's).
#[derive(Clone, Copy, Debug)]
pub struct Arrived {
    /// How the destination stands to this host.
    pub cast: Cast4,
    /// How the link addressed the frame.
    pub link: LinkCast,
}

/// A whole datagram `d` for this host: ICMP answered here, an ICMP error
/// handed to the transport it quotes, anything else handed up.
// Called by the datagram path and by reassembly: inlined into both, so
// the datagram path is one body.
#[cfg_attr(not(feature = "small"), inline(always))]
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
#[cfg_attr(not(feature = "small"), inline(always))]
fn datagram<'a, M: Memory>(
    host: &Host<M>,
    h: &V4,
    cast: Cast4,
    link: LinkCast,
    packet: &'a [u8],
) -> Datagram<&'a [u8]> {
    let ours = matches!(cast, Cast4::Ours);
    let directed = matches!(cast, Cast4::Broadcast) & (h.destination != u32::MAX);
    let endpoints = DatagramEndpoints::V4 {
        source: h.source,
        destination: h.destination,
    };
    Datagram {
        packet,
        endpoints,
        traffic_class: h.tos,
        delivery: match link {
            LinkCast::Broadcast => DatagramDelivery::Broadcast,
            LinkCast::Multicast => DatagramDelivery::Multicast,
            LinkCast::Unicast => match cast {
                Cast4::Broadcast => DatagramDelivery::Broadcast,
                Cast4::Multicast => DatagramDelivery::Multicast,
                Cast4::Ours | Cast4::Acquiring | Cast4::Not => DatagramDelivery::Unicast,
            },
        },
        // Admission has already refused broadcast and multicast sources.
        source_class: if h.source >> 24 == 0 {
            DatagramSource::Unspecified
        } else {
            DatagramSource::Unicast
        },
        start: h.header_len as u32,
        end: h.total_len as u32,
        specific: if matches!(cast, Cast4::Acquiring) {
            Specific::Acquiring
        } else {
            specific(host, ours)
        },
        link,
        reply_allowed: may_report4(h.source, cast, link),
        directed_broadcast: directed,
        // `addressed4` refused a directed-broadcast source.
        source_directed_broadcast: false,
        from_outside: true,
        source_anycast: false,
        options_start: HEADER as u8,
        options_apart: 0,
    }
}

/// The specific destination of a datagram to this host (RFC 1122
/// 3.2.1.3): its destination when that is one of the host's addresses,
/// else the host's first address.
#[cfg_attr(not(feature = "small"), inline(always))]
fn specific<M: Memory>(host: &Host<M>, ours: bool) -> Specific {
    if ours {
        Specific::Destination
    } else if host.v4_len > 0 {
        Specific::Own4(host.v4.as_ref()[0].address.to_be_bytes())
    } else {
        Specific::Unknown
    }
}

/// Whether `target` is forbidden as the destination of an IPv4 Echo Reply
/// (RFC 1122 section 3.2.1.3): `0/8`, `127/8`, `255.255.255.255`, multicast,
/// or a directed broadcast of this host. A Class E source is answered, as
/// Linux answers one.
fn reply_target_forbidden<M: Memory>(host: &Host<M>, target: u32) -> bool {
    if (target >> 24 == 0) | (target >> 24 == 127) | (target >> 28 == 14) | (target == u32::MAX) {
        return true;
    }
    let addresses = host.v4.as_ref();
    let mut at = 0;
    let mut bad = false;
    while (at < host.v4_len) & !bad {
        if let Some(b) = broadcast_of(addresses[at])
            && b == target
        {
            bad = true;
        }
        at += 1;
    }
    bad
}

/// Whether `address` is a broadcast address at every host: the limited one, or
/// the one of the link-local prefix. Both end in 255.255, so one compare
/// answers for almost every packet.
#[allow(
    clippy::inline_always,
    reason = "asked for the source of every packet that arrives"
)]
#[cfg_attr(not(feature = "small"), inline(always))]
const fn broadcast_everywhere4(address: u32) -> bool {
    address & 0xffff == 0xffff && (address == u32::MAX || address == LINK_LOCAL_BROADCAST)
}

/// Whether the link sends a datagram whose next hop is `address` to its
/// broadcast address: a broadcast address of `host` ([`broadcast4`]), or the
/// one of the link-local prefix. RFC 1122 section 3.3.6: "When a host sends a
/// datagram to a link-layer broadcast address, the IP destination address
/// MUST be a legal IP broadcast or IP multicast address."
pub fn broadcast_hop4<M: Memory>(host: &Host<M>, address: u32) -> bool {
    address == LINK_LOCAL_BROADCAST || broadcast4(host, address)
}

/// Whether `address` is a broadcast address of `host`: the limited
/// broadcast, or the directed broadcast of one of its prefixes.
pub fn broadcast4<M: Memory>(host: &Host<M>, address: u32) -> bool {
    if address == u32::MAX {
        return true;
    }
    let addresses = host.v4.as_ref();
    let mut at = 0;
    let mut hit = false;
    while (at < host.v4_len) & !hit {
        if let Some(b) = broadcast_of(addresses[at])
            && b == address
        {
            hit = true;
        }
        at += 1;
    }
    hit
}

/// Whether `gateway` lies on a connected subnet of one of `host`'s IPv4
/// addresses (RFC 1122 section 3.2.2.2).
pub fn on_arrival_net<M: Memory>(host: &Host<M>, gateway: u32) -> bool {
    let addresses = host.v4.as_ref();
    let mut at = 0;
    let mut hit = false;
    while (at < host.v4_len) & !hit {
        let cidr = addresses[at];
        let mask = mask4(cidr.prefix);
        if (cidr.address & mask) == (gateway & mask) {
            hit = true;
        }
        at += 1;
    }
    hit
}

/// Handles a received `ICMPv4` Redirect message (type 5, RFC 1122 section
/// 3.2.2.2): updates the host's Redirect cache when valid and sent by the
/// current first hop for the quoted datagram.
fn handle_redirect<M: Memory>(host: &mut Host<M>, sender: u32, message: &[u8]) {
    if message.len() < 28 {
        return;
    }
    let code = message[1];
    if code > 3 {
        return;
    }
    let gateway = u32::from_be_bytes([message[4], message[5], message[6], message[7]]);
    let q = &message[8..];
    if (q.len() < 20)
        | ((q[0] >> 4) != 4)
        | ((q[0] & 0x0f) < 5)
        | (q.len() < ((q[0] & 0x0f) as usize) * 4)
    {
        return;
    }
    if !on_arrival_net(host, gateway) {
        return;
    }
    // RFC 1122 3.2.1.3: an address in 0.0.0.0/8 is only ever a source, and
    // a multicast address names no one gateway; Linux's ip_rt_redirect drops
    // both.
    if ((gateway >> 24) == 0) | ((gateway >> 28) == 0xe) {
        return;
    }
    // RFC 1122 3.3.6: a broadcast address as the gateway would send unicast
    // datagrams to the link-layer broadcast address.
    if broadcast_hop4(host, gateway) {
        return;
    }
    // The path's datagrams cannot go on by this host itself (an
    // address it holds, or takes datagrams for under `any_ip`), and a gateway
    // that names itself changes no route; Linux drops both.
    if gateway == sender {
        return;
    }
    if host.sends_from4(gateway) {
        return;
    }
    let q_tos = q[1];
    let q_src = u32::from_be_bytes([q[12], q[13], q[14], q[15]]);
    // RFC 1122 3.2.2.2: a Redirect corrects this host's routing. One that
    // quotes a datagram the host does not send, from an address that is not
    // its own, is dropped, as Linux drops it.
    if !host.sends_from4(q_src) {
        return;
    }
    let q_dst = u32::from_be_bytes([q[16], q[17], q[18], q[19]]);
    if host.is_direct4(q_src, q_dst) {
        return;
    }
    // An address of the host's own, taken in under `any_ip`, has no gateway
    // to correct; Linux drops this one too.
    if host.any_ip_ours4(q_dst) {
        return;
    }
    let Some(hop) = host.next_hop4_for_at(q_src, q_dst, q_tos, host.now) else {
        return;
    };
    if hop != sender {
        return;
    }
    // The sender is the route's router, or one that router's Redirect, still
    // standing, sent this path to: either way the route's router is marked.
    let Some(router) = host.route4_at(q_dst, host.now) else {
        return;
    };
    // The cache holds one redirect: messages owed on the path it held go
    // by that path's own first hop again once it is replaced.
    let replaced = host.redirect4_set
        & ((host.redirect4_src != q_src)
            | (host.redirect4_dst != q_dst)
            | (host.redirect4_tos != q_tos));
    let (old_src, old_dst, old_tos) = (host.redirect4_src, host.redirect4_dst, host.redirect4_tos);
    host.redirect4_set = false;
    if replaced && let Some(back) = host.next_hop4_for_at(old_src, old_dst, old_tos, host.now) {
        host.icmp.reroute4(old_src, old_dst, old_tos, back);
    }
    host.redirect4_src = q_src;
    host.redirect4_dst = q_dst;
    host.redirect4_tos = q_tos;
    host.redirect4_set = true;
    host.redirect4_gw = gateway;
    host.redirect4_router = router;
    host.last4 = (0, None);
    host.last4_until = u64::MAX;
    // RFC 1122 3.2.2.2: "A host receiving a Redirect message MUST update its
    // routing information accordingly": the messages already owed on that
    // path leave by the new gateway too.
    host.icmp.reroute4(q_src, q_dst, q_tos, gateway);
}

/// An ICMP message to this host, checked (RFC 792: its checksum; RFC
/// 1122 section 3.2.2): an Echo Request of any code to one of this host's
/// addresses answered, a valid Redirect applied to the route cache (RFC
/// 1122 section 3.2.2.2), an error handed to the transport whose datagram
/// it quotes (RFC 1122 section 3.2.2: "the IP protocol number MUST be
/// extracted from the original header and used to select the appropriate
/// transport protocol entity"), anything else dropped.
// Off the datagram path: kept out of line so `deliver` stays small enough
// to inline wherever it is called.
#[cold]
#[inline(never)]
fn icmp<'a, M: Memory>(
    host: &mut Host<M>,
    now: u64,
    arrived: Arrived,
    d: &'a [u8],
) -> Arrival<Above<'a>, Taken> {
    // Read again here rather than handed over: the datagram path keeps its
    // header in registers.
    let Some(h) = taken_ingress(d) else {
        return Arrival::Done;
    };
    let message = &d[h.header_len..h.total_len];
    if (message.len() < 8) | (internet(message) != 0) {
        let now = host.tick(now);
        if host.routes4_len != 0 {
            host.set_now(now);
        }
        return Arrival::Done;
    }
    let kind = message[0];
    if kind == 8 {
        // One longer than any datagram this host puts together is not
        // answered (RFC 1122 section 3.3.2).
        if matches!(arrived.cast, Cast4::Ours) && HEADER + message.len() <= host.icmp.longest() {
            if !host.room_for_answer(now, HEADER + message.len()) {
                return Arrival::Done;
            }
            let now = host.tick(now);
            if host.routes4_len != 0 {
                host.set_now(now);
            }
            let request = Echo {
                identifier: u16::from_be_bytes([message[4], message[5]]),
                sequence: u16::from_be_bytes([message[6], message[7]]),
            };
            echo(host, &h, request, d);
            return Arrival::Done;
        }
        let now = host.tick(now);
        if host.routes4_len != 0 {
            host.set_now(now);
        }
        return Arrival::Done;
    }
    if kind == 5 {
        let now = host.tick(now);
        if host.routes4_len != 0 {
            host.set_now(now);
        }
        handle_redirect(host, h.source, message);
        return Arrival::Done;
    }
    let now = host.tick(now);
    if host.routes4_len != 0 {
        host.set_now(now);
    }
    if (kind != 3) & (kind != 11) & (kind != 12) {
        return Arrival::Done;
    }
    // A Fragmentation Needed changes the path only once the transport the
    // quote names has taken it ([`Ip::path_too_big`]).
    match quoted(host, &h, arrived, d) {
        Some(e) => Arrival::Up(e),
        None => Arrival::Done,
    }
}

/// The IPv4 path to `destination` that `t` reports, from a Fragmentation
/// Needed a transport took (RFC 1191 sections 5 and 6): its Next-Hop MTU
/// when less than the quoted datagram, or from a router that reports none,
/// the plateau below the quoted datagram (RFC 1191 section 7). A path to
/// no unicast address, or a quote with no data, changes nothing.
pub fn lower_path<M: Memory>(host: &mut Host<M>, destination: u32, t: TooBig) {
    if !is_unicast4(destination) {
        return;
    }
    let (total, header_len) = t.quoted;
    if (total <= 68) | (total <= header_len) {
        return;
    }
    let announced = t.mtu as u16;
    if announced == 0 {
        let estimate = host.payload_max4(destination) + HEADER as u32;
        let corrected = if u32::from(total) >= estimate {
            total.saturating_sub(header_len)
        } else {
            total
        };
        let plateaus = [32_000, 17_914, 8166, 4352, 2002, 1492, 1006, 508, 296];
        let mut index = 0;
        while index < plateaus.len() {
            let plateau = plateaus[index];
            if plateau < corrected {
                host.lower_pmtu4(destination, plateau);
                return;
            }
            index += 1;
        }
        host.lower_pmtu4(destination, 68);
    } else if announced < total {
        host.lower_pmtu4(destination, announced.max(68));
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
    if quote.len() < 20 {
        return None;
    }
    let ver = quote[0] >> 4;
    let ihl = (quote[0] & 0x0f) as usize;
    if (ver != 4) | (ihl < 5) {
        return None;
    }
    let protocol = quote[9];
    if protocol == ICMP {
        return None;
    }
    let raw_header = ihl * 4;
    let header = if raw_header < quote.len() {
        raw_header
    } else {
        quote.len()
    };
    if protocol == protocol::TCP && quote.len() - header < 8 {
        return None;
    }
    Some(Up::Upward(Upward::Error {
        protocol,
        e: Errored {
            packet: &d[..h.total_len],
            control_endpoints: DatagramEndpoints::V4 {
                source: h.source,
                destination: h.destination,
            },
            quoted_endpoints: DatagramEndpoints::V4 {
                source: u32::from_be_bytes([quote[12], quote[13], quote[14], quote[15]]),
                destination: u32::from_be_bytes([quote[16], quote[17], quote[18], quote[19]]),
            },
            quoted_ip_len: u16::from_be_bytes([quote[2], quote[3]]),
            quoted_header_len: raw_header as u16,
            icmp: IcmpMessage::read_fields(d, h.header_len),
            start: h.header_len as u32,
            upper: (h.header_len + 8 + header) as u32,
            end: h.total_len as u32,
            protocol,
            hop_limit: h.ttl,
            fragment_header: false,
            specific: specific(host, matches!(arrived.cast, Cast4::Ours)),
        },
    }))
}

/// The ICMP message `message` from this host's `from` to `to`, the
/// datagram written into the next place of the ICMP queue and queued for
/// the next hop to `to`: its octets after the IP and ICMP headers, `data`,
/// copied in first, then the ICMP header and its checksum, then the IP
/// header (RFC 792; RFC 791 3.1). Don't Fragment is clear, as Linux's ICMP
/// socket leaves it (`IP_PMTUDISC_DONT`): a router with a narrower next link
/// cuts the message into fragments and does not drop it. One longer than the
/// path carries leaves in fragments.
fn send<M: Memory>(host: &mut Host<M>, ends: (u32, u32), message: icmp::Message, data: &[u8]) {
    let (from, to) = ends;
    let Some(hop) = host.next_hop4_for(from, to, 0) else {
        return;
    };
    reply_to(host, ends, hop, message, data);
}

/// Writes `message` from `ends.0` to `ends.1` into the ICMP queue for `hop`.
fn reply_to<M: Memory>(
    host: &mut Host<M>,
    ends: (u32, u32),
    hop: Address,
    message: icmp::Message,
    data: &[u8],
) {
    let (from, to) = ends;
    let length = HEADER + 8 + data.len();
    let path = host.payload_max4(to) as usize;
    let piece = if 8 + data.len() > path {
        path / 8 * 8
    } else {
        0
    };
    let ttl = host.config.hop_limit;
    let lifetime = host.identification_lifetime();
    let waiting = host.icmp.len > 0;
    let Some(out) = host.icmp.slot(length) else {
        return;
    };
    out[HEADER + 8..].copy_from_slice(data);
    let header = icmp::Header {
        checksum: 0,
        message,
    };
    if !matches!(icmp::write(&header, &mut out[HEADER..]), Ok(8)) {
        return;
    }
    let _ = icmp::seal4(&mut out[HEADER..]);
    let tuple = Tuple {
        source: from,
        destination: to,
        protocol: ICMP,
    };
    let outgoing = Outgoing {
        tos: 0,
        identification: host.ident4.take(tuple, host.now, lifetime, waiting),
        dont_fragment: false,
        ttl,
        protocol: ICMP,
        source: from,
        destination: to,
    };
    if !ipv4::write(out, &outgoing) {
        return;
    }
    host.icmp.push_fragmented(length, hop, piece, 0);
}

/// An ICMP Echo `request` in the datagram `p` to this host, its header `h`,
/// answered with an Echo Reply of the same identifier, sequence number and
/// data (RFC 792, RFC 1122 section 3.2.2.6), from the address it was sent
/// to. Ingress has already discarded source-routed requests and fragments.
fn echo<M: Memory>(host: &mut Host<M>, h: &V4, request: Echo, p: &[u8]) {
    // RFC 1122 3.2.1.3 (a), (b): a this-network source ({0, n}) names no
    // host a reply can go to.
    if h.source >> 24 == 0 {
        return;
    }
    let data = &p[h.header_len + 8..h.total_len];
    if reply_target_forbidden(host, h.source) {
        return;
    }
    // The clock has moved since the request was taken: the route that gave
    // its destination to the host under `any_ip` may have expired by now
    // (RFC 1122 3.2.1.3: "the IP source address MUST be one of its own IP
    // addresses").
    if !host.sends_from4(h.destination) {
        return;
    }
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
    // Read again here rather than handed over: taking `&h` would spill V4
    // to the stack on the non-fragmented datagram hot path.
    let Some(h) = taken_ingress(p) else {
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
    if (data.len() > ip.reasm.data_max) || (start > ip.reasm.data_max - data.len()) {
        return Arrival::Done;
    }
    let eff = if now > ip.host.now { now } else { ip.host.now };
    let end = start + data.len();
    let key = Key {
        version: Version::V4,
        source: u128::from(h.source),
        destination: u128::from(h.destination),
        protocol: h.protocol,
        id: u32::from(h.identification),
    };
    ip.expire_key(&key, eff);
    // A fragment with no data is dropped, as in Linux (`ip_frag_queue`,
    // `end == offset`): it ends the reassembly of its datagram, and with
    // none on hand it changes nothing. It opens no slot, so it gives up no
    // other datagram.
    if data.is_empty() {
        let at = ip.reasm.find(&key);
        if at < ip.reasm.count {
            ip.host.now = eff;
            ip.reasm.free(at);
        }
        return Arrival::Done;
    }
    if ip.unplaced(&key) {
        return Arrival::Done;
    }
    // The deadlines were judged at `eff`: no later call judges them earlier.
    ip.host.now = eff;
    let at = slot_for(
        &mut ip.reasm,
        &key,
        eff,
        ip.host.config.reassembly_timeout_ms,
    );
    if at == ip.reasm.count {
        return Arrival::Done;
    }
    let now = eff;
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
    if matches!(ip.reasm.place_ipv4(at, start, end, data), Placed::Overlap) {
        ip.reasm.free(at);
        return Arrival::Done;
    }
    if (start == 0) && (ip.reasm.slots.as_ref()[at].head == 0) {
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
/// room, or the slot was given up. When every slot is in use, the incomplete
/// datagram that was begun first is given up for the new one (`rfc/ip`'s
/// DEVIATIONS, "Reassembly uses fixed storage"). The expired ones have ended
/// before, each with its Time Exceeded (`Ip::expire_key`).
pub fn slot_for<M: Memory>(gathered: &mut Reasm<M>, key: &Key, now: u64, timeout_ms: u64) -> usize {
    let found = gathered.find(key);
    if found < gathered.count {
        if matches!(gathered.slots.as_ref()[found].phase, Phase::Abandoned) {
            return gathered.count;
        }
        return found;
    }
    let at = gathered.open(*key, now, timeout_ms);
    if at < gathered.count {
        return at;
    }
    gathered.open_oldest(*key, now, timeout_ms)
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
    if held(&ip.host, slot.cast, ip.reasm.unit(at)).is_some() {
        ip.reasm.hold(at);
        return Arrival::Held;
    }
    // Handle ICMP for this host even when no transport takes the notice.
    if let Some(h) = taken(ip.reasm.unit(at))
        && (h.protocol == ICMP)
    {
        let cast = ip.host.addressed4(h.source, h.destination, slot.cast);
        if !matches!(cast, Cast4::Not) {
            let unit = ip.reasm.unit(at);
            let message = &unit[h.header_len..h.total_len];
            if (message.len() >= 8) & (internet(message) == 0) {
                let kind = message[0];
                if (kind == 8) & matches!(cast, Cast4::Ours) {
                    let request = Echo {
                        identifier: u16::from_be_bytes([message[4], message[5]]),
                        sequence: u16::from_be_bytes([message[6], message[7]]),
                    };
                    if ip.host.room_for_answer(now, HEADER + message.len()) {
                        echo(&mut ip.host, &h, request, unit);
                    }
                } else if kind == 5 {
                    handle_redirect(&mut ip.host, h.source, message);
                }
            }
        }
    }
    ip.reasm.free(at);
    Arrival::Done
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
    let message = &unit[h.header_len..h.total_len];
    if (message.len() < 8) | (internet(message) != 0) {
        return None;
    }
    let kind = message[0];
    if (kind != 3) & (kind != 11) & (kind != 12) {
        return None;
    }
    quoted(host, &h, arrived, unit)
}

/// Selects an own IPv4 source address for an `ICMPv4` Time Exceeded reply back
/// to `src`: prefers `dst` (the fragment's destination), falling back to any
/// interface address with a route to `src` (RFC 1122 section 3.3.4.2).
fn source_for_error4<M: Memory>(host: &Host<M>, dst: u32, src: u32) -> u32 {
    if host.next_hop4_for(dst, src, 0).is_some() {
        return dst;
    }
    let addresses = host.v4.as_ref();
    let mut i = 0;
    while i < host.v4_len {
        let candidate = addresses[i].address;
        if host.next_hop4_for(candidate, src, 0).is_some() {
            return candidate;
        }
        i += 1;
    }
    dst
}

/// Reassembly of slot `at` timed out with its first fragment in hand:
/// Time Exceeded, code 1, about that fragment (RFC 1122 section 3.3.2: "an
/// ICMP Time Exceeded message sent to the source host (if fragment zero
/// has been received)"; RFC 792).
pub fn timed_out<M: Memory>(host: &mut Host<M>, gathered: &Reasm<M>, at: usize) {
    let slot = gathered.slot(at);
    if !matches!(slot.cast, LinkCast::Unicast) {
        return;
    }
    if (slot.head < HEADER) | (slot.head > 60) {
        return;
    }
    let unit = gathered.unit(at);
    let total = slot.head + slot.zero;
    if unit.len() < total {
        return;
    }
    let first = &unit[..total];
    let src = slot.key.source as u32;
    let dst = slot.key.destination as u32;
    let addr_cast = host.addressed4(src, dst, slot.cast);
    if !may_report4(src, addr_cast, slot.cast) {
        return;
    }
    if (slot.key.protocol == ICMP) && is_icmp_error(&first[slot.head..]) {
        return;
    }
    let from = source_for_error4(host, dst, src);
    let error = icmp::Message::V4TimeExceeded { code: 1 };
    let quote = cut_to_fit(host, src, first);
    // It may take the octets that answers leave free.
    if !host.icmp.make_room(0, HEADER + 8 + quote.len()) {
        return;
    }
    send(host, (from, src), error, quote);
}

/// The octets of the longest ICMP error, as Linux's `__icmp_send` has it.
pub const ERROR_MAX: usize = 576;

/// What an ICMP error to `to` quotes of the datagram `quote`: as much as
/// [`ERROR_MAX`] octets and the path's MTU hold. RFC 1122
/// section 3.2.2 asks for "at least the first 8 data octets".
fn cut_to_fit<'a, M: Memory>(host: &Host<M>, to: u32, quote: &'a [u8]) -> &'a [u8] {
    let path = host.payload_max4(to) as usize + HEADER;
    let most = if path < ERROR_MAX { path } else { ERROR_MAX };
    let room = most.saturating_sub(HEADER + 8);
    if quote.len() > room {
        &quote[..room]
    } else {
        quote
    }
}

/// A transport refused the datagram `p`, which came as `cast`: Destination
/// Unreachable, code 2 (protocol) when no transport takes its protocol, 3
/// (port) when the transport has no port for it (RFC 1122 sections
/// 3.2.2.1 and 4.1.3.1). `own` when the host sent it to itself.
pub fn refused<M: Memory>(
    host: &mut Host<M>,
    now: u64,
    cast: LinkCast,
    own: bool,
    p: &[u8],
    why: Refused,
) {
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
    report(host, now, (cast, own), &h, &p[..h.total_len], error);
}

/// The ICMP error `error` about the datagram whose header `h` describes and
/// whose octets are `d`, which came as `cast`, from the host itself when
/// `own`, to its source: the ICMP header and what [`cut_to_fit`] leaves of
/// the datagram; unless RFC 1122 section 3.2.2 forbids an error for it ("An ICMP
/// error message MUST NOT be sent as the result of receiving: an ICMP error
/// message, or a datagram destined to an IP broadcast or IP multicast
/// address, or a datagram sent as a link-layer broadcast, or a non-initial
/// fragment, or a datagram whose source address does not define a single
/// host"), or the rate limit holds back one that leaves the host.
fn report<M: Memory>(
    host: &mut Host<M>,
    now: u64,
    (cast, own): (LinkCast, bool),
    h: &V4,
    d: &[u8],
    error: icmp::Message,
) {
    let own_source = own || host.config.loopback;
    let addr_cast = host.addressed4_from(h.source, h.destination, cast, own_source);
    if !may_report4(h.source, addr_cast, cast) {
        return;
    }
    if h.fragment_offset != 0 {
        return;
    }
    if (h.protocol == ICMP) && is_icmp_error(&d[h.header_len..]) {
        return;
    }
    // An error that cannot leave (no first hop, no place among the owed
    // messages) takes no token, as in `v6::report`: the rate is of the errors
    // sent (RFC 1812 section 4.3.2.8, which is for routers).
    let hop = if own {
        Some(Address::v4(h.source))
    } else {
        host.next_hop4_for(h.destination, h.source, 0)
    };
    let Some(hop) = hop else {
        return;
    };
    let quote = cut_to_fit(host, h.source, d);
    if !host.room_for_answer(now, HEADER + 8 + quote.len()) {
        return;
    }
    // Linux limits no error inside the host ("No rate limit on loopback",
    // `icmpv4_xrlim_allow`, net/ipv4/icmp.c, v6.12).
    let allowed = own || host.limit4.take(now);
    if !allowed {
        return;
    }
    reply_to(host, (h.destination, h.source), hop, error, quote);
}

/// Whether the `ICMPv4` message `message` is one no ICMP error may be sent
/// about: an ICMP error (types 3, 4, 5, 11 and 12, RFC 1122 section
/// 3.2.2), or a type Linux counts as one. RFC 1122 says nothing of the
/// rest; Linux's `__icmp_send` sends no error about types 1, 2, 6, 7, 9
/// and 10 (`icmp_pointers[].error`), any type above 18 ("Assume any
/// unknown ICMP type is an error"), or a message too short to hold its
/// type.
const fn is_icmp_error(message: &[u8]) -> bool {
    message.is_empty() || matches!(message[0], 1..=7 | 9..=12 | 19..)
}
