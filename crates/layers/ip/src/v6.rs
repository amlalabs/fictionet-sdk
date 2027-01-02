//! IPv6 (RFC 8200, RFC 4291) and `ICMPv6` (RFC 4443), its headers read and
//! written by `fictionet_proto_ip`'s IPv6 and ICMP codecs.

use fictionet_core::layer::Arrival;
use fictionet_interface_datagrams::{
    Datagram, DatagramEndpoints, Errored, IcmpMessage, Specific, Up, Upward,
};
use fictionet_interface_packets::{LinkCast, Taken};
use fictionet_proto_ip::icmp::{self, Echo, Family};
use fictionet_proto_ip::ip::protocol;
use fictionet_proto_ip::ipv6::{self, Error as Refusal, Outgoing, Packet as V6, Tail};

use crate::reasm::{HEAD, Key, Overlaps, Placed, Reasm, Version, ecn_of};
use crate::routes::{is_unicast6, lookup6};
use crate::v4::slot_for;
use crate::{Above, Host, Ip, Memory, Refused};

/// The fixed header.
pub const HEADER: usize = ipv6::HEADER;
/// `ICMPv6`'s next-header value.
const ICMP6: u8 = ipv6::ICMPV6;
/// The minimum IPv6 MTU (RFC 8200 section 5), which no `ICMPv6` error
/// exceeds (RFC 4443 section 2.4 (c)).
pub const MTU_MIN: usize = 1280;
/// The reassembly timeout, in milliseconds (RFC 8200 section 4.5:
/// "within 60 seconds of the reception of the first-arriving fragment").
const REASSEMBLY_MS: u64 = 60_000;

/// A Parameter Problem the packet earns (RFC 4443 section 3.4).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Problem {
    /// The code.
    pub code: u8,
    /// The pointer: the offset of the octet at fault.
    pub pointer: u32,
    /// Whether it goes even for a multicast destination or a link
    /// multicast or broadcast: an option of action 10 (RFC 8200 section
    /// 4.2, RFC 4443 section 2.4 (e.3)).
    pub group: bool,
}

/// The Parameter Problem a packet the IPv6 codec read as `decoded` earns
/// (`rfc/ip`'s `Ipv6Error.report` and `AllowedReport`), or `None` for one
/// with no message: a packet with nothing wrong, no packet there, an
/// extension header or an option past its header (whose report is a SHOULD),
/// or an option of action 01. This node has no `IPsec`, so 50 and 51 are Next
/// Header values it does not recognize (RFC 8200 section 4): an
/// Authentication Header or ESP earns the same whole or malformed.
const fn problem_of(decoded: &Result<V6, Refusal>) -> Option<Problem> {
    let (code, pointer, group) = match *decoded {
        Err(Refusal::OptionUnrecognized(at, action)) => {
            if action < 2 {
                return None;
            }
            (2, at, action == 2)
        }
        Ok(V6 {
            tail: Tail::Ipsec { .. },
            field: at,
            ..
        })
        | Err(Refusal::HopByHopMisplaced(at) | Refusal::IpsecMalformed { field: at, .. }) => {
            (1, at, false)
        }
        Err(
            Refusal::RoutingUnrecognized(at)
            | Refusal::FragmentCut(at)
            | Refusal::FragmentTooLong(at)
            | Refusal::JumboMalformed(at),
        ) => (0, at, false),
        Err(Refusal::FragmentMisaligned) => (0, 4, false),
        Err(Refusal::FirstFragmentIncomplete) => (3, 0, false),
        Ok(_)
        | Err(
            Refusal::Truncated
            | Refusal::BadVersion
            | Refusal::ExtOverrun(_)
            | Refusal::OptionOverrun(_)
            | Refusal::OptionLimit(_),
        ) => return None,
    };
    if pointer > u32::MAX as usize {
        return None;
    }
    Some(Problem {
        code,
        pointer: pointer as u32,
        group,
    })
}

/// The solicited-node multicast address of `address` (RFC 4291 section
/// 2.7.1).
#[must_use]
pub const fn solicited_node(address: u128) -> u128 {
    0xff02_0000_0000_0000_0000_0001_ff00_0000 | (address & 0x00ff_ffff)
}

/// The interface-local all-nodes address `ff01::1` (RFC 4291 section 2.7.1).
const ALL_NODES_1: u128 = 0xff01_0000_0000_0000_0000_0000_0000_0001;
/// The link-local all-nodes address `ff02::1` (RFC 4291 section 2.7.1).
const ALL_NODES_2: u128 = 0xff02_0000_0000_0000_0000_0000_0000_0001;

impl<M: Memory> Host<M> {
    /// Whether `destination` is accepted via `any_ip`: `any_ip` is enabled,
    /// `destination` is a valid IPv6 unicast address not reported as a
    /// duplicate (RFC 4862 section 5.4.5), and its longest-prefix unexpired
    /// static route points to one of this node's own IPv6 addresses.
    #[cold]
    #[inline(never)]
    pub(crate) fn any_ip_ours6(&self, destination: u128) -> bool {
        self.any_ip_ours6_at(destination, self.now)
    }

    /// `any_ip_ours6` by the routes unexpired at `now`.
    pub(crate) fn any_ip_ours6_at(&self, destination: u128, now: u64) -> bool {
        if !self.config.any_ip {
            return false;
        }
        if !is_unicast6(destination) || self.six.is_duplicate(destination) {
            return false;
        }
        let Some(gw) = lookup6(
            self.routes6.as_ref(),
            self.routes6_len,
            self.default6,
            destination,
            now,
        ) else {
            return false;
        };
        self.own6(gw)
    }

    /// Whether `destination` is this node: one of its addresses, the
    /// all-nodes groups `ff01::1` and `ff02::1`, or the solicited-node
    /// group of one of them (RFC 4291 section 2.8). An interface-local group
    /// only on a loopback link: "Packets with interface-local scope received
    /// from another node must be discarded" (RFC 4291 section 2.7, erratum
    /// 3480; Linux `ip6_rcv_core`).
    #[must_use]
    pub fn for_us6(&self, destination: u128) -> bool {
        if (destination >> 112 & 0xff0f == 0xff01) & !self.config.loopback {
            return false;
        }
        if (destination == ALL_NODES_1) | (destination == ALL_NODES_2) {
            return true;
        }
        let addresses = self.v6.as_ref();
        let mut at = 0;
        while at < self.v6_len {
            let address = addresses[at].address;
            if (address == destination) | (solicited_node(address) == destination) {
                return true;
            }
            at += 1;
        }
        if (destination >> 120 == 0xff) && self.has_group6(destination) {
            return true;
        }
        if self.config.any_ip {
            return self.any_ip_ours6(destination);
        }
        false
    }

    /// Whether `address` is one of this node's unicast addresses.
    #[must_use]
    pub fn own6(&self, address: u128) -> bool {
        let addresses = self.v6.as_ref();
        let mut at = 0;
        while at < self.v6_len {
            if addresses[at].address == address {
                return true;
            }
            at += 1;
        }
        false
    }
}

/// Whether `source` may be a packet's source on the network: not a multicast
/// address (RFC 4291 section 2.7) and not the loopback address `::1`
/// (RFC 4291 section 2.5.3).
const fn source_ok(source: u128) -> bool {
    (source >> 120 != 0xff) & (source != 1)
}

/// Whether `address` is a multicast address (RFC 4291 section 2.7).
const fn multicast(address: u128) -> bool {
    address >> 120 == 0xff
}

/// The addresses of the packet `p` the codec read as `decoded`, or of one
/// it refused that holds a fixed header: source and destination.
#[cfg_attr(not(feature = "small"), inline(always))]
const fn ends(decoded: &Result<V6, Refusal>, p: &[u8]) -> Option<(u128, u128)> {
    match decoded {
        Ok(h) => Some((h.source, h.destination)),
        Err(_) => match ipv6::fixed(p) {
            Some(f) => Some((f.source, f.destination)),
            None => None,
        },
    }
}

/// An IPv6 packet from the link, its frame addressed as `link`: its
/// headers walked by the IPv6 codec, a fragment reassembled, the whole
/// packet handed up with IP's facts about it (`crates/interfaces/datagrams`'
/// `Datagram`, its octets read in place), `ICMPv6` answered here.
#[cold]
#[inline(never)]
pub fn arrive<'a, M: Memory>(
    ip: &mut Ip<M>,
    now: u64,
    link: LinkCast,
    p: &'a [u8],
) -> Arrival<Above<'a>, Taken> {
    let decoded = ipv6::decode::<ipv6::Receiver>(p);
    let Some((source, destination)) = ends(&decoded, p) else {
        return Arrival::Done;
    };
    if !source_ok(source) {
        return Arrival::Done;
    }
    if !ip.host.for_us6(destination) {
        return Arrival::Done;
    }
    if let Some(problem) = problem_of(&decoded) {
        if !ip.host.place_for_answer(now) {
            return Arrival::Done;
        }
        let now = ip.host.tick(now);
        parameter(&mut ip.host, now, link, p, problem);
        return Arrival::Done;
    }
    let Ok(h) = decoded else {
        return Arrival::Done;
    };
    if let Tail::Fragment { at } = h.tail {
        return gather(ip, now, link, p, &h, at);
    }
    deliver(&mut ip.host, now, &h, link, false, p)
}

/// A whole IPv6 packet the host sent to one of its own addresses, delivered
/// inside the host without going to the link.
#[cold]
#[inline(never)]
pub fn arrive_local<'a, M: Memory>(
    host: &mut Host<M>,
    now: u64,
    p: &'a [u8],
) -> Arrival<Above<'a>, Taken> {
    let Ok(h) = ipv6::decode::<ipv6::Receiver>(p) else {
        return Arrival::Done;
    };
    if !source_ok(h.source) || !host.for_us6(h.destination) {
        return Arrival::Done;
    }
    if matches!(h.tail, Tail::Fragment { .. }) {
        return Arrival::Done;
    }
    deliver(host, now, &h, LinkCast::Unicast, false, p)
}

/// A whole packet `d` for this node: `ICMPv6` answered here, an `ICMPv6`
/// error handed to the transport it quotes, anything else handed up.
// Called by the datagram path and by reassembly: inlined into both, so
// the datagram path is one body.
#[cfg_attr(not(feature = "small"), inline(always))]
fn deliver<'a, M: Memory>(
    host: &mut Host<M>,
    now: u64,
    h: &V6,
    link: LinkCast,
    fragments: bool,
    d: &'a [u8],
) -> Arrival<Above<'a>, Taken> {
    let Tail::Upper { protocol, at } = h.tail else {
        // No Next Header, a fragment (not one reassembly holds), or IPsec,
        // which this node does not have (RFC 4301 section 5.2): nothing
        // goes to a transport.
        return Arrival::Done;
    };
    // The shared record holds a datagram's positions in 32 bits: a
    // jumbogram ending past them is not taken.
    if h.end > u32::MAX as usize {
        return Arrival::Done;
    }
    if protocol == ICMP6 {
        let reply = HEADER + h.end.saturating_sub(at);
        if (host.icmp.is_full() || !host.icmp.has_room(host.icmp.kept, reply))
            && asks_echo(h, at, d)
            && reply <= host.icmp.longest()
            && !host.room_for_answer(now, reply)
        {
            return Arrival::Done;
        }
        let now = host.tick(now);
        return icmp(host, now, fragments, d);
    }
    Arrival::Up(transport(h, protocol, at, link, d))
}

/// The record of a packet `d` for a transport, its `protocol` header at
/// `at`: the packet, its payload at `at..h.end`, with IP's facts about it.
fn transport<'a>(h: &V6, protocol: u8, at: usize, link: LinkCast, d: &'a [u8]) -> Above<'a> {
    let group = multicast(h.destination);
    let unicast = matches!(link, LinkCast::Unicast);
    let packet = &d[..h.end];
    let endpoints = DatagramEndpoints::V6 {
        source: h.source,
        destination: h.destination,
    };
    Up::Upward(Upward::Transport {
        protocol,
        d: Datagram {
            packet,
            endpoints,
            traffic_class: ((packet[0] & 15) << 4) | (packet[1] >> 4),
            delivery: endpoints.delivery(link, false),
            source_class: endpoints.source_class(false, false),
            start: at as u32,
            end: h.end as u32,
            specific: Specific::Destination,
            link,
            reply_allowed: !group & unicast & (h.source != 0),
            directed_broadcast: false,
            source_directed_broadcast: false,
            from_outside: true,
            source_anycast: false,
            options_start: HEADER as u8,
            options_apart: 0,
        },
    })
}

/// The `ICMPv6` message of a packet `d` whose walk `h` ended at its `ICMPv6`
/// header at `at`, its header read by the ICMP codec when its checksum
/// verifies (RFC 4443 section 2.3; section 4, a code other than 0 in an
/// Echo).
fn message_of(h: &V6, at: usize, d: &[u8]) -> Option<icmp::Message> {
    let message = &d[at..h.end];
    if icmp::checksum6(h.source, h.destination, message) != 0 {
        return None;
    }
    match icmp::read(Family::V6, message) {
        Ok(read) => Some(read.message),
        Err(_) => None,
    }
}

/// Whether the message at `at` is an Echo Request (RFC 4443 section 4.1). Its
/// type octet is read first, so the checksum of no other message is summed.
fn asks_echo(h: &V6, at: usize, d: &[u8]) -> bool {
    at < d.len()
        && d[at] == 128
        && matches!(
            message_of(h, at, d),
            Some(icmp::Message::V6EchoRequest { .. })
        )
}

/// Whether an `ICMPv6` message is an error IP hands to a transport:
/// Destination Unreachable, Packet Too Big, Time Exceeded, Parameter
/// Problem, or any unknown error type below 128 (RFC 4443 sections 3.1 to
/// 3.4, 2.4 (a)).
const fn error_kind(message: icmp::Message) -> bool {
    matches!(
        message,
        icmp::Message::V6DestinationUnreachable { .. }
            | icmp::Message::V6PacketTooBig { .. }
            | icmp::Message::V6TimeExceeded { .. }
            | icmp::Message::V6ParameterProblem { .. }
    ) || matches!(message, icmp::Message::V6Unknown { kind, .. } if kind < 128)
}

/// An `ICMPv6` message to this node, checked (RFC 4443 section 2.3): an
/// Echo Request answered, an error handed to the transport whose packet it
/// quotes (RFC 4443 section 2.4 (a)), anything else dropped.
// Off the datagram path: kept out of line so `deliver` stays small enough
// to inline wherever it is called.
#[inline(never)]
fn icmp<'a, M: Memory>(
    host: &mut Host<M>,
    now: u64,
    fragments: bool,
    d: &'a [u8],
) -> Arrival<Above<'a>, Taken> {
    // Walked again here rather than handed over: the datagram path keeps
    // its walk in registers.
    let Ok(h) = ipv6::decode::<ipv6::Receiver>(d) else {
        return Arrival::Done;
    };
    let Tail::Upper { at, .. } = h.tail else {
        return Arrival::Done;
    };
    let Some(message) = message_of(&h, at, d) else {
        return Arrival::Done;
    };
    if let icmp::Message::V6EchoRequest { echo: request, .. } = message {
        echo(host, &h, at, request, d);
        return Arrival::Done;
    }
    if !error_kind(message) {
        return Arrival::Done;
    }
    if let icmp::Message::V6PacketTooBig { mtu } = message {
        if (mtu as usize) < MTU_MIN {
            return Arrival::Done;
        }
        echo_path(host, now, &h, at, d, mtu);
    }
    // A transport still has to accept feedback about its own packets.
    match quoted(&h, at, fragments, d) {
        Some(e) => Arrival::Up(e),
        None => Arrival::Done,
    }
}

/// The two places this host sends an Echo Reply header, directly after
/// the IPv6 header or in the first fragment. The quote and the original
/// payload must both reach the end of the eight-octet header.
const fn quotes_reply(q: &[u8], original: &ipv6::Fixed) -> bool {
    if original.next_header == 44 {
        let Some(fragment) = ipv6::fragment_at(q, HEADER) else {
            return false;
        };
        return q.len() >= 56
            && original.payload_length >= 16
            && fragment.next_header == ICMP6
            && fragment.offset == 0
            && q[48] == 129
            && q[49] == 0;
    }
    q.len() >= 48
        && original.payload_length >= 8
        && original.next_header == ICMP6
        && q[40] == 129
        && q[41] == 0
}

/// IP handles a Packet Too Big about an Echo Reply itself (RFC 8201
/// section 4). Check the source against the addresses held now.
fn echo_path<M: Memory>(host: &mut Host<M>, now: u64, h: &V6, at: usize, d: &[u8], mtu: u32) {
    let q = &d[at + 8..h.end];
    if let Some(original) = ipv6::fixed(q)
        && quotes_reply(q, &original)
        && host.own6(original.source)
    {
        host.too_big6(now, original.destination, mtu);
    }
}

/// Whether the IPv6 extension-header chain of `payload` (starting with
/// `first_next`) contains a Fragment header (RFC 6980 section 5).
const fn has_fragment_header(first_next: u8, payload: &[u8]) -> bool {
    let mut nh = first_next;
    let mut at = 0;
    loop {
        if nh == 44 {
            return true;
        }
        if (nh == 0) || (nh == 43) || (nh == 60) || (nh == 51) {
            if payload.len() - at < 2 {
                return false;
            }
            let step = if nh == 51 {
                ((payload[at + 1] as usize) + 2) * 4
            } else {
                ((payload[at + 1] as usize) + 1) * 8
            };
            if step > payload.len() - at {
                return false;
            }
            nh = payload[at];
            at += step;
        } else {
            return false;
        }
    }
}

/// An `ICMPv6` error at `at` in the packet `h` describes: the quoted
/// packet's upper-layer octets go up to its transport, read in place,
/// with its addresses and protocol; dropped when the quote does not reach
/// an upper-layer header (RFC 4443 section 2.4 (d): "In cases where it is
/// not possible to retrieve the upper-layer protocol type from the `ICMPv6`
/// message, the `ICMPv6` message is silently dropped").
fn quoted<'a>(h: &V6, at: usize, fragments: bool, d: &'a [u8]) -> Option<Above<'a>> {
    if h.end - at < 8 {
        return None;
    }
    let q = &d[at + 8..h.end];
    let Some(original) = ipv6::fixed(q) else {
        return None;
    };
    let Some((protocol, upper)) = ipv6::upper(q, original.next_header, HEADER) else {
        return None;
    };
    if (protocol == ICMP6) | (protocol == 50) | (protocol == 51) {
        return None;
    }
    if upper > q.len() || (protocol == protocol::TCP && q.len() - upper < 8) {
        return None;
    }
    let Some(fixed) = ipv6::fixed(d) else {
        return None;
    };
    if h.end > u32::MAX as usize {
        return None;
    }
    let frag_hdr = if fragments {
        true
    } else {
        has_fragment_header(fixed.next_header, &d[HEADER..h.end])
    };
    Some(Up::Upward(Upward::Error {
        protocol,
        e: Errored {
            packet: &d[..h.end],
            control_endpoints: DatagramEndpoints::V6 {
                source: h.source,
                destination: h.destination,
            },
            quoted_endpoints: DatagramEndpoints::V6 {
                source: original.source,
                destination: original.destination,
            },
            quoted_ip_len: 0,
            quoted_header_len: upper as u16,
            icmp: IcmpMessage::read_fields(d, at),
            start: at as u32,
            upper: (at + 8 + upper) as u32,
            end: h.end as u32,
            protocol,
            hop_limit: fixed.hop_limit,
            fragment_header: frag_hdr,
            specific: Specific::Destination,
        },
    }))
}

/// The `ICMPv6` message `message` from this node's `ends.1` to `ends.0`,
/// the packet written into the next place of the ICMP queue and queued for
/// the next hop to `ends.0`: the octets after the `ICMPv6` header, the runs
/// of `data` one after another, then the `ICMPv6` header and its checksum,
/// then the fixed header (RFC 4443 section 2.3; RFC 8200 section 3). One
/// longer than its path carries leaves in fragments (RFC 8200 section 4.5).
fn send<M: Memory>(
    host: &mut Host<M>,
    ends: (u128, u128),
    message: icmp::Message,
    data: [&[u8]; 3],
) {
    let (to, from) = ends;
    let length = HEADER + 8 + data[0].len() + data[1].len() + data[2].len();
    let Some(hop) = host.next_hop6(to) else {
        return;
    };
    let hops = host.config.hop_limit;
    let Some(out) = host.icmp.slot(length) else {
        return;
    };
    let at = HEADER + 8;
    out[at..at + data[0].len()].copy_from_slice(data[0]);
    let at = at + data[0].len();
    out[at..at + data[1].len()].copy_from_slice(data[1]);
    let at = at + data[1].len();
    out[at..].copy_from_slice(data[2]);
    let header = icmp::Header {
        checksum: 0,
        message,
    };
    if !matches!(icmp::write(&header, &mut out[HEADER..]), Ok(8)) {
        return;
    }
    let _ = icmp::seal6(from, to, &mut out[HEADER..]);
    let outgoing = Outgoing {
        traffic_class: 0,
        flow_label: 0,
        next_header: ICMP6,
        hop_limit: hops,
        source: from,
        destination: to,
    };
    if !ipv6::write(out, &outgoing) {
        return;
    }
    let path = host.payload_max6(to) as usize;
    if length - HEADER > path {
        let piece = (path - 8) / 8 * 8;
        let identification = host.ident6.take(from, to);
        host.icmp
            .push_fragmented(length, hop, piece, identification);
    } else {
        host.icmp.push(length, hop);
    }
}

/// An Echo `request` at `at` of the packet `p` to this node, answered with
/// an Echo Reply of the same identifier, sequence number and data (RFC 4443
/// section 4.2), from the address it was sent to. One sent to a group is
/// answered from the address the host sends to the requester from: "the
/// source address of the reply MUST be a unicast address belonging to the
/// interface on which the Echo Request message was received" (Linux
/// `icmpv6_echo_reply` answers it too).
fn echo<M: Memory>(host: &mut Host<M>, h: &V6, at: usize, request: Echo, p: &[u8]) {
    // RFC 4443 4.2: the reply goes to the request's source; the unspecified
    // and loopback addresses are never network destinations (RFC 4291 2.5.2, 2.5.3).
    if (h.source == 0) | (h.source == 1) {
        return;
    }
    let from = if multicast(h.destination) {
        match host.source_for6(h.source) {
            Some(own) => own,
            None => return,
        }
    } else {
        h.destination
    };
    let data = &p[at + 8..h.end];
    // One longer than any datagram this host puts together is not answered
    // (RFC 8200 section 5).
    if HEADER + 8 + data.len() > host.icmp.longest() {
        return;
    }
    let reply = icmp::Message::V6EchoReply(request);
    send(host, (h.source, from), reply, [data, &[], &[]]);
}

/// A fragment `p` the codec read (RFC 8200 section 4.5), its Fragment
/// header at `at_f`, placed in the slot of its key; the packet it completes
/// handed up from the slot.
#[cold]
#[inline(never)]
fn gather<'a, M: Memory>(
    ip: &mut Ip<M>,
    now: u64,
    cast: LinkCast,
    p: &[u8],
    h: &V6,
    at_f: usize,
) -> Arrival<Above<'a>, Taken> {
    let Some(at) = keep(ip, now, cast, p, h, at_f) else {
        return Arrival::Done;
    };
    let now = ip.host.now;
    completed(ip, now, at)
}

/// The fragment `p` joins the datagram it is of, or is dropped, after the
/// reassemblies whose time has come end. Answers the slot whose datagram it
/// completes, if it does.
fn keep<M: Memory>(
    ip: &mut Ip<M>,
    now: u64,
    cast: LinkCast,
    p: &[u8],
    h: &V6,
    at_f: usize,
) -> Option<usize> {
    match fragment_of(p, h, at_f, ip.reasm.data_max) {
        None => None,
        Some((f, key)) => {
            let eff = if now > ip.host.now { now } else { ip.host.now };
            ip.expire_key(&key, eff);
            if ip.unplaced(&key) {
                return None;
            }
            // The deadlines were judged at `eff`: no later call judges them earlier.
            ip.host.now = eff;
            let at = slot_for(&mut ip.reasm, &key, eff, REASSEMBLY_MS);
            if at == ip.reasm.count {
                return None;
            }
            let start = (f.offset as usize) * 8;
            let data = &p[at_f + 8..h.end];
            let placed = ip.reasm.place(at, start, data, Overlaps::Refused);
            let head = &p[..at_f + 8];
            if join(&mut ip.reasm, at, placed, f, h, cast, head) {
                Some(at)
            } else {
                None
            }
        }
    }
}

/// The fragment whose Fragment header is at `at_f` of the packet `p`, and
/// the key of its datagram: `None` when it holds no data, its headers are
/// longer than a slot keeps, or its data ends past what a slot holds.
fn fragment_of(p: &[u8], h: &V6, at_f: usize, data_max: usize) -> Option<(ipv6::Fragment, Key)> {
    let Some(f) = ipv6::fragment_at(p, at_f) else {
        return None;
    };
    let start = (f.offset as usize) * 8;
    let data = &p[at_f + 8..h.end];
    if data.is_empty()
        || (at_f > HEAD)
        || (data.len() > data_max)
        || (start > data_max - data.len())
    {
        return None;
    }
    let key = Key {
        version: Version::V6,
        source: h.source,
        destination: h.destination,
        protocol: 0,
        id: f.identification,
    };
    Some((f, key))
}

/// The fragment `f`, of the packet that `h` reads, joins the datagram of
/// slot `at`, where its data was `placed`: `head` is its headers up to the
/// end of its Fragment header. Answers whether the datagram is complete.
fn join<M: Memory>(
    table: &mut Reasm<M>,
    at: usize,
    placed: Placed,
    f: ipv6::Fragment,
    h: &V6,
    cast: LinkCast,
    head: &[u8],
) -> bool {
    // RFC 5722: an overlapping fragment abandons the packet, and the
    // fragments still to come are discarded with it: checked first, so no
    // other refusal frees the slot and lets them start the packet again.
    // RFC 8200 section 4.5: the fragments agree on one end; RFC 3168
    // section 5.3: no CE with Not-ECT.
    if matches!(placed, Placed::Overlap) {
        table.abandon(at);
        return false;
    }
    let start = (f.offset as usize) * 8;
    let len = h.end - head.len();
    if !table.ends(at, start + len, f.more) {
        table.free(at);
        return false;
    }
    if !table.mark_ecn(at, ipv6::ecn(head)) {
        table.free(at);
        return false;
    }
    if (start == 0) && (table.slots.as_ref()[at].head == 0) {
        let at_f = head.len() - 8;
        table.keep_headers(at, &head[..at_f]);
        let slot = &mut table.slots.as_mut()[at];
        slot.next = f.next_header;
        slot.field = h.field;
        slot.zero = len;
        slot.cast = cast;
        slot.zero_quote.copy_from_slice(&head[at_f..]);
    }
    table.complete(at)
}

/// The packet slot `first` completed, and each packet a fragment made from
/// it completes in turn. One fragment alone is never a whole packet (an
/// atomic one is not kept), so each turn after the first completes a
/// reassembly that was open before: there are fewer turns than slots.
fn completed<'a, M: Memory>(ip: &mut Ip<M>, now: u64, first: usize) -> Arrival<Above<'a>, Taken> {
    let mut at = first;
    loop {
        let (arrival, next) = reassembled(ip, now, at);
        match next {
            Some(next) => at = next,
            None => return arrival,
        }
    }
}

/// The packet slot `at` completed is a fragment itself, its Fragment header
/// at `at_f`: it is kept as one that came whole. RFC 8200 section 4.1: "IPv6
/// nodes must accept and attempt to process extension headers in any order
/// and occurring any number of times in the same packet". Slot `at` is free
/// before the fragment comes, as for any other: its octets stay in the memory
/// until they are moved, maybe within the slot.
/// Answers the slot whose datagram it completes, if it does.
fn nested<M: Memory>(
    ip: &mut Ip<M>,
    now: u64,
    at: usize,
    cast: LinkCast,
    h: &V6,
    at_f: usize,
) -> Option<usize> {
    let unit = ip.reasm.unit(at);
    let Some((f, key)) = fragment_of(unit, h, at_f, ip.reasm.data_max) else {
        ip.reasm.free(at);
        return None;
    };
    let data_at = at_f + 8;
    let mut head = [0; HEAD + 8];
    head[..data_at].copy_from_slice(&unit[..data_at]);
    let from = ip.reasm.position(at, data_at);
    ip.reasm.free(at);
    ip.expire_key(&key, now);
    if ip.unplaced(&key) {
        return None;
    }
    let to = slot_for(&mut ip.reasm, &key, now, REASSEMBLY_MS);
    if to == ip.reasm.count {
        return None;
    }
    let start = (f.offset as usize) * 8;
    let placed = ip.reasm.bring(to, start, from, h.end - data_at);
    if join(&mut ip.reasm, to, placed, f, h, cast, &head[..data_at]) {
        Some(to)
    } else {
        None
    }
}

/// The packet slot `at` completed: the offset-zero fragment's headers with
/// its Fragment header's Next Header in the field that named the Fragment
/// header, the Payload Length "computed from the length of the
/// Per-Fragment headers and the length and offset of the last fragment",
/// and RFC 3168 section 5.3's ECN (RFC 8200 section 4.5); then handled as
/// a packet that came whole. The second answer is the slot whose datagram it
/// completes when it is a fragment itself (`nested`).
fn reassembled<'a, M: Memory>(
    ip: &mut Ip<M>,
    now: u64,
    at: usize,
) -> (Arrival<Above<'a>, Taken>, Option<usize>) {
    let slot = ip.reasm.slot(at);
    let unit = ip.reasm.unit_mut(at);
    let code = ecn_of(slot.ecn, ipv6::ecn(unit));
    if !ipv6::rejoin(unit, slot.field, slot.next, code) {
        ip.reasm.free(at);
        return (Arrival::Done, None);
    }
    if held(slot.cast, ip.reasm.unit(at)).is_some() {
        ip.reasm.hold(at);
        return (Arrival::Held, None);
    }
    // Not for a transport: a problem is answered, an Echo Request answered
    // as `deliver` answers one that came whole, a fragment kept, anything
    // else dropped.
    let decoded = ipv6::decode::<ipv6::Receiver>(ip.reasm.unit(at));
    if let Some(problem) = problem_of(&decoded) {
        parameter(&mut ip.host, now, slot.cast, ip.reasm.unit(at), problem);
    } else if let Ok(h) = decoded {
        match h.tail {
            Tail::Upper {
                protocol: ICMP6,
                at: icmp_at,
            } => echo_whole(&mut ip.host, now, &h, icmp_at, ip.reasm.unit(at)),
            Tail::Fragment { at: at_f } => {
                return (Arrival::Done, nested(ip, now, at, slot.cast, &h, at_f));
            }
            _ => {}
        }
    }
    ip.reasm.free(at);
    (Arrival::Done, None)
}

/// A reassembled `ICMPv6` message in the packet `d` to this node that goes
/// to no transport. Answer an Echo Request or learn the path of an Echo
/// Reply at completion, when the entire message can be checked.
fn echo_whole<M: Memory>(host: &mut Host<M>, now: u64, h: &V6, at: usize, d: &[u8]) {
    match message_of(h, at, d) {
        Some(icmp::Message::V6EchoRequest { echo: request, .. }) => {
            // One too long to answer asks for no room.
            let reply = HEADER + h.end.saturating_sub(at);
            if reply > host.icmp.longest() || host.room_for_answer(now, reply) {
                echo(host, h, at, request, d);
            }
        }
        Some(icmp::Message::V6PacketTooBig { mtu }) if mtu as usize >= MTU_MIN => {
            echo_path(host, now, h, at, d, mtu);
        }
        _ => {}
    }
}

/// The record of the packet reassembly completed, `unit`, its octets in
/// IP's reassembly memory, its first fragment's frame addressed as `cast`:
/// what `deliver` handed up when it completed (`reassembled`), read again.
/// An Echo Request is answered when it completes and goes no further, so
/// what is read here is a packet for a transport or an `ICMPv6` error.
#[cold]
#[inline(never)]
pub fn held(cast: LinkCast, unit: &[u8]) -> Option<Above<'_>> {
    let Ok(h) = ipv6::decode::<ipv6::Receiver>(unit) else {
        return None;
    };
    let Tail::Upper { protocol, at } = h.tail else {
        return None;
    };
    if h.end > u32::MAX as usize {
        return None;
    }
    if protocol != ICMP6 {
        return Some(transport(&h, protocol, at, cast, unit));
    }
    let Some(message) = message_of(&h, at, unit) else {
        return None;
    };
    if !error_kind(message) {
        return None;
    }
    if let icmp::Message::V6PacketTooBig { mtu } = message
        && (mtu as usize) < MTU_MIN
    {
        return None;
    }
    quoted(&h, at, true, unit)
}

/// Reassembly of slot `at` timed out with its first fragment in hand: Time
/// Exceeded, code 1, to that fragment's source, quoting it (RFC 8200
/// section 4.5: "an ICMP Time Exceeded -- Fragment Reassembly Time
/// Exceeded message should be sent to the source of that fragment"): its
/// headers, its Fragment header (offset zero, more to come) and its data.
#[cold]
#[inline(never)]
pub fn timed_out<M: Memory>(host: &mut Host<M>, gathered: &Reasm<M>, at: usize, now: u64) {
    let slot = gathered.slot(at);
    let unit = gathered.unit(at);
    let invoking = &unit[..slot.head];
    let tail = &unit[slot.head..slot.head + slot.zero];
    if let Some((ICMP6, upper)) = ipv6::upper_skipping_ah(tail, slot.next, 0)
        && upper < tail.len()
        && ((tail[upper] < 128) | (tail[upper] == 137))
    {
        return;
    }
    let quiet = Report6 {
        error: icmp::Message::V6TimeExceeded { code: 1 },
        group: false,
        timeout: true,
    };
    report(
        host,
        now,
        slot.cast,
        [invoking, &slot.zero_quote, tail],
        quiet,
    );
}

/// A transport refused the packet `p`, which came as `cast`: Destination
/// Unreachable, code 4 (port) for a transport's refusal, or Parameter
/// Problem, code 1 (unrecognized Next Header) pointing to the Next Header
/// field that named it, when no transport takes it (RFC 4443 sections 3.1
/// and 3.4, RFC 8200 section 4).
#[cold]
#[inline(never)]
pub fn refused<M: Memory>(host: &mut Host<M>, now: u64, cast: LinkCast, p: &[u8], why: Refused) {
    let Ok(h) = ipv6::decode::<ipv6::Receiver>(p) else {
        return;
    };
    let Tail::Upper { protocol, .. } = h.tail else {
        return;
    };
    if protocol == ICMP6 {
        return;
    }
    let error = match why {
        Refused::Protocol => icmp::Message::V6ParameterProblem {
            code: 1,
            pointer: h.field as u32,
        },
        Refused::Port => icmp::Message::V6DestinationUnreachable { code: 4 },
    };
    let report6 = Report6 {
        error,
        group: false,
        timeout: false,
    };
    report(host, now, cast, [&p[..h.end], &[], &[]], report6);
}

/// Extracts an RFC 2675 Jumbo Payload length when `payload_length == 0` and
/// the first extension header is Hop-by-Hop Options carrying option 194.
const fn packet_payload_len(p: &[u8], fixed_next: u8, fixed_pl: u16) -> usize {
    if (fixed_pl != 0) | (fixed_next != 0) | (p.len() < HEADER + 8) {
        return fixed_pl as usize;
    }
    let hbh_len = ((p[HEADER + 1] as usize) + 1) * 8;
    if p.len() < HEADER + hbh_len {
        return 0;
    }
    let mut at = HEADER + 2;
    let end = HEADER + hbh_len;
    let mut result = 0usize;
    let mut done = false;
    while (at < end) & !done {
        let kind = p[at];
        if kind == 0 {
            at += 1;
        } else if at + 1 >= end {
            done = true;
        } else {
            let len = p[at + 1] as usize;
            if at + 2 + len > end {
                done = true;
            } else if kind == 194 {
                if len == 4 {
                    let n = u32::from_be_bytes([p[at + 2], p[at + 3], p[at + 4], p[at + 5]]);
                    if n > 65_535 {
                        result = n as usize;
                    }
                }
                done = true;
            } else {
                at += 2 + len;
            }
        }
    }
    result
}

/// A Parameter Problem `problem` about the packet `p`, which came as
/// `cast`, quoting it through its Payload Length, unless the packet carries
/// an `ICMPv6` error or Redirect (RFC 4443 section 2.4 (e.1), (e.2)).
fn parameter<M: Memory>(host: &mut Host<M>, now: u64, cast: LinkCast, p: &[u8], problem: Problem) {
    let Some(fixed) = ipv6::fixed(p) else {
        return;
    };
    let pl = packet_payload_len(p, fixed.next_header, fixed.payload_length);
    let invoking = if (fixed.payload_length == 0) && (fixed.next_header == 0) && (pl == 0) {
        p
    } else {
        let end = HEADER.saturating_add(pl);
        if end < p.len() { &p[..end] } else { p }
    };
    if let Some((ICMP6, upper)) = ipv6::upper_skipping_ah(invoking, fixed.next_header, HEADER)
        && upper < invoking.len()
        && ((invoking[upper] < 128) | (invoking[upper] == 137))
    {
        return;
    }
    let report6 = Report6 {
        error: icmp::Message::V6ParameterProblem {
            code: problem.code,
            pointer: problem.pointer,
        },
        group: problem.group,
        timeout: false,
    };
    report(host, now, cast, [invoking, &[], &[]], report6);
}

/// An `ICMPv6` error to send, and whether it goes for a packet to a group.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Report6 {
    /// The error.
    pub error: icmp::Message,
    /// Whether it goes even for a multicast destination or a link
    /// multicast or broadcast (RFC 4443 section 2.4 (e.3)).
    pub group: bool,
    /// Whether it is about a reassembly that timed out: then it has a place
    /// when the replies and the other errors have taken all of theirs.
    pub timeout: bool,
}

/// The `ICMPv6` error `report.error` about the invoking packet, quoted from
/// the runs of `invoking` one after another (the first from the IPv6 header
/// on), which came as `cast`, to its source, as much of it as keeps the
/// message within the minimum MTU (RFC 4443 section 2.4 (c)); unless RFC
/// 4443 section 2.4 (e) forbids it ("An `ICMPv6` error message MUST NOT be
/// originated as a result of receiving ... (e.3) A packet destined to an
/// IPv6 multicast address ... (e.4) A packet sent as a link-layer multicast
/// ... (e.5) A packet sent as a link-layer broadcast ... (e.6) A packet
/// whose source address does not uniquely identify a single node"; `group`
/// the exception for an option of action 10), or the rate limit holds it
/// back (section 2.4 (f)).
fn report<M: Memory>(
    host: &mut Host<M>,
    now: u64,
    cast: LinkCast,
    invoking: [&[u8]; 3],
    report: Report6,
) {
    let Some(fixed) = ipv6::fixed(invoking[0]) else {
        return;
    };
    let (source, destination) = (fixed.source, fixed.destination);
    if (source == 0) | (source == 1) | multicast(source) {
        return;
    }
    let to_group = multicast(destination) | !matches!(cast, LinkCast::Unicast);
    if to_group & !report.group {
        return;
    }
    let from = if host.own6(destination) {
        destination
    } else if host.v6_len > 0 {
        host.v6.as_ref()[0].address
    } else {
        return;
    };
    if host.next_hop6(source).is_none() {
        return;
    }
    let room = MTU_MIN - HEADER - 8;
    let first = cut(invoking[0], room);
    let second = cut(invoking[1], room - first.len());
    let third = cut(invoking[2], room - first.len() - second.len());
    let length = HEADER + 8 + first.len() + second.len() + third.len();
    // A Time Exceeded may take the octets that answers leave free.
    let room = if report.timeout {
        host.icmp.make_room(0, length)
    } else {
        host.room_for_answer(now, length)
    };
    if !room {
        return;
    }
    if !host.limit.take(now) {
        return;
    }
    send(host, (source, from), report.error, [first, second, third]);
}

/// As much of `run` as fits `room` octets.
fn cut(run: &[u8], room: usize) -> &[u8] {
    if run.len() < room { run } else { &run[..room] }
}
