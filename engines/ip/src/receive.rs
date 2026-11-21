//! Received IPv4 datagrams (RFC 791 3.2; RFC 1122 3.2.1, 3.3.2), the
//! datagrams IP hands its transports (RFC 1122 3.4: RECV), the ICMP
//! messages IP reads itself (RFC 792; RFC 1122 3.2.2; RFC 1191 3) and those
//! it passes on: errors to the transport whose datagram they quote, the rest
//! to the host's ICMP part. The datagram stays in the packet it came in; what
//! goes up names ranges of it.

use fictionet_codec::checksum;
use fictionet_codec::parse::{Bytewise, Span};
use fictionet_core::net::Address;
use fictionet_interface_datagrams::{
    AddressFacts, Control, Datagram, Delivery, Errored, HostAddresses, IcmpMessage, LinkCast,
    Options4, Passed, Received, TransportError, Up, Upward as Recv,
};

use crate::engine::{Arrived, Ip, Memory, Owed, multicast4, multicast6};
use crate::errors::Report;
use crate::options4::{options_fault4, passed_options4, route_open4};
use crate::walk6::payload_length6;
use crate::wire::{be16, be32, be128, byte_at};

/// The checks after which an IPv4 datagram is silently discarded: length,
/// version, header length, total length and header checksum (RFC 791 3.1;
/// RFC 1122 3.2.1.1, 3.2.1.2). The result is the header length in octets
/// and the total length, or none.
pub(crate) fn well_formed4(p: &[u8]) -> Option<(usize, usize)> {
    if p.len() < 20 {
        return None;
    }
    let first = p[0];
    if first >> 4 != 4 {
        return None;
    }
    let ihl = (first & 15) as usize * 4;
    if ihl < 20 {
        return None;
    }
    let total = be16(p, 2) as usize;
    if total < ihl {
        return None;
    }
    if total > p.len() {
        return None;
    }
    if checksum::internet(&p[..ihl]) != 0 {
        return None;
    }
    Some((ihl, total))
}

/// The ICMP checksum over `bytes`, with the IPv6 pseudo header when
/// `pseudo` holds the addresses (RFC 4443 2.3, RFC 8200 8.1).
pub(crate) fn icmp_checksum_ok(bytes: &[u8], pseudo: Option<(u128, u128)>) -> bool {
    match pseudo {
        None => checksum::internet(bytes) == 0,
        Some((source, destination)) => {
            let mut head = [0u8; 40];
            head[..16].copy_from_slice(&source.to_be_bytes());
            head[16..32].copy_from_slice(&destination.to_be_bytes());
            head[32..36].copy_from_slice(&(bytes.len() as u32).to_be_bytes());
            head[39] = 58;
            let mut sum = checksum::Internet::new();
            sum.run(&head);
            sum.run(bytes);
            sum.value() == 0
        }
    }
}

/// Where the structural walk of an IPv6 header chain reaches an upper-layer
/// header: its protocol and offset. The walk takes at most `p.len() + 1`
/// steps, and every bound is tested against the octets left.
pub(crate) fn quoted_upper(p: &[u8], first: u8, start: usize) -> Option<(u8, usize)> {
    let mut nh = first;
    let mut position = start;
    let mut left = p.len();
    loop {
        let room = if position > p.len() {
            0
        } else {
            p.len() - position
        };
        let options = (nh == 0) | (nh == 43) | (nh == 60);
        if options | (nh == 51) {
            if room < 2 {
                return None;
            }
            let units = p[position + 1] as usize;
            let size = if nh == 51 {
                4 * (units + 2)
            } else {
                8 * (units + 1)
            };
            if nh == 51 {
                if size < 12 {
                    return None;
                }
                if size % 8 != 0 {
                    return None;
                }
            }
            if size > room {
                return None;
            }
            nh = p[position];
            position += size;
        } else if nh == 44 {
            if room < 8 {
                return None;
            }
            if be16(p, position + 2) / 8 != 0 {
                return None;
            }
            nh = p[position];
            position += 8;
        } else if (nh == 50) | (nh == 59) {
            return None;
        } else {
            return Some((nh, position));
        }
        if left == 0 {
            return None;
        }
        left -= 1;
    }
}

/// Whether the upper-layer header `upper` of `p` (protocol and position)
/// is an ICMPv6 error or Redirect within `limit` octets: no error answers
/// one (RFC 4443 2.4(e.1); RFC 4861 8).
fn icmp_error6(p: &[u8], upper: Option<(u8, usize)>, limit: usize) -> bool {
    match upper {
        Some((nh, position)) => {
            if (nh == 58) & (position < limit) {
                let kind = byte_at(p, position);
                (kind < 128) | (kind == 137)
            } else {
                false
            }
        }
        None => false,
    }
}

/// The ICMP checks for IPv4 (RFC 792; RFC 6633 8): checksum, length and a
/// known type other than Source Quench.
pub(crate) fn valid_icmp4(bytes: &[u8]) -> bool {
    if bytes.len() < 8 {
        return false;
    }
    if checksum::internet(bytes) != 0 {
        return false;
    }
    let kind = bytes[0];
    match kind {
        0 | 3 | 5 | 8 | 11 | 12 => true,
        13 | 14 => bytes.len() >= 20,
        17 | 18 => bytes.len() >= 12,
        _ => false,
    }
}

/// A whole IPv4 datagram in the packet that holds it: header length,
/// total length, how its frame was addressed, whether an error may be sent
/// about it, and whether it came in fragments.
#[derive(Clone, Copy)]
pub(crate) struct Whole4 {
    pub(crate) ihl: usize,
    pub(crate) total: usize,
    pub(crate) link: LinkCast,
    pub(crate) reportable: bool,
    pub(crate) fragmented: bool,
}

impl<M: Memory> Ip<M> {
    /// The specific destination of an IPv4 datagram (RFC 1122 3.2.1.3): the
    /// destination itself, or for a broadcast or multicast destination an
    /// address of the arrival interface, the host's first.
    fn spec_dest4(&self, destination: u32) -> Option<Address> {
        let group = self.config.broadcast_to4(destination) | multicast4(destination);
        if group {
            match self.config.first_local4() {
                Some(a) => Some(Address::V4(a)),
                None => None,
            }
        } else {
            Some(Address::V4(destination))
        }
    }

    /// The specific destination of an IPv6 packet: the destination in its
    /// header, multicast groups included (RFC 3542 6.2; RFC 8200 8.1).
    pub(crate) const fn spec_dest6(destination: u128) -> Option<Address> {
        Some(Address::V6(destination))
    }

    /// RFC 1122 3.2.2: whether an error about the datagram `d` may be sent.
    pub(crate) fn may_report4(&self, d: &[u8], ihl: usize, link: LinkCast) -> bool {
        let protocol = byte_at(d, 9);
        let kind = byte_at(d, ihl);
        let error = (kind == 3) | (kind == 4) | (kind == 5) | (kind == 11) | (kind == 12);
        if (protocol == 1) & error {
            return false;
        }
        let destination = be32(d, 16);
        if self.config.broadcast_to4(destination) {
            return false;
        }
        if multicast4(destination) {
            return false;
        }
        if matches!(link, LinkCast::Broadcast) {
            return false;
        }
        if be16(d, 6) & 0x1fff != 0 {
            return false;
        }
        self.config.single_host4(be32(d, 12))
    }

    /// RFC 4443 2.4(e): whether an error about the packet `p`, of `limit`
    /// octets, may be sent.
    pub(crate) fn may_report6(&self, p: &[u8], limit: usize, group: bool, exempt: bool) -> bool {
        let quoted = if limit <= p.len() { &p[..limit] } else { p };
        if icmp_error6(p, quoted_upper(quoted, byte_at(p, 6), 40), limit) {
            return false;
        }
        self.may_report6_addresses(p, group, exempt)
    }

    /// `may_report6` of a packet whose upper-layer header the walk found:
    /// `protocol` at `position`, up to `limit` octets. The structural walk
    /// `may_report6` makes ends at the same header, so it is not made again.
    pub(crate) fn may_report6_at(
        &self,
        p: &[u8],
        protocol: u8,
        position: usize,
        limit: usize,
        group: bool,
    ) -> bool {
        if icmp_error6(p, Some((protocol, position)), limit) {
            return false;
        }
        self.may_report6_addresses(p, group, false)
    }

    /// The address checks of RFC 4443 2.4(e): not to a multicast
    /// destination or link group unless `exempt`, nor from an unspecified,
    /// multicast or anycast source.
    fn may_report6_addresses(&self, p: &[u8], group: bool, exempt: bool) -> bool {
        let destination = be128(p, 24);
        if !exempt {
            if multicast6(destination) | group {
                return false;
            }
        }
        let source = be128(p, 8);
        if source == 0 {
            return false;
        }
        if multicast6(source) {
            return false;
        }
        !self.addresses.anycast(source)
    }

    /// RFC 1122 3.2.1.3 and 3.3.6: the datagram is for this host and its
    /// source is valid.
    fn addressed4(&self, source: u32, destination: u32, link: LinkCast) -> bool {
        if !self.config.destined4(destination) {
            return false;
        }
        if !self.config.valid_source4(source) {
            return false;
        }
        if matches!(link, LinkCast::Broadcast) {
            return self.config.broadcast_to4(destination) | multicast4(destination);
        }
        true
    }

    /// RFC 8200 3 and RFC 4291 2.5.3, 2.7: the packet is for this node and
    /// its source is valid. Only assigned addresses are the node's (RFC 4862
    /// 5.4).
    pub(crate) fn addressed6(&self, source: u128, destination: u128) -> bool {
        if destination == crate::config::LOOPBACK6 {
            return false;
        }
        let mine = self.addresses.own(destination)
            | (multicast6(destination)
                & crate::addresses::joined6(&self.addresses, &self.config.groups6, destination));
        if !mine {
            return false;
        }
        if multicast6(source) {
            return false;
        }
        if source == crate::config::LOOPBACK6 {
            return false;
        }
        !(multicast6(destination) & ((destination >> 112) & 0xf == 0))
    }

    /// One received IPv4 datagram, `link` how its frame was addressed. The
    /// caller checked room for what it makes.
    pub(crate) fn packet4(&mut self, packet: M::Packet, link: LinkCast) {
        let Some((ihl, total)) = well_formed4(packet.as_ref()) else {
            return;
        };
        let p = packet.as_ref();
        if !self.addressed4(be32(p, 12), be32(p, 16), link) {
            return;
        }
        let flags = be16(p, 6);
        if ihl != 20 {
            // A faulty option: Parameter Problem at it (RFC 1122 3.2.2.5).
            if let Some(pointer) = options_fault4(p, ihl) {
                self.refuse4(&packet, total, ihl, link, 12, 0, pointer);
                return;
            }
            // A source route not completed: the datagram is not at its final
            // destination, Source Route Failed (RFC 1122 3.3.5).
            if route_open4(p, ihl) {
                self.refuse4(&packet, total, ihl, link, 3, 5, 0);
                return;
            }
        }
        if flags & 0x3fff != 0 {
            self.fragment4(packet, ihl, total, link);
            return;
        }
        let reportable = self.may_report4(&p[..total], ihl, link);
        self.dispatch4(
            packet,
            Whole4 {
                ihl,
                total,
                link,
                reportable,
                fragmented: false,
            },
        );
    }

    /// An error of `kind` and `code` with `pointer` about a datagram the host
    /// does not pass on, when RFC 1122 3.2.2 allows one.
    #[allow(clippy::too_many_arguments)]
    fn refuse4(
        &mut self,
        packet: &M::Packet,
        total: usize,
        ihl: usize,
        link: LinkCast,
        kind: u8,
        code: u8,
        pointer: usize,
    ) {
        let p = &packet.as_ref()[..total];
        if self.may_report4(p, ihl, link) {
            self.report(
                Report {
                    ipv6: false,
                    kind,
                    code,
                    pointer: pointer as u32,
                },
                p,
            );
        }
    }

    /// A whole IPv4 datagram goes to its protocol (RFC 791 3.3; RFC 1122
    /// 3.4): ICMP to IP's own processing, a protocol the host has to it, any
    /// other answered with Protocol Unreachable (RFC 1122 3.2.2.1).
    pub(crate) fn dispatch4(&mut self, packet: M::Packet, w: Whole4) {
        let p = packet.as_ref();
        let protocol = p[9];
        if protocol == 1 {
            self.icmp4(packet, w);
            return;
        }
        if (protocol == 50) | (protocol == 51) | self.config.upper4.has(protocol) {
            self.deliver4(packet, w, protocol);
            return;
        }
        if w.reportable {
            let invoking = &p[..w.total];
            self.report(
                Report {
                    ipv6: false,
                    kind: 3,
                    code: 2,
                    pointer: 0,
                },
                invoking,
            );
        }
    }

    /// RECV: the datagram is owed to `protocol`; its record
    /// (`IpTransport.received4`) is built when it is taken (`delivery`).
    fn deliver4(&mut self, packet: M::Packet, w: Whole4, protocol: u8) {
        self.hand_up(Up::Upward(Recv::Transport {
            protocol,
            d: Arrived {
                packet,
                start: w.ihl as u32,
                end: w.total as u32,
                quoted: 0,
                link: w.link,
                reportable: w.reportable,
                fragmented: w.fragmented,
            },
        }));
    }

    /// A received ICMP message (RFC 792; RFC 1122 3.2.2): Echo, Echo Reply,
    /// Timestamp and Timestamp Reply go to the host's ICMP part (protocol 1)
    /// as a datagram; Destination Unreachable, Time Exceeded and Parameter
    /// Problem to the transport their quote names, a Fragmentation Needed
    /// lowering the path's estimate first (RFC 1191 3); a Redirect updates the
    /// route cache (RFC 1122 3.2.2.2). Every other type is dropped: Source
    /// Quench (RFC 6633 8), and Information and Address Mask, which this host
    /// does not offer (RFC 1122 3.2.2.7, 3.2.2.9). An Echo Request to a
    /// broadcast or multicast address may be silently discarded (RFC 1122
    /// 3.2.2.6), and is.
    fn icmp4(&mut self, packet: M::Packet, w: Whole4) {
        let p = packet.as_ref();
        let bytes = &p[w.ihl..w.total];
        let destination = be32(p, 16);
        let group = self.config.broadcast_to4(destination) | multicast4(destination);
        if !valid_icmp4(bytes) {
            return;
        }
        let kind = bytes[0];
        match kind {
            8 => {
                if !group {
                    self.deliver4(packet, w, 1);
                }
            }
            0 | 13 | 14 => self.deliver4(packet, w, 1),
            3 | 11 | 12 => {
                if (kind == 3) & (bytes[1] == 4) & self.config.discover4 {
                    self.too_big4(bytes);
                }
                self.transport_error(packet, w.ihl, w.total, w.fragmented, false);
            }
            5 => self.redirect4(bytes, Address::V4(be32(p, 12))),
            _ => {}
        }
    }

    /// RFC 1122 3.2.2.2: a Redirect from the current first hop for the
    /// quoted destination moves the route.
    fn redirect4(&mut self, bytes: &[u8], sender: Address) {
        let code = byte_at(bytes, 1);
        if code > 3 {
            return;
        }
        let gateway = be32(bytes, 4);
        let q = if bytes.len() >= 8 {
            &bytes[8..]
        } else {
            &bytes[..0]
        };
        if !crate::paths::quoted_header4(q) {
            return;
        }
        let destination = Address::V4(be32(q, 16));
        let tos = if code >= 2 { Some(byte_at(q, 1)) } else { None };
        self.redirect(sender, destination, tos, Address::V4(gateway));
    }

    /// The record of an item owed upward, built as it is taken.
    pub(crate) fn built(&self, owed: Owed<M::Packet>) -> crate::Up<M> {
        match owed {
            Up::Upward(Recv::Transport { protocol, d }) => Up::Upward(Recv::Transport {
                protocol,
                d: self.delivery(d),
            }),
            Up::Upward(Recv::Error { protocol, e }) => Up::Upward(Recv::Error {
                protocol,
                e: self.errored(protocol, e),
            }),
            Up::Upward(Recv::None) => Up::Upward(Recv::None),
            Up::Done { protocol, result } => Up::Done { protocol, result },
            Up::Answer { protocol, reply } => Up::Answer { protocol, reply },
            Up::PathMtu { protocol, notice } => Up::PathMtu { protocol, notice },
            Up::ProbeDue { protocol, notice } => Up::ProbeDue { protocol, notice },
            Up::RefusedSetting { protocol, value } => Up::RefusedSetting { protocol, value },
        }
    }

    /// The RECV record of a datagram owed to a transport
    /// (`IpTransport.received4`, `IpTransport.received6`).
    fn delivery(&self, a: Arrived<M::Packet>) -> crate::Datagram<M> {
        let start = a.start as usize;
        let end = a.end as usize;
        let p = a.packet.as_ref();
        let received = if byte_at(p, 0) >> 4 == 6 {
            let source = be128(p, 8);
            let destination = be128(p, 24);
            Received {
                datagram: Datagram {
                    source: Address::V6(source),
                    destination: Address::V6(destination),
                    specific_destination: Self::spec_dest6(destination),
                    bytes: Span { start, end },
                    options: Passed::Ipv6(Span {
                        start: 40,
                        end: start,
                    }),
                    tos: ((byte_at(p, 0) & 15) << 4) | (byte_at(p, 1) >> 4),
                    reply_allowed: a.reportable,
                    directed_broadcast: false,
                },
                facts: AddressFacts {
                    interface_addresses: HostAddresses,
                    link: a.link,
                    source_directed_broadcast: false,
                    from_outside: true,
                    source_anycast: self.config.anycast6.has(source),
                },
            }
        } else {
            let source = be32(p, 12);
            let destination = be32(p, 16);
            let options = if start == 20 {
                Options4::NONE
            } else {
                passed_options4(p, start)
            };
            Received {
                datagram: Datagram {
                    source: Address::V4(source),
                    destination: Address::V4(destination),
                    specific_destination: self.spec_dest4(destination),
                    bytes: Span { start, end },
                    options: Passed::Ipv4(options),
                    tos: byte_at(p, 1),
                    reply_allowed: a.reportable,
                    directed_broadcast: self.config.broadcast4.has(destination)
                        | (destination == 0),
                },
                facts: AddressFacts {
                    interface_addresses: HostAddresses,
                    link: a.link,
                    source_directed_broadcast: self.config.broadcast4.has(source),
                    from_outside: true,
                    source_anycast: false,
                },
            }
        };
        Delivery {
            packet: a.packet,
            received,
            invoking: Span { start: 0, end },
        }
    }

    /// The source, destination, TTL or Hop Limit and specific destination
    /// of the ICMP message in `p`: from its IP header, or for a message IP
    /// made itself (`made`), the quoted source and IP's own limit.
    fn error_from(
        &self,
        p: &[u8],
        made: bool,
        ipv6: bool,
    ) -> (Address, Address, u8, Option<Address>) {
        if made {
            let own = if ipv6 {
                Address::V6(be128(p, 16))
            } else {
                Address::V4(be32(p, 20))
            };
            let hop = if ipv6 { self.hop_limit } else { self.ttl };
            return (own, own, hop, Some(own));
        }
        if ipv6 {
            let destination = be128(p, 24);
            return (
                Address::V6(be128(p, 8)),
                Address::V6(destination),
                byte_at(p, 7),
                Self::spec_dest6(destination),
            );
        }
        let destination = be32(p, 16);
        (
            Address::V4(be32(p, 12)),
            Address::V4(destination),
            byte_at(p, 8),
            self.spec_dest4(destination),
        )
    }

    /// The record of an ICMP error owed to the transport `protocol` its
    /// quote names (`IpTransport.error4`, `IpTransport.error6`).
    fn errored(&self, protocol: u8, a: Arrived<M::Packet>) -> crate::Error<M> {
        let start = a.start as usize;
        let end = a.end as usize;
        let p = a.packet.as_ref();
        // A message IP made itself about a datagram it could not send
        // (`address_unreachable`) has no IP header: it is from and to the
        // quoted source.
        let made = start == 0;
        let version_at = if made { 8 } else { 0 };
        let ipv6 = byte_at(p, version_at) >> 4 == 6;
        let (source, destination, hop_limit, spec_dest) = self.error_from(p, made, ipv6);
        let message = IcmpMessage {
            kind: byte_at(p, start),
            code: byte_at(p, start + 1),
            rest: [
                byte_at(p, start + 4),
                byte_at(p, start + 5),
                byte_at(p, start + 6),
                byte_at(p, start + 7),
            ],
        };
        let quote_start = start + 8;
        let upper = quote_start + a.quoted as usize;
        Errored {
            packet: a.packet,
            error: TransportError {
                control: Control {
                    source,
                    destination,
                    hop_limit,
                    fragment_header: a.fragmented,
                    header: Span {
                        start: 0,
                        end: start,
                    },
                    spec_dest,
                    bytes: Span { start, end },
                },
                protocol,
                original_header: Span {
                    start: quote_start,
                    end: upper,
                },
                quoted: Span { start: upper, end },
                message,
            },
        }
    }

    /// RFC 1122 3.2.2: a received ICMP error goes to the transport its quote
    /// names, when the host has it ("the IP protocol number MUST be
    /// extracted from the original header and used to select the
    /// appropriate transport protocol entity"); one about an ICMP message
    /// goes to the host's ICMP part (protocol 1 or 58). A quote that names no protocol is
    /// dropped: "In cases where it is not possible to retrieve the
    /// upper-layer protocol" (RFC 4443 2.4(b)).
    pub(crate) fn transport_error(
        &mut self,
        packet: M::Packet,
        start: usize,
        end: usize,
        fragmented: bool,
        ipv6: bool,
    ) {
        let all = packet.as_ref();
        let bytes = &all[start..end];
        let parsed = if bytes.len() < 8 {
            None
        } else {
            let q = &bytes[8..];
            if ipv6 {
                if (q.len() >= 40) & (byte_at(q, 0) >> 4 == 6) {
                    quoted_upper(q, byte_at(q, 6), 40)
                } else {
                    None
                }
            } else if crate::paths::quoted_header4(q) {
                Some((byte_at(q, 9), (byte_at(q, 0) & 15) as usize * 4))
            } else {
                None
            }
        };
        let Some((protocol, position)) = parsed else {
            return;
        };
        let own_icmp = if ipv6 { 58 } else { 1 };
        let known = if protocol == own_icmp {
            true
        } else if ipv6 {
            self.config.upper6.has(protocol)
        } else {
            self.config.upper4.has(protocol)
        };
        if !known {
            return;
        }
        self.hand_up(Up::Upward(Recv::Error {
            protocol,
            e: Arrived {
                packet,
                start: start as u32,
                end: end as u32,
                quoted: position as u32,
                link: LinkCast::Unicast,
                reportable: false,
                fragmented,
            },
        }));
    }

    /// A delivery handed back with the Port Unreachable verdict (RFC 1122
    /// 4.1.3.1; `IpHostRules.portUnreachableReport`): Destination
    /// Unreachable, code 3 (RFC 792) or 4 (RFC 4443 3.1), quoting the packet,
    /// when IP judged an error may be sent about it (`replyAllowed`).
    pub(crate) fn unreachable(&mut self, d: crate::Datagram<M>) {
        if !d.received.datagram.reply_allowed {
            return;
        }
        let ipv6 = d.received.datagram.source.is_v6();
        let all = d.packet.as_ref();
        if (d.invoking.start > d.invoking.end) | (d.invoking.end > all.len()) {
            return;
        }
        let invoking = &all[d.invoking.start..d.invoking.end];
        let whole = if ipv6 {
            (invoking.len() >= 40) && (payload_length6(invoking) == invoking.len() - 40)
        } else {
            match well_formed4(invoking) {
                Some((_, total)) => total == invoking.len(),
                None => false,
            }
        };
        if !whole {
            return;
        }
        self.report(
            Report {
                ipv6,
                kind: if ipv6 { 1 } else { 3 },
                code: if ipv6 { 4 } else { 3 },
                pointer: 0,
            },
            invoking,
        );
    }
}
