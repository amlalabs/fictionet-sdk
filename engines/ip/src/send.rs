//! Sending: the next hop (RFC 1122 3.3.1; RFC 4861 5.2), the checks a SEND
//! passes (RFC 1122 3.2.1, 3.3.3; RFC 791 3.1; RFC 8200 3, 5), the headers
//! written, IPv4 fragmentation (RFC 791 3.2), Path MTU probes (RFC 1191
//! 6.5; RFC 8201 5.4) and the sent history Path MTU reports are checked
//! against (RFC 8201 4).
//!
//! Each datagram goes to the link whole in one packet of the pool: the
//! headers IP writes, then the payload, copied once.

use fictionet_codec::checksum;
use fictionet_core::Address;
use fictionet_core::pool::Packets;
use fictionet_interface_datagrams::{Options4, SendRefusal, SendResult, Up};
use fictionet_interface_packets::{Frame, FromIp};

use crate::config::LOOPBACK6;
use crate::engine::{
    Ip, Memory, Route, body_of, datagram_of, loopback4, multicast4, multicast6, options_of,
    options4_of, route_tos,
};
use crate::options4::{pad_options4, put_options4, sendable_options4, strict_route4};
use crate::send6::{jumbo_inserted, send_payload_length6, supplied_jumbo_ok, write_head6};
use crate::wire::{byte_at, put16, put32, put128};

/// Where a datagram goes next, and the route the choice adds, if any.
pub(crate) struct Hop {
    pub next: Address,
    pub added: Option<Route>,
}

/// The IPv6 extension header a send writes after the IPv6 header.
#[derive(Clone, Copy)]
pub(crate) enum Ext6 {
    None,
    /// RFC 2675 2-3: an eight-octet Hop-by-Hop header with only a Jumbo
    /// Payload option, for a payload over 65,535 octets.
    Jumbo,
    /// RFC 8200 4.5: a Fragment header with this Identification, at offset
    /// zero with M clear (each fragment sets its own).
    Fragment(u32),
}

/// The headers of an IPv4 datagram's fragments (RFC 791 3.2): the first
/// one's, with every option, and the later ones', with the copied options,
/// each with where it ends.
#[derive(Clone, Copy)]
struct Heads4 {
    first: [u8; 72],
    first_end: usize,
    later: [u8; 72],
    later_end: usize,
}

/// A datagram's headers, before they are written.
#[derive(Clone, Copy)]
pub(crate) struct Head {
    pub(crate) source: Address,
    pub(crate) destination: Address,
    pub(crate) protocol: u8,
    pub(crate) tos: u8,
    pub(crate) hop_limit: u8,
    pub(crate) dont_fragment: bool,
    pub(crate) id: u16,
    /// The IPv4 options as asked, before padding and the originating
    /// host's stamps.
    pub(crate) options: Options4,
    /// The IPv6 extension header written after the IPv6 header.
    pub(crate) ext6: Ext6,
}

/// The first sixteen octets of an IPv4 header without options (RFC 791
/// 3.1) as one number, its checksum zero.
#[inline]
fn fixed4_word(h: &Head, total: u16, source: u32) -> u128 {
    let flags: u64 = if h.dont_fragment { 0x40 } else { 0 };
    // The fields do not overlap, so the sums are the octets side by side.
    let w0: u64 = 0x4500_0000_0000_0000
        + u64::from(h.tos) * 0x0001_0000_0000_0000
        + u64::from(total) * 0x0001_0000_0000
        + u64::from(h.id) * 0x0001_0000
        + flags * 0x0100;
    let w1: u64 = u64::from(h.hop_limit) * 0x0100_0000_0000_0000
        + u64::from(h.protocol) * 0x0001_0000_0000_0000
        + u64::from(source);
    u128::from(w0) * 0x0001_0000_0000_0000_0000 + u128::from(w1)
}

/// Writes the IPv4 header with its options and checksum (the options padded
/// and stamped at `now`) or the IPv6 header for `body` octets after it, and
/// returns its length.
pub(crate) fn write_head(out: &mut [u8; 72], h: &Head, body: usize, now: u64) -> usize {
    match (h.source, h.destination) {
        (Address::V4(source), Address::V4(destination)) => {
            let end = if h.options.len == 0 {
                20
            } else {
                put_options4(out, h.options.bytes(), now, u32::from_be_bytes(source))
            };
            if end == 20 {
                put128(
                    out,
                    0,
                    fixed4_word(h, (end + body) as u16, u32::from_be_bytes(source)),
                );
                put32(out, 16, u32::from_be_bytes(destination));
                let sum = checksum::internet(&out[..end]);
                put16(out, 10, sum);
                return end;
            }
            out[0] = 0x40 | (end / 4) as u8;
            out[1] = h.tos;
            put16(out, 2, (end + body) as u16);
            put16(out, 4, h.id);
            out[6] = if h.dont_fragment { 0x40 } else { 0 };
            out[7] = 0;
            out[8] = h.hop_limit;
            out[9] = h.protocol;
            out[10] = 0;
            out[11] = 0;
            put32(out, 12, u32::from_be_bytes(source));
            put32(out, 16, u32::from_be_bytes(destination));
            let sum = checksum::internet(&out[..end]);
            put16(out, 10, sum);
            end
        }
        (Address::V6(source), Address::V6(destination)) => write_head6(
            out,
            h,
            u128::from_be_bytes(source),
            u128::from_be_bytes(destination),
            body,
        ),
        _ => 0,
    }
}

/// The type of service a frame goes to the link with: the IPv4 header's
/// Type of Service octet (RFC 1122 2.4, 3.2.1.6), or the IPv6 header's
/// Traffic Class (RFC 8200 7), read from the headers written.
pub(crate) fn frame_tos(head: &[u8; 72]) -> u8 {
    if head[0] >> 4 == 6 {
        (head[0] << 4) | (head[1] >> 4)
    } else {
        head[1]
    }
}

/// Whether a datagram of `head` header octets and `payload` data octets is
/// longer than `limit`, without adding the two.
pub(crate) const fn beyond(head: u64, payload: u64, limit: u64) -> bool {
    if payload > limit {
        true
    } else {
        head > limit - payload
    }
}

/// The octets of data a packet of `header` octets of header holds within
/// `emtu`.
const fn room_after(emtu: u64, header: usize) -> u64 {
    if emtu > header as u64 {
        emtu - header as u64
    } else {
        0
    }
}

/// The most data a fragment that is not the last, of `header` octets of
/// header, carries within `emtu`: a multiple of eight (RFC 791 3.2).
const fn fragment_room(emtu: u64, header: usize) -> u64 {
    room_after(emtu, header) / 8 * 8
}

/// Sets Total Length, More Fragments and the offset (in octets) of the IPv4
/// header in `out` ending at `end`, and its checksum.
fn place_fragment(out: &mut [u8; 72], end: usize, data: u64, more: bool, offset: u64) {
    put16(out, 2, (end as u64 + data) as u16);
    let flags = if more { 0x2000u16 } else { 0 };
    put16(out, 6, flags | (offset / 8) as u16);
    out[10] = 0;
    out[11] = 0;
    let sum = checksum::internet(&out[..end]);
    put16(out, 10, sum);
}

/// The options a later fragment carries (RFC 791 3.2): those of the first
/// fragment's header `first` (ending at `end`) whose copied flag is set,
/// in order, without padding.
fn copied_options(first: &[u8; 72], end: usize) -> Options4 {
    let mut out = Options4::NONE;
    let mut n = 0;
    let mut at = 20;
    while at < end {
        let kind = first[at];
        if kind == 0 {
            at = end;
        } else if kind == 1 {
            at += 1;
        } else {
            let len = first[at + 1] as usize;
            let stop = if (len < 2) | (at + len > end) {
                end
            } else {
                at + len
            };
            if kind >= 128 {
                let mut k = at;
                while k < stop {
                    if n < 40 {
                        out.octets[n] = first[k];
                        n += 1;
                    }
                    k += 1;
                }
            }
            at = stop;
        }
    }
    out.len = n as u8;
    out
}

/// RFC 791 3.2's cut of `length` octets of data: when the whole fits after
/// the first header (`whole` octets of room), one fragment; otherwise the
/// first carries `first` octets, and each remainder goes whole when it fits
/// after a later header (`last` octets of room), else gives up `later`.
#[derive(Clone, Copy)]
pub(crate) struct Plan {
    length: u64,
    first: u64,
    later: u64,
    pub(crate) count: u64,
}

impl Plan {
    const fn new(length: u64, whole: u64, first: u64, later: u64, last: u64) -> Self {
        let count = if length <= whole {
            1
        } else {
            let rest = length - first;
            let over = if rest > last { rest - last } else { 0 };
            2 + over.div_ceil(later)
        };
        Self {
            length,
            first,
            later,
            count,
        }
    }

    /// Where fragment `k` starts in the data.
    const fn start(&self, k: u64) -> u64 {
        if k == 0 {
            0
        } else {
            self.first + (k - 1) * self.later
        }
    }

    /// Where fragment `k` ends in the data: the last ends with it.
    const fn end(&self, k: u64) -> u64 {
        if k + 1 >= self.count {
            return self.length;
        }
        let size = if k == 0 { self.first } else { self.later };
        self.start(k) + size
    }
}

/// The datagram of the headers `head` and the octets `body`, written into a
/// packet of the pool `packets`; none when it has no slot that big.
pub(crate) fn datagram<P: Packets>(packets: &mut P, head: &[u8], body: &[u8]) -> Option<P::Packet> {
    let total = head.len() + body.len();
    let Some(mut packet) = packets.take(total) else {
        return None;
    };
    let to: &mut [u8] = packet.as_mut();
    if to.len() != total {
        return None;
    }
    to[..head.len()].copy_from_slice(head);
    to[head.len()..].copy_from_slice(body);
    Some(packet)
}

impl<M: Memory> Ip<M> {
    /// A usable default gateway (RFC 1122 3.3.1.4): the first not judged
    /// failed, or the first when all have failed.
    fn default_gateway(&self, ipv6: bool) -> Option<Address> {
        let n = self.config.gateway_count(ipv6);
        if n == 0 {
            return None;
        }
        let mut i = 0;
        while i < n {
            let g = self.config.gateway(ipv6, i);
            if !self.failed_gateway(&g) {
                return Some(g);
            }
            i += 1;
        }
        Some(self.config.gateway(ipv6, 0))
    }

    /// Whether the destination goes straight to the link: RFC 3927 2.6.2,
    /// RFC 1122 3.3.1.1 and RFC 4861 5.2.
    fn direct(&self, source: &Address, destination: &Address) -> bool {
        match (source, destination) {
            (Address::V4(s), Address::V4(d)) => {
                let (s, d) = (u32::from_be_bytes(*s), u32::from_be_bytes(*d));
                crate::routes::must_send_direct4(s, d)
                    | (d == u32::MAX)
                    | multicast4(d)
                    | self.config.connected4(s, d)
            }
            (_, Address::V6(d)) => {
                let d = u128::from_be_bytes(*d);
                multicast6(d) | self.config.on_link_to6(d)
            }
            (Address::V6(_), Address::V4(d)) => {
                let d = u32::from_be_bytes(*d);
                (d == u32::MAX) | multicast4(d) | self.config.broadcast_to4(d)
            }
        }
    }

    /// The next hop for a datagram and the route cache entry it adds, or
    /// none when no next hop exists (RFC 1122 3.3.1.1, 3.3.1.2; RFC 4861
    /// 5.2).
    pub(crate) fn next_hop(&self, source: &Address, destination: &Address, tos: u8) -> Option<Hop> {
        if self.direct(source, destination) {
            return Some(Hop {
                next: *destination,
                added: None,
            });
        }
        if let Some(g) = self.route(destination, tos) {
            return Some(Hop {
                next: g,
                added: None,
            });
        }
        match self.default_gateway(destination.is_v6()) {
            Some(g) => Some(Hop {
                next: g,
                added: Some(Route {
                    destination: *destination,
                    tos: route_tos(destination.is_v6(), tos),
                    gateway: g,
                }),
            }),
            None => None,
        }
    }

    /// A directly reachable first hop for a Strict Source Route: a
    /// connected network or either link-local endpoint (RFC 791 3.1; RFC
    /// 3927 2.6.2).
    fn reachable4(&self, source: u32, destination: u32) -> bool {
        crate::routes::must_send_direct4(source, destination)
            | self.config.connected4(source, destination)
    }

    /// Where the header of an IPv4 send with options `asked` ends, when they
    /// may be sent (RFC 791 3.1): valid, and a strict route only to a
    /// directly reachable destination (RFC 1122 3.2.1.8(c)).
    fn header_end4(&self, asked: &[u8], source: u32, destination: u32) -> Option<usize> {
        if asked.is_empty() {
            return Some(20);
        }
        let mut padded = [0u8; 72];
        let end = pad_options4(&mut padded, asked);
        if !sendable_options4(&padded[..], end) {
            return None;
        }
        if strict_route4(&padded[..], end) & !self.reachable4(source, destination) {
            return None;
        }
        Some(end)
    }

    /// Whether an IPv4 SEND `r` may go as one datagram within `emtu`
    /// octets, and if not why (`IpHostPaths.SendResultUp4`): its source is the host's, valid (RFC 1122 3.2.1.3), its
    /// destination not {0, ..} or loopback, not an ICMP error (only IP sends
    /// those, RFC 1122 3.2.2), a TTL other than zero (RFC 1122 3.2.1.7), its
    /// options sendable, and its size within `emtu` and, with Path MTU
    /// Discovery on, within the receiver's assurance (RFC 1122 3.3.3). The
    /// caller finds its next hop.
    fn sendable4(
        &self,
        r: &crate::Send<M>,
        source: u32,
        destination: u32,
        emtu: u64,
    ) -> Result<(), SendRefusal> {
        // RFC 791 3.1: at most forty octets of options, all in the payload.
        let n = r.options.len as usize;
        if (n > 40) | (n > r.payload.as_ref().len()) {
            return Err(SendRefusal::Arguments);
        }
        let payload = datagram_of(r);
        let local = self.config.local4(source) | (r.initializing & (source >> 24 == 0));
        let kind = byte_at(payload, 0);
        let icmp_error = (r.protocol == 1)
            & ((kind == 3) | (kind == 4) | (kind == 5) | (kind == 11) | (kind == 12));
        let ttl_zero = match r.hop_limit {
            Some(v) => v == 0,
            None => false,
        };
        let allowed = local
            & self.config.valid_source4(source)
            & !icmp_error
            & (destination >> 24 != 0)
            & !loopback4(destination)
            & !ttl_zero;
        if !allowed {
            return Err(SendRefusal::Arguments);
        }
        let Some(end) = self.header_end4(options_of(r), source, destination) else {
            return Err(SendRefusal::Arguments);
        };
        let length = payload.len() as u64;
        let cap = if emtu < 65535 { emtu } else { 65535 };
        let assured = match r.receiver_limit {
            Some(v) => v as u64,
            None => 576,
        };
        if beyond(end as u64, length, cap)
            | (self.config.discover4 & beyond(end as u64, length, assured))
        {
            return Err(SendRefusal::TooLarge);
        }
        Ok(())
    }

    /// Whether an IPv6 SEND `r` may go as one packet within `emtu` octets
    /// (RFC 8200 3, 5; RFC 4291 2.5.2, 2.5.3, 2.7; RFC 4443 2.1; RFC 2675),
    /// and if not why. The caller finds its next hop.
    pub(crate) fn sendable6(
        &self,
        r: &crate::Send<M>,
        source: u128,
        destination: u128,
        emtu: u64,
    ) -> Result<(), SendRefusal> {
        let first = byte_at(r.payload.as_ref(), 0);
        // RFC 4291 2.5.2: the unspecified address is the source "of any
        // IPv6 packets sent by an initializing host before it has learned
        // its own address".
        let unspecified = r.initializing & (source == 0);
        if !(self.addresses.own(source) | unspecified) {
            return Err(SendRefusal::Arguments);
        }
        if multicast6(source) | (source == LOOPBACK6) | (destination == LOOPBACK6) {
            return Err(SendRefusal::Arguments);
        }
        if (r.protocol == 58) & (first < 128) {
            return Err(SendRefusal::Arguments);
        }
        if destination == 0 {
            return Err(SendRefusal::Arguments);
        }
        if multicast6(destination) & ((destination >> 112) & 0xf == 0) {
            return Err(SendRefusal::Arguments);
        }
        if r.options.len != 0 {
            return Err(SendRefusal::Arguments);
        }
        let length = send_payload_length6(r);
        if length >= 1 << 32 {
            return Err(SendRefusal::TooLarge);
        }
        if !supplied_jumbo_ok(r) {
            return Err(SendRefusal::Arguments);
        }
        if 40 + length <= emtu {
            Ok(())
        } else {
            Err(SendRefusal::TooLarge)
        }
    }

    /// The headers of the datagram `r` sends with Identification `id`: TOS
    /// and protocol as asked, the request's hop limit, else the configured
    /// TTL or Hop Limit, and the options as asked. An IPv6 packet is never
    /// fragmented on the way, so it counts as Don't Fragment.
    pub(crate) fn head_of(&self, r: &crate::Send<M>, id: u16) -> Head {
        let ipv6 = r.destination.is_v6();
        Head {
            source: r.source,
            destination: r.destination,
            protocol: r.protocol,
            tos: r.tos,
            hop_limit: match r.hop_limit {
                Some(v) => v,
                None => {
                    if ipv6 {
                        self.hop_limit
                    } else {
                        self.ttl
                    }
                }
            },
            dont_fragment: ipv6 | r.dont_fragment,
            id,
            options: options4_of(options_of(r)),
            ext6: Ext6::None,
        }
    }

    /// A transport's SEND, from the protocol `protocol` asked through: out
    /// whole when it may, in fragments when it is too large and may be
    /// fragmented, refused otherwise. The protocol learns which (RFC 1122
    /// 3.4: SEND "=> result").
    pub(crate) fn send(&mut self, protocol: u8, r: crate::Send<M>) {
        let outcome = match (r.source, r.destination) {
            (Address::V4(s), Address::V4(d)) => {
                self.send4(r, u32::from_be_bytes(s), u32::from_be_bytes(d))
            }
            (Address::V6(s), Address::V6(d)) => {
                self.send6(r, u128::from_be_bytes(s), u128::from_be_bytes(d))
            }
            _ => Err(SendRefusal::Arguments),
        };
        let result = match outcome {
            Ok(()) => SendResult::Sent,
            Err(refusal) => SendResult::Refused(refusal),
        };
        self.hand_up(Up::Done { protocol, result });
    }

    /// An IPv4 SEND.
    fn send4(&mut self, r: crate::Send<M>, s: u32, d: u32) -> Result<(), SendRefusal> {
        let Some(hop) = self.next_hop(&r.source, &r.destination, r.tos) else {
            return Err(SendRefusal::NoRoute);
        };
        let emtu = self.emtu_s4(s, d, r.tos);
        match self.sendable4(&r, s, d, emtu) {
            Ok(()) => {
                // An atomic datagram's Identification may be any value (RFC
                // 6864 4.1): zero.
                let id = if r.dont_fragment {
                    0
                } else {
                    match self.draw_id(&r.source, &r.destination, r.protocol) {
                        Some(id) => id as u16,
                        None => return Err(SendRefusal::Arguments),
                    }
                };
                let head = self.head_of(&r, id);
                let Some(body) = body_of(r.payload, r.options.len) else {
                    return Err(SendRefusal::Arguments);
                };
                self.transmit(&head, body, hop)
            }
            Err(SendRefusal::TooLarge) => {
                if r.dont_fragment {
                    return Err(SendRefusal::TooLarge);
                }
                match self.sendable4(&r, s, d, 65535) {
                    Ok(()) => {
                        let head = self.head_of(&r, 0);
                        let Some(body) = body_of(r.payload, r.options.len) else {
                            return Err(SendRefusal::Arguments);
                        };
                        self.fragments4(&head, body, hop)
                    }
                    Err(refusal) => Err(refusal),
                }
            }
            Err(refusal) => Err(refusal),
        }
    }

    /// Writes the headers for `body` and gives the datagram to the link for
    /// its next hop; the route the next hop chose goes into the cache. A
    /// datagram the pool has no slot for is a local network error (RFC 791
    /// 3.3: "Error = error in arguments or local network error"): nothing
    /// is sent.
    pub(crate) fn transmit(
        &mut self,
        head: &Head,
        body: M::Packet,
        hop: Hop,
    ) -> Result<(), SendRefusal> {
        // Only a request taken without the room `room_for_request` asks finds
        // no row; it is refused as breaking IP's rules.
        if self.down.free() == 0 {
            return Err(SendRefusal::Arguments);
        }
        let mut out = [0u8; 72];
        let length = write_head(&mut out, head, body.as_ref().len(), self.now);
        let tos = frame_tos(&out);
        let Some(packet) = datagram(&mut self.packets, &out[..length], body.as_ref()) else {
            return Err(SendRefusal::LocalNetwork);
        };
        if head.destination.is_v6() {
            self.keep_sent(packet.as_ref());
        }
        self.add_route(hop.added);
        self.hand_down(FromIp::Send(Frame {
            next_hop: hop.next,
            bytes: packet,
            tos,
        }));
        Ok(())
    }

    /// RFC 791 3.2; RFC 1122 3.3.3; RFC 6864 4.3: the datagram of `head`
    /// and `body` goes out in fragments within EMTU_S, each but the last
    /// carrying a multiple of eight data octets, the first with every
    /// option and later ones with the copied ones, under one fresh
    /// Identification.
    pub(crate) fn fragments4(
        &mut self,
        head: &Head,
        body: M::Packet,
        hop: Hop,
    ) -> Result<(), SendRefusal> {
        let (source, destination) = match (head.source, head.destination) {
            (Address::V4(s), Address::V4(d)) => (u32::from_be_bytes(s), u32::from_be_bytes(d)),
            _ => return Err(SendRefusal::Arguments),
        };
        let length = body.as_ref().len() as u64;
        // Every fragment carries data, so an empty datagram has none.
        if length == 0 {
            return Err(SendRefusal::Arguments);
        }
        let plain = Head {
            dont_fragment: false,
            id: 0,
            ext6: Ext6::None,
            ..*head
        };
        let mut first = [0u8; 72];
        let first_end = write_head(&mut first, &plain, 0, self.now);
        let later_head = Head {
            options: copied_options(&first, first_end),
            ..plain
        };
        let mut later = [0u8; 72];
        let later_end = write_head(&mut later, &later_head, 0, self.now);
        let emtu = self.emtu_s4(source, destination, head.tos);
        let first_room = fragment_room(emtu, first_end);
        let later_room = fragment_room(emtu, later_end);
        if (first_room < 8) | (later_room < 8) {
            return Err(SendRefusal::TooLarge);
        }
        let plan = Plan::new(
            length,
            room_after(emtu, first_end),
            first_room,
            later_room,
            room_after(emtu, later_end),
        );
        if plan.count > self.down.capacity() as u64 {
            return Err(SendRefusal::TooLarge);
        }
        // Only a request taken without the room `room_for_request` asks finds
        // none here; it is refused as breaking IP's rules.
        if plan.count > self.down.free() as u64 {
            return Err(SendRefusal::Arguments);
        }
        let Some(id) = self.draw_id(&head.source, &head.destination, head.protocol) else {
            return Err(SendRefusal::Arguments);
        };
        put16(&mut first, 4, id as u16);
        put16(&mut later, 4, id as u16);
        let before = self.down.len();
        let heads = Heads4 {
            first,
            first_end,
            later,
            later_end,
        };
        let handed = self.fragments4_out(hop.next, &heads, body.as_ref(), plan);
        // A fragment the pool has no slot for is a local network error (RFC
        // 791 3.3): the fragments made go back and nothing is sent.
        if !handed {
            self.down.cut(before);
            return Err(SendRefusal::LocalNetwork);
        }
        self.add_route(hop.added);
        Ok(())
    }

    /// The fragments of `plan` to the link, the first with the first header
    /// and the rest with the later one, until one does not go. Returns
    /// whether all went.
    fn fragments4_out(&mut self, next: Address, heads: &Heads4, body: &[u8], plan: Plan) -> bool {
        let mut handed = true;
        let mut k = 0;
        while (k < plan.count) & handed {
            let start = plan.start(k) as usize;
            let end = plan.end(k) as usize;
            let out = if k == 0 { heads.first } else { heads.later };
            let header = if k == 0 {
                heads.first_end
            } else {
                heads.later_end
            };
            handed = self.fragment_out(
                next,
                out,
                header,
                &body[start..end],
                k + 1 < plan.count,
                start as u64,
            );
            k += 1;
        }
        handed
    }

    /// One IPv4 fragment to the link: the header `out` of `header` octets
    /// placed for `data` at `offset`, then `data`, in a packet of its own.
    /// Returns whether it went: false when the pool has no slot for it.
    fn fragment_out(
        &mut self,
        next: Address,
        out: [u8; 72],
        header: usize,
        data: &[u8],
        more: bool,
        offset: u64,
    ) -> bool {
        let mut head = out;
        place_fragment(&mut head, header, data.len() as u64, more, offset);
        let tos = frame_tos(&head);
        let Some(packet) = datagram(&mut self.packets, &head[..header], data) else {
            return false;
        };
        self.hand_down(FromIp::Send(Frame {
            next_hop: next,
            bytes: packet,
            tos,
        }));
        true
    }

    /// A Path MTU probe of size `mtu` (RFC 1191 6.5; RFC 8201 5.4): when it
    /// may go it is sent whole and the path records it; otherwise it is
    /// refused. The protocol learns which.
    pub(crate) fn probe(&mut self, protocol: u8, request: crate::Send<M>, mtu: u32) {
        let hop = self.next_hop(&request.source, &request.destination, request.tos);
        let outcome = match hop {
            None => Err(SendRefusal::NoRoute),
            Some(hop) => match self.probe_sendable(&request, mtu) {
                Ok(()) => {
                    let mut head = self.head_of(&request, 0);
                    if request.destination.is_v6() & jumbo_inserted(&request) {
                        head.ext6 = Ext6::Jumbo;
                    }
                    let source = request.source;
                    let destination = request.destination;
                    let tos = request.tos;
                    let sent = match body_of(request.payload, request.options.len) {
                        Some(body) => self.transmit(&head, body, hop),
                        None => Err(SendRefusal::Arguments),
                    };
                    if matches!(sent, Ok(())) {
                        self.probe_path(&source, &destination, tos, mtu);
                    }
                    sent
                }
                Err(refusal) => Err(refusal),
            },
        };
        let result = match outcome {
            Ok(()) => SendResult::Sent,
            Err(refusal) => SendResult::Refused(refusal),
        };
        self.hand_up(Up::Done { protocol, result });
    }

    /// Whether a probe of size `mtu` may go: probes are allowed on the
    /// path, the size is at most the first-hop MTU and above the path's
    /// estimate, and the request is sendable with that size as the estimate
    /// and makes a packet of exactly that size. An IPv4 probe sets Don't
    /// Fragment (RFC 1191 3), so it is atomic.
    fn probe_sendable(&self, r: &crate::Send<M>, mtu: u32) -> Result<(), SendRefusal> {
        let ipv6 = r.destination.is_v6();
        let first = if ipv6 {
            self.config.mtu6
        } else {
            self.config.mtu4
        };
        if mtu > first {
            return Err(SendRefusal::TooLarge);
        }
        let estimate = match self.known_mtu(&r.source, &r.destination, r.tos) {
            Some(e) => e,
            None => first,
        };
        if estimate >= mtu {
            return Err(SendRefusal::Arguments);
        }
        if !self.probe_allowed(&r.source, &r.destination, r.tos, false) {
            return Err(SendRefusal::Arguments);
        }
        let size = mtu as u64;
        let payload = datagram_of(r).len() as u64;
        match (r.source, r.destination) {
            (Address::V4(s), Address::V4(d)) => {
                if !r.dont_fragment {
                    return Err(SendRefusal::Arguments);
                }
                let asked = r.options.len as u64;
                let header = 20 + 4 * asked.div_ceil(4);
                if (size < header) || (payload != size - header) {
                    return Err(SendRefusal::Arguments);
                }
                self.sendable4(r, u32::from_be_bytes(s), u32::from_be_bytes(d), size)
            }
            (Address::V6(s), Address::V6(d)) => {
                if (size < 40) || (send_payload_length6(r) != size - 40) {
                    return Err(SendRefusal::Arguments);
                }
                self.sendable6(r, u128::from_be_bytes(s), u128::from_be_bytes(d), size)
            }
            _ => Err(SendRefusal::Arguments),
        }
    }
}
