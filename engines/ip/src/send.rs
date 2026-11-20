//! Sending (`IpSpec.Sendable4`, `Sendable6`, `Emits4`, `Emits6`,
//! `NextHop`), the ICMP encoder step (`Transition.emitIcmp4`, `emitIcmp6`)
//! and Redirects (`IpSpec.Machine.redirect`).

use fictionet_codec::checksum;
use fictionet_codec::parse::{Bytewise, Span};
use fictionet_core::Stream;

use crate::buffer::Buffer;
use crate::config::LOOPBACK6;
use crate::engine::{
    Frame, IcmpOutgoing, Ip, Key, Output, Recent, Route, Send, Sent, frame_storage, id_lane,
    id_row, loopback4, multicast4, multicast6, outgoing_storage, output_storage, passed, push_over,
    route_on, route_tos,
};
use crate::options::{pad_options4, put_options4, sendable_options4, strict_route4};
use crate::send6::{jumbo_inserted, send_payload_length6, write_head6};
use crate::types::{END, Held};
use crate::wire::{byte_at, put16, put32, put128};
use fictionet_core::net::Address;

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

/// A datagram's headers, before they are written.
pub(crate) struct Head {
    pub(crate) source: Address,
    pub(crate) destination: Address,
    pub(crate) protocol: u8,
    pub(crate) tos: u8,
    pub(crate) hop_limit: u8,
    pub(crate) dont_fragment: bool,
    pub(crate) id: u16,
    /// How many draws of the identification stream `id` took (`fresh_id`):
    /// the stream moves on by that many once the datagram goes out.
    pub(crate) draws: u32,
    /// The IPv4 options as asked (at most 40 octets), before padding and
    /// the originating host's stamps.
    pub(crate) options: [u8; 40],
    pub(crate) options_len: usize,
    /// The IPv6 extension header written after the IPv6 header (none for
    /// IPv4).
    pub(crate) ext6: Ext6,
}

/// What `transmit_fragments` did with a datagram.
#[derive(Clone, Copy)]
pub(crate) enum Fragmented {
    /// The fragments are queued.
    Sent,
    /// The fragments do not fit now (no Identification free for the tuple,
    /// no room in the transmit queue, the storage budget or a table): the
    /// engine is unchanged and the datagram waits.
    Busy,
    /// The datagram has no next hop, RFC 791 3.2's procedure has no room
    /// for eight data octets after a header, or its plan has more fragments
    /// than the transmit queue has rows (`IpSpec.Plannable4` fails): the
    /// engine is unchanged and the datagram cannot go.
    Unplanned,
}

/// Draws of the identification stream before `fresh_id` searches upward
/// from the last one.
pub(crate) const ID_DRAWS: u32 = 8;

/// Keystream octets `fresh_id` may read: four a draw.
pub(crate) const ID_OCTETS: u64 = 4 * ID_DRAWS as u64;

/// Whether bit `id` of `taken` is set.
fn bit(taken: &[u64; 1024], id: u16) -> bool {
    (taken[(id >> 6) as usize] >> (id & 63) as u32) & 1 == 1
}

/// The result of `redraw`: the last value drawn, how many draws there were
/// in all, and whether that value is free.
struct Drawn {
    id: u16,
    draws: u32,
    free: bool,
}

/// Draws again after a first draw `first` that was in use, until a value is
/// free in `taken` or `ID_DRAWS` draws are made.
fn redraw(ids: &mut Stream, taken: &[u64; 1024], first: u16) -> Drawn {
    let mut draws = 1;
    let mut id = first;
    while draws < ID_DRAWS {
        id = ids.random_u32() as u16;
        draws += 1;
        if !bit(taken, id) {
            return Drawn {
                id,
                draws,
                free: true,
            };
        }
    }
    Drawn {
        id,
        draws,
        free: false,
    }
}

/// The first value after `id`, going round, that is free in `taken`; none
/// when all 65536 are taken.
fn first_free_after(taken: &[u64; 1024], id: u16) -> Option<u16> {
    let mut step: u32 = 1;
    while step < 65536 {
        let next = id.wrapping_add(step as u16);
        if !bit(taken, next) {
            return Some(next);
        }
        step += 1;
    }
    None
}

/// The first 40 octets of `bytes` and how many there are (at most 40).
fn options_of(bytes: &[u8]) -> ([u8; 40], usize) {
    let mut out = [0u8; 40];
    let len = if bytes.len() < 40 { bytes.len() } else { 40 };
    let mut k = 0;
    while k < len {
        out[k] = bytes[k];
        k += 1;
    }
    (out, len)
}

/// Whether a datagram of `head` header octets and `payload` data octets is
/// longer than `limit`, without adding the two: the payload of a request is
/// any range of the caller's buffer.
pub(crate) fn beyond(head: u64, payload: u64, limit: u64) -> bool {
    if payload > limit {
        true
    } else {
        head > limit - payload
    }
}

/// Whether the refusal of `r` (one upper-queue row with the request's
/// addresses, options and payload, `IpSpec.Output.storage`) would count more
/// than `u64::MAX` octets. No budget holds that refusal, and no send of it is
/// `Sendable4` or `Sendable6` (its options pass 40 octets or its payload
/// passes 2^32), so the spec admits nothing: the engine is busy, and counts
/// nothing that would overflow.
pub(crate) fn uncountable<B: AsRef<[u8]>>(r: &Send<B>) -> bool {
    let fixed = 1 + r.source.octets() + r.destination.octets();
    let payload = r.payload.len();
    if payload > u64::MAX - fixed {
        true
    } else {
        r.options.len() > u64::MAX - fixed - payload
    }
}

/// An ICMP message ready to go: its IP header fields, its data, its ICMP
/// header, the storage it frees from the queue, whether it spends the IPv6
/// error send credit, and whether it goes whole (else in IPv4 fragments).
type Encoded<B> = (Head, Held<B>, [u8; 8], u64, bool, bool);

/// The first sixteen octets of an IPv4 header without options (RFC 791
/// 3.1) as one number, its checksum zero: IHL 5, the type of service,
/// `total`, the Identification, DF as asked with MF and the offset zero,
/// the TTL, the protocol and `source`, most significant first.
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

/// The first sixteen octets of an IPv4 header without options, its
/// checksum zero (`fixed4_word`), written at once. One store, so the
/// checksum that reads them back right after does not wait on sixteen
/// small ones.
#[inline]
fn put_fixed4(out: &mut [u8; 72], h: &Head, total: u16, source: u32) {
    put128(out, 0, fixed4_word(h, total, source));
}

/// Writes the IPv4 header with its options and checksum (`IpSpec.Emits4`:
/// the options padded to IHL and stamped at `now`, `wireOptions4`) or the
/// IPv6 header (`IpSpec.Emits6`) for `body` octets after it, and returns its
/// length.
fn write_head(out: &mut [u8; 72], h: &Head, body: usize, now: u64) -> usize {
    match (h.source, h.destination) {
        (Address::V4(source), Address::V4(destination)) => {
            let end = put_options4(out, &h.options[..h.options_len], now, source);
            if end == 20 {
                put_fixed4(out, h, (end + body) as u16, source);
                put32(out, 16, destination);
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
            put32(out, 12, source);
            put32(out, 16, destination);
            let sum = checksum::internet(&out[..end]);
            put16(out, 10, sum);
            end
        }
        (Address::V6(source), Address::V6(destination)) => {
            write_head6(out, h, source, destination, body)
        }
        _ => 0,
    }
}

impl<B: Buffer, const Q: usize, const S: usize, const F: usize, const H: usize> Ip<B, Q, S, F, H> {
    /// A usable default gateway (`IpSpec.Usable`): the first not judged
    /// failed, or the first when all have failed.
    fn default_gateway(&self, ipv6: bool) -> Option<Address> {
        if self.config.gateway_count(ipv6) == 0 {
            return None;
        }
        match self.working_gateway(ipv6) {
            Some(g) => Some(g),
            None => Some(self.config.gateway(ipv6, 0)),
        }
    }

    /// The first default gateway of the family not judged failed.
    fn working_gateway(&self, ipv6: bool) -> Option<Address> {
        let n = self.config.gateway_count(ipv6);
        let mut i = 0;
        while i < n {
            let g = self.config.gateway(ipv6, i);
            if !self.failed_gateway(&g) {
                return Some(g);
            }
            i += 1;
        }
        None
    }

    /// Whether the destination goes straight to the link (`IpSpec.direct`):
    /// RFC 3927 2.6.2, RFC 1122 3.3.1.1 and RFC 4861 5.2.
    fn direct(&self, source: &Address, destination: &Address) -> bool {
        match (source, destination) {
            (Address::V4(s), Address::V4(d)) => {
                fictionet_core::routes::must_send_direct4(*s, *d)
                    | (*d == u32::MAX)
                    | multicast4(*d)
                    | self.config.connected4(*s, *d)
            }
            (_, Address::V6(d)) => multicast6(*d) | self.config.on_link_to6(*d),
            (Address::V6(_), Address::V4(d)) => {
                (*d == u32::MAX) | multicast4(*d) | self.config.broadcast_to4(*d)
            }
        }
    }

    /// The next hop for a datagram and the route cache entry it adds
    /// (`IpSpec.NextHop`), or none when no next hop exists.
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

    /// A directly reachable first hop (`IpSpec.reachable4`) for a Strict Source
    /// Route: a connected network or either link-local endpoint
    /// (RFC 791 3.1 and RFC 3927 2.6.2).
    fn reachable4(&self, source: u32, destination: u32) -> bool {
        fictionet_core::routes::must_send_direct4(source, destination)
            | self.config.connected4(source, destination)
    }

    /// Where the header of an IPv4 send with options `asked` ends, when they may
    /// be sent (`IpSpec.Sendable4`, RFC 791 3.1): at most 40 octets, valid
    /// (`SendOptions4`), and a strict route only to a directly reachable destination
    /// (RFC 1122 3.2.1.8(c)). The padded area is checked as asked: stamping
    /// it for the wire (`put_options4`) keeps every rule.
    fn header_end4(&self, asked: &[u8], source: u32, destination: u32) -> Option<usize> {
        if asked.len() > 40 {
            return None;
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

    /// `IpSpec.Sendable4` with EMTU_S `emtu`: the caller passes the path's
    /// (`emtu_s4`) for a send that goes out whole, 65535 for one that may go
    /// in fragments (`Sendable4` with the path's estimate at 65535,
    /// `Transition.sendFragments4`), and the probe size for a probe
    /// (`ProbeSendable`: `Sendable4` with the path's estimate at it).
    fn sendable4(&self, r: &Send<B>, source: u32, destination: u32, emtu: u64) -> bool {
        let local = self.config.local4(source) | (r.initializing & (source >> 24 == 0));
        let kind = byte_at(r.payload.bytes(), 0);
        let icmp_error = (r.protocol == 1)
            & ((kind == 3) | (kind == 4) | (kind == 5) | (kind == 11) | (kind == 12));
        // No TTL of zero (RFC 1122 3.2.1.7); without one the configured TTL
        // goes, never zero.
        let ttl_zero = r.hop_limit.unwrap_or(1) == 0;
        let addresses = local
            & self.config.valid_source4(source)
            & !icmp_error
            & (destination >> 24 != 0)
            & !loopback4(destination)
            & !ttl_zero;
        if !addresses {
            return false;
        }
        let end = match self.header_end4(r.options.bytes(), source, destination) {
            Some(end) => end,
            None => return false,
        };
        let payload = r.payload.len();
        let cap = if emtu < 65535 { emtu } else { 65535 };
        // RFC 1122 3.3.3: a datagram over 576 octets only with the receiver's
        // assurance.
        let assured = r.receiver_limit.unwrap_or(576) as u64;
        if beyond(end as u64, payload, cap)
            | (self.config.discover4 & beyond(end as u64, payload, assured))
        {
            return false;
        }
        // `IpSpec.Routable`.
        self.next_hop(&r.source, &r.destination, r.tos).is_some()
    }

    /// `IpSpec.Sendable6` with EMTU_S `emtu` (the request carries no IPv4
    /// options; the caller checks):
    /// the caller passes the path's (`emtu_s6`) for a send, the probe size
    /// for a probe (`ProbeSendable`).
    pub(crate) fn sendable6(
        &self,
        r: &Send<B>,
        source: u128,
        destination: u128,
        emtu: u64,
    ) -> bool {
        let first = byte_at(r.payload.bytes(), 0);
        // RFC 4291 2.5.2: the unspecified address is the source "of any
        // IPv6 packets sent by an initializing host before it has learned
        // its own address".
        let unspecified = r.initializing & (source == 0);
        if !(self.config.own6(source) | unspecified) {
            return false;
        }
        if multicast6(source) {
            return false;
        }
        if source == LOOPBACK6 {
            return false;
        }
        if destination == LOOPBACK6 {
            return false;
        }
        if (r.protocol == 58) & (first < 128) {
            return false;
        }
        if destination == 0 {
            return false;
        }
        if multicast6(destination) & ((destination >> 112) & 0xf == 0) {
            return false;
        }
        // RFC 2675 2-3: a payload over 65,535 octets goes with a Jumbo
        // option, inserted unless the request brings its own Hop-by-Hop
        // header, which must then name the payload's length.
        let length = send_payload_length6(r);
        if length >= 1 << 32 {
            return false;
        }
        if !crate::send6::supplied_jumbo_ok(r) {
            return false;
        }
        if 40 + length > emtu {
            return false;
        }
        // `IpSpec.Routable`.
        self.next_hop(&r.source, &r.destination, r.tos).is_some()
    }

    /// Whether `id` is in use for the tuple: `recent` keeps it for the same
    /// addresses and protocol and its lifetime is not over (`IpSpec.FreshId`).
    fn id_taken(&self, source: u32, destination: u32, protocol: u8, id: u16) -> bool {
        let life = self.config.mdl();
        let mut k = 0;
        while k < self.recent.len() {
            if let Some(e) = self.recent.get(k) {
                if let Key::V4 {
                    source: s,
                    destination: d,
                    protocol: p,
                    id: i,
                } = e.key
                {
                    if (s == source) & (d == destination) & (p == protocol) & (i == id) {
                        if !passed(e.at, life, self.now) {
                            return true;
                        }
                    }
                }
            }
            k += 1;
        }
        false
    }

    /// Whether `id` is free for the tuple (`!id_taken`). A value whose
    /// bucket's newest stamp (`id_stamps`) is not among the rows the history
    /// holds is held by no row, so it is free for every tuple, in one look;
    /// only a value in a bucket some row may hold needs the scan.
    fn id_free(&self, source: u32, destination: u32, protocol: u8, id: u16) -> bool {
        if H > 0 {
            let held = self.recent.len();
            let row = id_row::<H>(id);
            let lane = id_lane::<H>(id);
            let back = self
                .id_stamps
                .next
                .wrapping_sub(self.id_stamps.last[row][lane]) as usize;
            if (held < 65536) & ((back == 0) | (back > held)) {
                return true;
            }
        }
        !self.id_taken(source, destination, protocol, id)
    }

    /// The identifications in use for the tuple, one bit each.
    fn taken_ids(&self, source: u32, destination: u32, protocol: u8) -> [u64; 1024] {
        let life = self.config.mdl();
        let mut taken = [0u64; 1024];
        let mut k = 0;
        while k < self.recent.len() {
            if let Some(e) = self.recent.get(k) {
                if let Key::V4 {
                    source: s,
                    destination: d,
                    protocol: p,
                    id: i,
                } = e.key
                {
                    if (s == source) & (d == destination) & (p == protocol) {
                        if !passed(e.at, life, self.now) {
                            let word = (i >> 6) as usize;
                            taken[word] |= 1u64 << (i & 63) as u32;
                        }
                    }
                }
            }
            k += 1;
        }
        taken
    }

    /// An identification for a non-atomic IPv4 datagram not in use for its
    /// addresses and protocol (`IpSpec.FreshId`, RFC 6864 4.3), drawn from
    /// the identification stream so that it is unpredictable (RFC 7739 5),
    /// with the number of draws it took. Draws a value; when it is in use,
    /// draws again, up to `ID_DRAWS` draws, then takes the first value after
    /// the last draw not in use. None only when all 65536 are in use for the
    /// tuple, or when the stream cannot give `ID_DRAWS` more draws (its end,
    /// 2^70 octets in: a run limit, past which the send is refused). The
    /// stream itself moves on only when the datagram goes out (`skip_ids`),
    /// so a refused send changes nothing.
    fn fresh_id(&self, source: u32, destination: u32, protocol: u8) -> Option<(u16, u32)> {
        if !self.ids.can_draw(ID_OCTETS) {
            return None;
        }
        let mut ids = self.ids.clone();
        let first = ids.random_u32() as u16;
        if self.id_free(source, destination, protocol, first) {
            return Some((first, 1));
        }
        let taken = self.taken_ids(source, destination, protocol);
        let drawn = redraw(&mut ids, &taken, first);
        if drawn.free {
            return Some((drawn.id, drawn.draws));
        }
        match first_free_after(&taken, drawn.id) {
            Some(id) => Some((id, drawn.draws)),
            None => None,
        }
    }

    /// Moves the identification stream on by `draws` draws: the ones
    /// `fresh_id` took for a datagram that went out.
    pub(crate) fn skip_ids(&mut self, draws: u32) {
        let mut k = 0;
        while k < draws {
            let _ = self.ids.random_u32();
            k += 1;
        }
    }

    /// Whether the identification history has no free row. It holds
    /// `min(H, 65536)` rows (the spec's `recentRows`). Apart from that,
    /// a non-atomic send that fits gets an identification unless all 65536
    /// are in use for its tuple (`fresh_id`).
    pub(crate) fn recent_full(&self) -> bool {
        let held = self.recent.len();
        (held >= H) | (held >= 65536)
    }

    /// The headers of the datagram a request `r` sends with identification
    /// `id`, drawn in `draws` draws (`IpSpec.Emits4`, `Emits6`): TOS and
    /// protocol as asked, the request's hop limit, else the configured TTL
    /// (IPv4) or hop limit (IPv6), and the options as asked. An IPv6 packet is
    /// never fragmented on the way, so it counts as Don't Fragment.
    pub(crate) fn head_of(&self, r: &Send<B>, id: u16, draws: u32) -> Head {
        let ipv6 = r.destination.is_v6();
        let options = options_of(r.options.bytes());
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
            draws,
            options: options.0,
            options_len: options.1,
            ext6: Ext6::None,
        }
    }

    /// A send from the transport (`Message.send`): out whole when it may,
    /// in fragments when it is too large, refused when it can go neither way.
    pub(crate) fn send(&mut self, r: Send<B>) -> bool {
        if uncountable(&r) {
            return false;
        }
        match (r.source, r.destination) {
            (Address::V4(s), Address::V4(d)) => {
                if self.sendable4(&r, s, d, self.emtu_s4(s, d, r.tos)) {
                    // An atomic datagram's identification means nothing and
                    // may be any value (RFC 6864 4.1): zero, which says
                    // nothing about the stream non-atomic ones come from.
                    let drawn = if r.dont_fragment {
                        (0, 0)
                    } else {
                        match self.fresh_id(s, d, r.protocol) {
                            Some(drawn) => drawn,
                            None => return false,
                        }
                    };
                    let head = self.head_of(&r, drawn.0, drawn.1);
                    return self.transmit(head, r.payload, None, 0);
                }
                // `Transition.sendFragments4`: Don't Fragment clear, too
                // large for EMTU_S whole. A send the host can fragment is
                // never refused (`IpSpec.Fragmentable4`): when its fragments
                // do not fit now, it waits. One it cannot is refused
                // (`Transition.refuse`).
                if !r.dont_fragment & self.sendable4(&r, s, d, 65535) {
                    let head = self.head_of(&r, 0, 0);
                    match self.transmit_fragments(head, r.payload.clone(), None, 0) {
                        Fragmented::Sent => return true,
                        Fragmented::Busy => return false,
                        Fragmented::Unplanned => {}
                    }
                }
            }
            (Address::V6(s), Address::V6(d)) => return self.send6(r, s, d),
            _ => {}
        }
        self.emit(Output::Refused(r))
    }

    /// Writes the headers for `body` and queues the frame for its next hop,
    /// remembering the packet and, for a non-atomic IPv4 datagram, its
    /// identification. `icmp` is the ICMP header written after the IP header.
    /// `freed` is the storage the caller releases in the same step when this
    /// returns true (the ICMP message the frame replaces): it is released
    /// here, before the charge is added, and room is checked for the
    /// successor state. Changes nothing and refuses when there is no next hop
    /// or no room.
    pub(crate) fn transmit(
        &mut self,
        head: Head,
        body: Held<B>,
        icmp: Option<[u8; 8]>,
        freed: u64,
    ) -> bool {
        let hop = match self.next_hop(&head.source, &head.destination, head.tos) {
            Some(hop) => hop,
            None => return false,
        };
        let ipv6 = head.destination.is_v6();
        let frame = frame_of(hop.next, &head, body, icmp, self.now);
        let key = taken_key(&head);
        // `IpSpec.Machine.record`: with discovery on for the family, the
        // prefix of the packet a quote can cover, the oldest entry going
        // when the history is full.
        let history = if ipv6 {
            self.config.discover6
        } else {
            self.config.discover4
        };
        // What the history keeps is charged from the lengths; the prefix is
        // made only once every check has passed.
        let kept = if history {
            kept_charge(&frame, ipv6)
        } else {
            0
        };
        let evicted = if history & (self.sent.len() >= H) {
            self.oldest_sent_charge()
        } else {
            0
        };
        let charge = 1 + frame_storage(&frame) + kept + route_charge(&hop.added) + key_charge(&key);
        let released = evicted + freed;
        if !self.room_for(charge, released, 1, key.is_some(), hop.added.is_some()) {
            return false;
        }
        self.add_route(hop.added);
        self.take_id(key, head.draws);
        if history {
            self.keep_sent(&frame, ipv6);
        }
        let _ = self.transmitted.push(frame);
        self.account(released, charge);
        true
    }

    /// Whether a send that queues `frames` frames, adds `charge` and
    /// releases `released` fits (`IpSpec.Machine.Fits` of its successor):
    /// the storage budget, the transmit queue, the identification history
    /// when it takes an Identification, and the route cache when it adds a
    /// route.
    pub(crate) fn room_for(
        &self,
        charge: u64,
        released: u64,
        frames: u64,
        takes_id: bool,
        adds_route: bool,
    ) -> bool {
        if !self.fits_after(charge, released) {
            return false;
        }
        if frames > (Q - self.transmitted.len()) as u64 {
            return false;
        }
        if takes_id & self.recent_full() {
            return false;
        }
        !(adds_route & self.routes.is_full())
    }

    /// Adds the route a next hop chose, if any (`room_for` checked the room).
    pub(crate) fn add_route(&mut self, added: Option<Route>) {
        if let Some(r) = added {
            let _ = self.routes.push(r);
        }
    }

    /// Takes the Identification `key`, if any, for one MDL from now
    /// (`IpSpec.remember`), and moves the identification stream on by the
    /// `draws` draws `fresh_id` took for it.
    pub(crate) fn take_id(&mut self, key: Option<Key>, draws: u32) {
        if let Some(k) = key {
            if self
                .recent
                .push_back(Recent {
                    key: k,
                    at: self.now,
                })
                .is_ok()
            {
                self.stamp_id(&k);
            }
            self.skip_ids(draws);
        }
    }

    /// Keeps the prefix of `frame` a quote can cover in the sent history,
    /// the oldest entry going when it is full (`IpSpec.Machine.record`).
    pub(crate) fn keep_sent(&mut self, frame: &Frame<B>, ipv6: bool) {
        let p = sent_prefix(frame, ipv6, self.now);
        let _ = push_over(&mut self.sent, p);
    }

    /// The storage after a send: `released` octets go and `charge` come
    /// (`room_for` checked that the result is within the budget).
    pub(crate) fn account(&mut self, released: u64, charge: u64) {
        self.release_storage(released);
        self.storage += charge;
    }

    /// The storage of the oldest sent packet kept.
    fn oldest_sent_charge(&self) -> u64 {
        match self.sent.get(0) {
            Some(p) => sent_storage(p),
            None => 0,
        }
    }

    /// Encodes the oldest waiting ICMP message and queues it for the link
    /// (`Transition.emitIcmp4`, `emitIcmp6`). Returns whether it went; when
    /// it did not, nothing changed.
    pub fn emit_icmp(&mut self) -> bool {
        match self.first_routable() {
            Some(true) => {}
            // `Transition.emitIcmpNoRoute`: the message goes back up refused.
            Some(false) => return self.refuse_first(),
            None => return false,
        }
        // `Transition.emitIcmpTooLarge`: an IPv4 message too large to go
        // whole and not marked to go in fragments goes back up refused.
        if self.first_too_large() {
            return self.refuse_first();
        }
        let encoded = match self.encode_first() {
            Some(encoded) => encoded,
            None => return false,
        };
        let head = encoded.0;
        let data = encoded.1;
        let header = encoded.2;
        let charge = encoded.3;
        let error6 = encoded.4;
        let whole = encoded.5;
        let ipv6 = head.destination.is_v6();
        let sent = if whole {
            self.transmit(head, data, Some(header), charge)
        } else if ipv6 {
            // `Transition.emitIcmp6Fragments`.
            self.transmit_fragments6(head, data, Some(header), charge)
        } else {
            // `Transition.emitIcmp4Fragments`. A message RFC 791 3.2's plan
            // cannot cut within the transmit queue never goes, so it goes
            // back up refused (`Transition.emitIcmpTooMany`); the route was
            // checked above.
            match self.transmit_fragments(head, data, Some(header), charge) {
                Fragmented::Sent => true,
                Fragmented::Busy => false,
                Fragmented::Unplanned => return self.refuse_first(),
            }
        };
        if !sent {
            return false;
        }
        // The transmit helpers released the message's storage (`freed`).
        let _ = self.icmp.pop_front();
        if error6 {
            self.error_send_credit -= 1000;
        }
        true
    }

    /// Whether the oldest waiting message has a next hop (`IpSpec.IcmpRoute`:
    /// a route, and for IPv4 a destination other than {0, ..} and loopback);
    /// none when nothing waits.
    fn first_routable(&self) -> Option<bool> {
        match self.icmp.get(0) {
            Some(o) => Some(self.icmp_routable(o)),
            None => None,
        }
    }

    fn icmp_routable(&self, o: &IcmpOutgoing<B>) -> bool {
        if let (Address::V4(s), Address::V4(d)) = (o.source, o.destination) {
            if (d >> 24 == 0) | loopback4(d) {
                return false;
            }
            // RFC 791 3.1: the first hop of a Strict Source Route is
            // directly reachable.
            let (wanted, len) = options_of(o.options.bytes());
            let mut area = [0u8; 72];
            let mut k = 0;
            while k < len {
                area[20 + k] = wanted[k];
                k += 1;
            }
            if strict_route4(&area[..], 20 + len) & !self.reachable4(s, d) {
                return false;
            }
        }
        self.next_hop(&o.source, &o.destination, o.tos).is_some()
    }

    /// Whether the oldest waiting message is an IPv4 one that does not fit
    /// EMTU_S whole and is not marked to go in fragments
    /// (`Transition.emitIcmpTooLarge`); false when nothing waits.
    fn first_too_large(&self) -> bool {
        match self.icmp.get(0) {
            Some(o) => {
                if o.fragment {
                    false
                } else {
                    !self.goes_whole(o, 8 + o.message.data.len())
                }
            }
            None => false,
        }
    }

    /// The request a waiting message with no route stands for
    /// (`IpSpec.IcmpOutgoing.request`), carrying the message's data.
    fn first_request(&self) -> Option<Send<B>> {
        match self.icmp.get(0) {
            Some(o) => Some(request_of(o)),
            None => None,
        }
    }

    /// The storage of the oldest waiting message.
    fn first_charge(&self) -> u64 {
        match self.icmp.get(0) {
            Some(o) => 1 + outgoing_storage(o),
            None => 0,
        }
    }

    /// Takes the oldest waiting message out and hands it up refused.
    fn refuse_first(&mut self) -> bool {
        // A full upper queue refuses before the request is built: building
        // it checksums and copies the whole message.
        if self.received.len() >= Q {
            return false;
        }
        let request = match self.first_request() {
            Some(request) => request,
            None => return false,
        };
        let freed = self.first_charge();
        let refused = Output::Refused(request);
        let charge = 1 + output_storage(&refused);
        // The successor holds the refusal in place of the message.
        if !self.fits_after(charge, freed) {
            return false;
        }
        let _ = self.icmp.pop_front();
        self.release_storage(freed);
        let _ = self.hand_up(refused);
        self.storage += charge;
        true
    }

    /// `encode_icmp` of the oldest waiting message.
    fn encode_first(&self) -> Option<Encoded<B>> {
        match self.icmp.get(0) {
            Some(o) => self.encode_icmp(o),
            None => None,
        }
    }

    /// The headers and data of the waiting message `o` as one packet, its
    /// storage, and whether it spends the IPv6 error send credit; none when
    /// it does not go out as one packet now.
    /// Whether the IPv4 message `o` of `size` ICMP octets fits EMTU_S whole
    /// with its padded options (`Transition.emitIcmp4`); IPv6 messages are
    /// checked where they are encoded.
    fn goes_whole(&self, o: &IcmpOutgoing<B>, size: u64) -> bool {
        match (o.source, o.destination) {
            (Address::V4(s), Address::V4(d)) => {
                let words = o.options.len().div_ceil(4);
                20 + 4 * words + size <= self.emtu_s4(s, d, o.tos)
            }
            _ => true,
        }
    }

    fn encode_icmp(&self, o: &IcmpOutgoing<B>) -> Option<Encoded<B>> {
        let size = 8 + o.message.data.len();
        let ipv6 = o.destination.is_v6();
        // RFC 4443 2.1: the ICMPv6 error messages are the types 0 to 127
        // (`IpSpec.IcmpOutgoing.error6`).
        let error6 = ipv6 & (o.message.kind < 128);
        let whole = if ipv6 {
            self.goes_whole6(o, size)
        } else {
            self.goes_whole(o, size)
        };
        let drawn = match (o.source, o.destination) {
            (Address::V4(s), Address::V4(d)) => {
                // `IpSpec.IcmpRoute`: never to {0, ..} or loopback.
                if (d >> 24 == 0) | loopback4(d) {
                    return None;
                }
                // Too large to go whole: in fragments only when marked so.
                if !whole & !o.fragment {
                    return None;
                }
                // Fragments draw their own Identification
                // (`transmit_fragments`).
                if !whole {
                    (0, 0)
                } else {
                    match self.fresh_id(s, d, 1) {
                        Some(drawn) => drawn,
                        None => return None,
                    }
                }
            }
            (Address::V6(_), Address::V6(_)) => {
                // Too large to go whole: in fragments only when marked so
                // and within the 65,535 octets a Fragment header can carry
                // (`emitIcmp6Fragments`, `Fragments6`).
                if !whole & (!o.fragment | (size > 65535)) {
                    return None;
                }
                if error6 & (self.error_send_credit < 1000) {
                    return None;
                }
                (0, 0)
            }
            _ => return None,
        };
        let id = drawn.0;
        let draws = drawn.1;
        let header = icmp_header(o);
        let wanted = options_of(o.options.bytes());
        let head = Head {
            source: o.source,
            destination: o.destination,
            protocol: if ipv6 { 58 } else { 1 },
            tos: o.tos,
            hop_limit: o.hop_limit,
            dont_fragment: ipv6,
            id,
            draws,
            options: wanted.0,
            options_len: wanted.1,
            ext6: if ipv6 & (size > 65535) {
                Ext6::Jumbo
            } else {
                Ext6::None
            },
        };
        Some((
            head,
            o.message.data.clone(),
            header,
            1 + outgoing_storage(o),
            error6,
            whole,
        ))
    }

    /// RFC 1122 3.2.2.2 and RFC 4861 8.3: a valid Redirect moves the routes
    /// through `sender` for `destination` to `gateway` (`IpSpec.RedirectValid`,
    /// `IpSpec.Machine.redirect`). An invalid one is silently discarded.
    pub(crate) fn redirect(
        &mut self,
        sender: Address,
        destination: Address,
        tos: Option<u8>,
        gateway: Address,
    ) -> bool {
        self.redirect_freeing(sender, destination, tos, gateway, END)
    }

    /// `redirect`, the reassembly in row `release` (if any) going first.
    /// Returns whether the result fit; when it did not, nothing changed.
    pub(crate) fn redirect_freeing(
        &mut self,
        sender: Address,
        destination: Address,
        tos: Option<u8>,
        gateway: Address,
        release: usize,
    ) -> bool {
        // RFC 792: the Gateway Internet Address is an IPv4 address; RFC 4861
        // 4.5: the Target Address is an IPv6 address. A gateway of the other
        // family names no next hop for the destination. Tested first, so the
        // notices counted below name a gateway as long as the one each named
        // route has, and their octets stay within the storage of the routes.
        if gateway.is_v6() != destination.is_v6() {
            self.free_slot(release);
            return true;
        }
        let (named, changes, octets) = self.redirected_routes(&sender, &destination, tos, &gateway);
        if named == 0 {
            self.free_slot(release);
            return true;
        }
        if !self.config.redirect_on_net(&sender, &gateway) {
            self.free_slot(release);
            return true;
        }
        if changes as usize > Q - self.received.len() {
            return false;
        }
        // The Redirect also drops the sender's failed mark
        // (`IpSpec.Machine.redirect`), and the storage it frees pays for the
        // notices first. A gateway is marked at most once.
        let mark = if self.marks(&sender) == 0 {
            0
        } else {
            1 + sender.octets()
        };
        let added = if octets > mark { octets - mark } else { 0 };
        if !self.fits_after(added, self.slot_charge(release)) {
            return false;
        }
        self.free_slot(release);
        // The mark goes before the moves charge their notices, so the
        // storage never passes `state_budget` on the way (it is the end
        // state the check above bounds).
        self.unfail(&sender);
        let mut i = 0;
        while i < self.routes.len() {
            let (present, r) = self.route_at(i);
            if present & redirected(&r, &sender, &destination, tos) & !r.gateway.same(&gateway) {
                self.move_route(i, r, gateway);
            }
            i += 1;
        }
        true
    }

    /// The routes a Redirect names, how many of them change gateway, and the
    /// octets of their change notices.
    fn redirected_routes(
        &self,
        sender: &Address,
        destination: &Address,
        tos: Option<u8>,
        gateway: &Address,
    ) -> (u64, u64, u64) {
        let mut named = 0u64;
        let mut changes = 0u64;
        let mut octets = 0u64;
        let mut i = 0;
        while i < self.routes.len() {
            let (present, r) = self.route_at(i);
            if present & redirected(&r, sender, destination, tos) {
                named += 1;
                if !r.gateway.same(gateway) {
                    changes += 1;
                    octets += 1 + r.destination.octets() + gateway.octets();
                }
            }
            i += 1;
        }
        (named, changes, octets)
    }
}

/// A route the Redirect names (`IpSpec.Route.redirected`).
fn redirected(r: &Route, sender: &Address, destination: &Address, tos: Option<u8>) -> bool {
    if !r.gateway.same(sender) {
        return false;
    }
    match tos {
        Some(t) => route_on(r, destination, t),
        None => r.destination.same(destination),
    }
}

/// The 8-octet ICMP header of `o` (`IpSpec.IcmpEncoded`): its type and code,
/// the Internet checksum of the whole message (behind the IPv6
/// pseudo-header, RFC 4443 2.3), and its second word.
fn icmp_header<B: AsRef<[u8]>>(o: &IcmpOutgoing<B>) -> [u8; 8] {
    let size = 8 + o.message.data.len();
    let mut header = [0u8; 8];
    header[0] = o.message.kind;
    header[1] = o.message.code;
    header[4] = (o.message.rest >> 24) as u8;
    header[5] = (o.message.rest >> 16) as u8;
    header[6] = (o.message.rest >> 8) as u8;
    header[7] = o.message.rest as u8;
    let mut sum = checksum::Internet::new();
    if let (Address::V6(s), Address::V6(d)) = (o.source, o.destination) {
        let mut pseudo = [0u8; 72];
        put128(&mut pseudo, 0, s);
        put128(&mut pseudo, 16, d);
        put32(&mut pseudo, 32, size as u32);
        pseudo[39] = 58;
        sum.run(&pseudo[..40]);
    }
    sum.run(&header);
    sum.run(o.message.data.bytes());
    let value = sum.value();
    header[2] = (value >> 8) as u8;
    header[3] = value as u8;
    header
}

/// The send an outgoing ICMP message is (`IpSpec.IcmpOutgoing.request`), with
/// the encoded message, its header and its data, as the payload: the octets
/// the engine would have sent (`Transition.emitIcmpNoRoute`).
fn request_of<B: Buffer>(o: &IcmpOutgoing<B>) -> Send<B> {
    let ipv6 = o.destination.is_v6();
    let header = icmp_header(o);
    let data = o.message.data.bytes();
    let size = 8 + data.len();
    let mut draft = B::draft(size);
    B::write(&mut draft, 0, &header);
    B::write(&mut draft, 8, data);
    let payload = Held {
        buf: B::seal(draft),
        span: Span {
            start: 0,
            end: size,
        },
    };
    Send {
        source: o.source,
        destination: o.destination,
        protocol: if ipv6 { 58 } else { 1 },
        tos: o.tos,
        hop_limit: Some(o.hop_limit),
        dont_fragment: false,
        options: o.options.clone(),
        payload,
        receiver_limit: Some(65535),
        initializing: false,
    }
}

/// What the sent history keeps of `frame` (`IpSpec.Machine.record`): the
/// octets a quote can cover, 548 for IPv4 and 1232 for IPv6. The kept octets
/// are the frame's own buffer only when that buffer holds nothing more;
/// otherwise they are copied into a buffer of their own, so what the history
/// keeps alive is exactly what it is charged for.
pub(crate) fn sent_prefix<B: Buffer>(frame: &Frame<B>, ipv6: bool, at: u64) -> Sent<B> {
    let room = if ipv6 { 1232usize } else { 548 };
    let head_len = frame.head_len as usize;
    let body_room = if room > head_len { room - head_len } else { 0 };
    let start = frame.body.span.start;
    let end = frame.body.span.end;
    let length = if end > start { end - start } else { 0 };
    let kept = if length < body_room {
        length
    } else {
        body_room
    };
    let backing = frame.body.buf.as_ref();
    let body = if backing.len() == kept {
        Held {
            buf: frame.body.buf.clone(),
            span: Span {
                start,
                end: start + kept,
            },
        }
    } else {
        let mut draft = B::draft(kept);
        B::write(&mut draft, 0, &backing[start..start + kept]);
        Held {
            buf: B::seal(draft),
            span: Span {
                start: 0,
                end: kept,
            },
        }
    };
    Sent {
        ipv6,
        head: frame.head,
        head_len: frame.head_len,
        body,
        at,
    }
}

/// The storage of a kept sent packet: its record and its octets.
pub(crate) fn sent_storage<B: AsRef<[u8]>>(p: &Sent<B>) -> u64 {
    1 + p.head_len as u64 + p.body.len()
}

impl<B: Buffer, const Q: usize, const S: usize, const F: usize, const H: usize> Ip<B, Q, S, F, H> {
    /// A Path MTU probe of size `mtu` (`Message.probe`; RFC 1191 3, RFC
    /// 8201 4). When it may go (`IpSpec.ProbeSendable`) it is sent whole,
    /// as a send is (`Transition.probe4`, `probe6`), and the path's entry
    /// records the probe and goes last (`IpSpec.probeEntry`,
    /// `Machine.putPath`); when its result does not fit, nothing changes.
    /// When it may not go, it goes back up refused (`Transition.probeRefused`).
    /// A request whose refusal would count past `u64::MAX` is not taken (as
    /// in `send`, `uncountable`): no probe of it is sendable and no budget
    /// holds its refusal.
    pub(crate) fn probe(&mut self, request: Send<B>, mtu: u32) -> bool {
        if uncountable(&request) {
            return false;
        }
        let at = self.path_index(&request.source, &request.destination, request.tos);
        if self.probe_sendable(&request, mtu, at) {
            let mut head = self.head_of(&request, 0, 0);
            if request.destination.is_v6() & jumbo_inserted(&request) {
                head.ext6 = Ext6::Jumbo;
            }
            if !self.transmit(head, request.payload, None, 0) {
                return false;
            }
            self.probe_path(at, mtu);
            return true;
        }
        self.emit(Output::Refused(request))
    }

    /// `IpSpec.ProbeSendable` for a probe of size `mtu`, `at` the row of the
    /// path's entry (`H` when it has none): probes are allowed on the path
    /// (`ProbeAllowed`), the size is at most the first-hop MTU and above the
    /// path's estimate, and the request is sendable with that size as the
    /// estimate and makes a packet of exactly that size. An IPv4 probe sets
    /// Don't Fragment (RFC 1191 3), so it is atomic and carries ID 0 (RFC
    /// 6864 4.1).
    fn probe_sendable(&self, r: &Send<B>, mtu: u32, at: usize) -> bool {
        let ipv6 = r.destination.is_v6();
        let first = if ipv6 {
            self.config.mtu6
        } else {
            self.config.mtu4
        };
        if mtu > first {
            return false;
        }
        let estimate = match self.paths.get(at) {
            Some(e) => e.mtu,
            None => first,
        };
        if estimate >= mtu {
            return false;
        }
        if !self.probe_allowed(&r.source, &r.destination, r.tos, false) {
            return false;
        }
        let size = mtu as u64;
        match (r.source, r.destination) {
            (Address::V4(s), Address::V4(d)) => {
                let asked = r.options.bytes().len();
                if !r.dont_fragment | (asked > 40) {
                    return false;
                }
                let header = 20 + 4 * (asked as u64).div_ceil(4);
                if (size < header) || (r.payload.len() != size - header) {
                    return false;
                }
                self.sendable4(r, s, d, size)
            }
            (Address::V6(s), Address::V6(d)) => {
                // The packet on the wire is the probe's size, with the Jumbo
                // header the send inserts counted (RFC 2675 2-3).
                if !r.options.is_empty() {
                    return false;
                }
                if (size < 40) || (send_payload_length6(r) != size - 40) {
                    return false;
                }
                self.sendable6(r, s, d, size)
            }
            _ => false,
        }
    }

    /// The path entry in row `at` after a probe of size `mtu` went out
    /// (`IpSpec.probeEntry`): its last probe now, its probe size `mtu`; it
    /// goes last (`Machine.putPath`). The row count and the storage are
    /// unchanged.
    fn probe_path(&mut self, at: usize, mtu: u32) {
        let mut entry = match self.paths.get(at) {
            Some(e) => *e,
            None => return,
        };
        entry.last_probe = Some(self.now);
        entry.probe_mtu = Some(mtu);
        let _ = self.paths.remove(at);
        let _ = self.paths.push(entry);
    }
}

/// The options a later fragment carries (RFC 791 3.2; `IpSpec.Fragments4`):
/// those of the first fragment's header `first` (ending at `end`) whose
/// copied flag is set, in order, without padding.
fn copied_options(first: &[u8; 72], end: usize) -> ([u8; 40], usize) {
    let mut out = [0u8; 40];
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
                        out[n] = first[k];
                        n += 1;
                    }
                    k += 1;
                }
            }
            at = stop;
        }
    }
    (out, n)
}

/// The octets of data a packet of `header` octets of header holds within
/// `emtu`.
fn room_after(emtu: u64, header: usize) -> u64 {
    if emtu > header as u64 {
        emtu - header as u64
    } else {
        0
    }
}

/// The most data a fragment that is not the last, of `header` octets of
/// header, carries within `emtu`: a multiple of eight (RFC 791 3.2).
fn fragment_room(emtu: u64, header: usize) -> u64 {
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

/// The fragments of `length` octets of data as RFC 791 3.2's procedure cuts
/// them: when the whole fits after the first header (`whole` octets of
/// room), one; otherwise the first carries `first` octets (its room cut to
/// a multiple of eight), and each remainder goes whole when it fits after a
/// later header (`last` octets of room), else gives up `later` octets (that
/// room cut to a multiple of eight).
#[derive(Clone, Copy)]
struct Plan {
    length: u64,
    first: u64,
    later: u64,
    /// How many fragments the plan makes.
    count: u64,
}

impl Plan {
    /// The plan for `length` octets with `whole` octets of room after the
    /// first header and `last` after a later one. `later` is not zero when
    /// the data does not fit whole.
    fn new(length: u64, whole: u64, first: u64, later: u64, last: u64) -> Plan {
        let count = if length <= whole {
            1
        } else {
            let rest = length - first;
            let over = if rest > last { rest - last } else { 0 };
            2 + over.div_ceil(later)
        };
        Plan {
            length,
            first,
            later,
            count,
        }
    }

    /// Where fragment `k` starts in the data.
    fn start(&self, k: u64) -> u64 {
        if k == 0 {
            0
        } else {
            self.first + (k - 1) * self.later
        }
    }

    /// Where fragment `k` ends in the data: the last ends with it.
    fn end(&self, k: u64) -> u64 {
        if k + 1 >= self.count {
            return self.length;
        }
        let size = if k == 0 { self.first } else { self.later };
        self.start(k) + size
    }
}

impl<B: Buffer, const Q: usize, const S: usize, const F: usize, const H: usize> Ip<B, Q, S, F, H> {
    /// Frame `k` of `plan` for the datagram whose first header is `first`
    /// (ending at `first_end`), later headers `later` (ending at
    /// `later_end`), the eight octets `icmp` (if any) leading its data, then
    /// `body`.
    #[allow(clippy::too_many_arguments)]
    fn fragment_frame(
        &self,
        next: Address,
        first: &[u8; 72],
        first_end: usize,
        later: &[u8; 72],
        later_end: usize,
        icmp: Option<[u8; 8]>,
        body: &Held<B>,
        plan: Plan,
        k: u64,
    ) -> Frame<B> {
        let start = plan.start(k);
        let end = plan.end(k);
        let more = k + 1 < plan.count;
        let mut head = if k == 0 { *first } else { *later };
        let header = if k == 0 { first_end } else { later_end };
        place_fragment(&mut head, header, end - start, more, start);
        let lead = match icmp {
            Some(_) => 8u64,
            None => 0,
        };
        let mut head_len = header;
        if let Some(bytes) = icmp {
            // The ICMP header is the first eight octets of the data, in the
            // first fragment (every fragment carries at least eight).
            if k == 0 {
                let mut i = 0;
                while i < 8 {
                    head[header + i] = bytes[i];
                    i += 1;
                }
                head_len = header + 8;
            }
        }
        let from = if start > lead { start - lead } else { 0 };
        let to = if end > lead { end - lead } else { 0 };
        Frame {
            next_hop: next,
            head,
            head_len: head_len as u8,
            body: Held {
                buf: body.buf.clone(),
                span: Span {
                    start: body.span.start + from as usize,
                    end: body.span.start + to as usize,
                },
            },
        }
    }

    /// `Transition.sendFragments4`, `emitIcmp4Fragments` (RFC 791 3.2;
    /// RFC 1122 3.3.3; RFC 6864 4.3): the datagram of `head`, the eight
    /// octets `icmp` (if any) and `body` goes out in fragments within EMTU_S,
    /// each but the last carrying a multiple of eight data octets, the first
    /// with every option and later ones with the copied ones, under one
    /// fresh Identification held for one MDL. Every fragment is kept in the
    /// sent history as one packet. `freed` is the storage the caller
    /// releases in the same step. Changes nothing when it does not send them:
    /// `Unplanned` when there is no next hop, no plan within EMTU_S or more
    /// fragments than the transmit queue has rows, else
    /// `Busy` (no data, no Identification free, no room).
    fn transmit_fragments(
        &mut self,
        head: Head,
        body: Held<B>,
        icmp: Option<[u8; 8]>,
        freed: u64,
    ) -> Fragmented {
        let (source, destination) = match (head.source, head.destination) {
            (Address::V4(s), Address::V4(d)) => (s, d),
            _ => return Fragmented::Unplanned,
        };
        let hop = match self.next_hop(&head.source, &head.destination, head.tos) {
            Some(hop) => hop,
            None => return Fragmented::Unplanned,
        };
        // The ICMP header, if any, is the first eight octets of the data.
        let lead: u64 = if icmp.is_some() { 8 } else { 0 };
        let length = lead + body.len();
        // The headers are written with Identification zero; the one drawn
        // goes in once the plan is known to have room.
        let fragmented = Head {
            source: head.source,
            destination: head.destination,
            protocol: head.protocol,
            tos: head.tos,
            hop_limit: head.hop_limit,
            dont_fragment: false,
            id: 0,
            draws: 0,
            options: head.options,
            options_len: head.options_len,
            ext6: Ext6::None,
        };
        let mut first = [0u8; 72];
        let first_end = write_head(&mut first, &fragmented, 0, self.now);
        let copied = copied_options(&first, first_end);
        let later_head = Head {
            source: head.source,
            destination: head.destination,
            protocol: head.protocol,
            tos: head.tos,
            hop_limit: head.hop_limit,
            dont_fragment: false,
            id: 0,
            draws: 0,
            options: copied.0,
            options_len: copied.1,
            ext6: Ext6::None,
        };
        let mut later = [0u8; 72];
        let later_end = write_head(&mut later, &later_head, 0, self.now);
        let emtu = self.emtu_s4(source, destination, head.tos);
        let first_room = fragment_room(emtu, first_end);
        let later_room = fragment_room(emtu, later_end);
        // The first fragment holds the ICMP header; every one holds data.
        if (first_room < 8) | (later_room < 8) {
            return Fragmented::Unplanned;
        }
        let plan = Plan::new(
            length,
            room_after(emtu, first_end),
            first_room,
            later_room,
            room_after(emtu, later_end),
        );
        // A plan with more fragments than the transmit queue has rows never
        // fits, however the queue drains (`IpSpec.Plannable4`; RFC 1122
        // 3.4: SEND may return an error).
        if plan.count > Q as u64 {
            return Fragmented::Unplanned;
        }
        // Every fragment carries data (`IpSpec.Fragments4`), so an empty
        // datagram has none, and a request that is `Plannable4` is never
        // refused (`Transition.refuse`): it waits. Callers send an empty
        // datagram whole; this answer only keeps the two consistent.
        if length == 0 {
            return Fragmented::Busy;
        }
        let drawn = match self.fresh_id(source, destination, head.protocol) {
            Some(drawn) => drawn,
            None => return Fragmented::Busy,
        };
        let key = Some(Key::V4 {
            source,
            destination,
            protocol: head.protocol,
            id: drawn.0,
        });
        put16(&mut first, 4, drawn.0);
        put16(&mut later, 4, drawn.0);
        let history = self.config.discover4;
        let dropped = self.dropped(history, plan.count);
        let mut charge = key_charge(&key) + route_charge(&hop.added);
        let mut k = 0;
        while k < plan.count {
            let header = if k == 0 { first_end } else { later_end };
            let wire = header as u64 + (plan.end(k) - plan.start(k));
            charge += fragment_charge(&hop.next, wire, history & (k >= dropped.new), false);
            k += 1;
        }
        let released = self.oldest_sent_charges(dropped.old) + freed;
        if !self.room_for(charge, released, plan.count, true, hop.added.is_some()) {
            return Fragmented::Busy;
        }
        self.add_route(hop.added);
        self.take_id(key, drawn.1);
        let mut k = 0;
        while k < plan.count {
            let frame = self.fragment_frame(
                hop.next, &first, first_end, &later, later_end, icmp, &body, plan, k,
            );
            if history & (k >= dropped.new) {
                self.keep_sent(&frame, false);
            }
            let _ = self.transmitted.push(frame);
            k += 1;
        }
        self.account(released, charge);
        Fragmented::Sent
    }

    /// What the sent history drops when a send of `count` packets is kept
    /// with the history on (`IpSpec.Machine.record` keeps the newest H).
    pub(crate) fn dropped(&self, history: bool, count: u64) -> Dropped {
        let held = self.sent.len() as u64;
        // The history holds at most H: `H - held` never wraps, where
        // `held + count` could.
        let free = H as u64 - held;
        let removed = if history & (count > free) {
            count - free
        } else {
            0
        };
        let old = if removed < held { removed } else { held };
        Dropped {
            old,
            new: removed - old,
        }
    }

    /// The storage of the oldest `n` kept sent packets.
    pub(crate) fn oldest_sent_charges(&self, n: u64) -> u64 {
        let mut total = 0;
        let mut i = 0;
        while (i as u64) < n {
            if let Some(p) = self.sent.get(i) {
                total += sent_storage(p);
            }
            i += 1;
        }
        total
    }
}

/// The rows of the sent history a send of several packets pushes out
/// (`Ip::dropped`): `old` held rows, released, then the first `new` of the
/// send's own packets, which are never kept and never charged.
#[derive(Clone, Copy)]
pub(crate) struct Dropped {
    pub(crate) old: u64,
    pub(crate) new: u64,
}

/// The charge of one fragment of `wire` octets (headers and data) for next
/// hop `next`: its transmit queue row (`frame_storage`) and, when the
/// history keeps it, the prefix a quote can cover (`kept_charge`,
/// `IpSpec.quoteRoom`; a fragment's headers are shorter than that prefix).
pub(crate) fn fragment_charge(next: &Address, wire: u64, kept: bool, ipv6: bool) -> u64 {
    let row = 1 + next.octets() + wire;
    if !kept {
        return row;
    }
    let room = if ipv6 { 1232 } else { 548 };
    row + 1 + if wire < room { wire } else { room }
}

/// `sent_storage` of what the history keeps of `frame` (`sent_prefix`),
/// without making it.
fn kept_charge<B: AsRef<[u8]>>(frame: &Frame<B>, ipv6: bool) -> u64 {
    let room = if ipv6 { 1232u64 } else { 548 };
    let head = frame.head_len as u64;
    let body_room = if room > head { room - head } else { 0 };
    let length = frame.body.len();
    let kept = if length < body_room {
        length
    } else {
        body_room
    };
    1 + head + kept
}

/// The Identification a datagram of `head` takes for one MDL (RFC 6864
/// 4.3, `IpSpec.remember`): its tuple and Identification for a non-atomic
/// IPv4 datagram; none for an atomic one (RFC 6864 4.1) or IPv6.
pub(crate) fn taken_key(head: &Head) -> Option<Key> {
    match (head.source, head.destination) {
        (Address::V4(source), Address::V4(destination)) => {
            if head.dont_fragment {
                None
            } else {
                Some(Key::V4 {
                    source,
                    destination,
                    protocol: head.protocol,
                    id: head.id,
                })
            }
        }
        _ => None,
    }
}

/// The storage of the route a next hop adds, if any.
pub(crate) fn route_charge(added: &Option<Route>) -> u64 {
    match added {
        Some(r) => 1 + r.destination.octets() + r.gateway.octets(),
        None => 0,
    }
}

/// The storage of the Identification row a send takes, if any.
pub(crate) fn key_charge(key: &Option<Key>) -> u64 {
    match key {
        Some(k) => 1 + k.storage(),
        None => 0,
    }
}

/// The frame for `next` of the datagram of `head` at `now`: its headers
/// (`write_head`), the eight octets `icmp` (if any) after them, then `body`.
pub(crate) fn frame_of<B: AsRef<[u8]>>(
    next: Address,
    head: &Head,
    body: Held<B>,
    icmp: Option<[u8; 8]>,
    now: u64,
) -> Frame<B> {
    let extra = match icmp {
        Some(_) => 8usize,
        None => 0,
    };
    let mut out = [0u8; 72];
    let length = write_head(&mut out, head, extra + body.len() as usize, now);
    if let Some(header) = icmp {
        let mut k = 0;
        while k < 8 {
            out[length + k] = header[k];
            k += 1;
        }
    }
    Frame {
        next_hop: next,
        head: out,
        head_len: (length + extra) as u8,
        body,
    }
}
