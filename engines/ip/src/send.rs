//! Sending (`IpSpec.Sendable4`, `Sendable6`, `Emits4`, `Emits6`,
//! `NextHop`), the ICMP encoder step (`Transition.emitIcmp4`, `emitIcmp6`)
//! and Redirects (`IpSpec.Machine.redirect`).

use fictionet_codec::checksum;
use fictionet_codec::parse::{Bytewise, Span};

use crate::buffer::Buffer;
use crate::config::LOOPBACK6;
use crate::engine::{
    Frame, IcmpOutgoing, Ip, Key, Output, Recent, Route, Send, Sent, frame_storage, loopback4,
    multicast4, multicast6, outgoing_storage, output_storage, route_on, route_tos,
};
use crate::options::{put_options4, sendable_options4, strict_route4};
use crate::types::{Address, END, Held};
use crate::wire::{byte_at, put16, put32, put128};

/// Where a datagram goes next, and the route the choice adds, if any.
pub(crate) struct Hop {
    pub next: Address,
    pub added: Option<Route>,
}

/// A datagram's headers, before they are written.
struct Head {
    source: Address,
    destination: Address,
    protocol: u8,
    tos: u8,
    hop_limit: u8,
    dont_fragment: bool,
    id: u16,
    /// The IPv4 options as asked (at most 40 octets), before padding and
    /// the originating host's stamps.
    options: [u8; 40],
    options_len: usize,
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

/// An ICMP message ready to go: its IP header fields, its data, its ICMP
/// header, the storage it frees from the queue, and whether it spends the
/// IPv6 error send credit.
type Encoded<B> = (Head, Held<B>, [u8; 8], u64, bool);

/// Writes the IPv4 header with its options and checksum (`IpSpec.Emits4`:
/// the options padded to IHL and stamped at `now`, `wireOptions4`) or the
/// IPv6 header (`IpSpec.Emits6`) for `body` octets after it, and returns its
/// length.
fn write_head(out: &mut [u8; 72], h: &Head, body: usize, now: u64) -> usize {
    match (h.source, h.destination) {
        (Address::V4(source), Address::V4(destination)) => {
            let end = put_options4(out, &h.options[..h.options_len], now, source);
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
            out[0] = 0x60 | (h.tos >> 4);
            out[1] = (h.tos & 15) << 4;
            out[2] = 0;
            out[3] = 0;
            put16(out, 4, body as u16);
            out[6] = h.protocol;
            out[7] = h.hop_limit;
            put128(out, 8, source);
            put128(out, 24, destination);
            40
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

    /// RFC 1122 3.3.1.1 and RFC 4861 5.2: whether the destination goes
    /// straight to the link (`IpSpec.direct`).
    fn direct(&self, source: &Address, destination: &Address) -> bool {
        match (source, destination) {
            (Address::V4(s), Address::V4(d)) => {
                (*d == u32::MAX) | multicast4(*d) | self.config.connected4(*s, *d)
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

    /// Where the header of an IPv4 send with options `asked` ends, when they may
    /// be sent (`IpSpec.Sendable4`, RFC 791 3.1): at most 40 octets, valid
    /// as they go on the wire (`wireOptions4`, `SendOptions4`), and a strict
    /// route only to a connected destination (RFC 1122 3.2.1.8(c)).
    fn header_end4(&self, asked: &[u8], source: u32, destination: u32) -> Option<usize> {
        if asked.len() > 40 {
            return None;
        }
        let mut wire = [0u8; 72];
        let end = put_options4(&mut wire, asked, self.now, source);
        if !sendable_options4(&wire[..], end) {
            return None;
        }
        if strict_route4(&wire[..], end) & !self.config.connected4(source, destination) {
            return None;
        }
        Some(end)
    }

    /// Whether an IPv4 send may go out whole (`IpSpec.Sendable4`).
    fn sendable4(&self, r: &Send<B>, source: u32, destination: u32) -> bool {
        let local = self.config.local4(source) | (r.initializing & (source >> 24 == 0));
        if !local {
            return false;
        }
        if !self.config.valid_source4(source) {
            return false;
        }
        if r.protocol == 1 {
            let kind = byte_at(r.payload.bytes(), 0);
            if (kind == 3) | (kind == 4) | (kind == 5) | (kind == 11) | (kind == 12) {
                return false;
            }
        }
        if destination >> 24 == 0 {
            return false;
        }
        if loopback4(destination) {
            return false;
        }
        if let Some(0) = r.hop_limit {
            return false;
        }
        let end = match self.header_end4(r.options.bytes(), source, destination) {
            Some(end) => end,
            None => return false,
        };
        let length = end as u64 + r.payload.len();
        let emtu = self.emtu_s4(source, destination, r.tos);
        let cap = if emtu < 65535 { emtu } else { 65535 };
        if length > cap {
            return false;
        }
        if self.config.discover4 {
            let assured = match r.receiver_limit {
                Some(v) => v as u64,
                None => 576,
            };
            if length > assured {
                return false;
            }
        }
        // `IpSpec.Routable`.
        self.next_hop(&r.source, &r.destination, r.tos).is_some()
    }

    /// Whether an IPv6 send may go out whole (`IpSpec.Sendable6`, no options,
    /// no Jumbo Payload).
    fn sendable6(&self, r: &Send<B>, source: u128, destination: u128) -> bool {
        let first = byte_at(r.payload.bytes(), 0);
        let solicit = r.initializing & (source == 0) & (r.protocol == 58) & (first == 135);
        if !(self.config.own6(source) | solicit) {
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
        if 40 + r.payload.len() > self.emtu_s6(source, destination) {
            return false;
        }
        // `IpSpec.Routable`.
        self.next_hop(&r.source, &r.destination, r.tos).is_some()
    }

    /// An identification for a non-atomic IPv4 datagram that is not in use
    /// for the same addresses and protocol (`IpSpec.FreshId`). Every
    /// identification kept in `recent` was the counter's value when it was
    /// given out, and the counter moves on by one each time, so the kept ones
    /// are the ones just before it: the counter's value is free while fewer
    /// than 65536 are kept.
    fn fresh_id(&self) -> Option<u16> {
        if self.recent.len() < 65536 {
            Some(self.next_id4)
        } else {
            None
        }
    }

    /// Whether the identification history has no free row. It holds
    /// `min(H, 65536)` rows (the spec's `recentRows`): with at most 65536
    /// kept, the counter's value is always free (`fresh_id`), so every
    /// non-atomic send that fits gets an identification.
    fn recent_full(&self) -> bool {
        let held = self.recent.len();
        (held >= H) | (held >= 65536)
    }

    /// A send from the transport (`Message.send`): out whole when it may,
    /// refused when it may not. Not taken yet: one that needs fragmenting.
    pub(crate) fn send(&mut self, r: Send<B>) -> bool {
        let wanted = options_of(r.options.bytes());
        match (r.source, r.destination) {
            (Address::V4(s), Address::V4(d)) => {
                if self.sendable4(&r, s, d) {
                    let id = if r.dont_fragment {
                        self.next_id4
                    } else {
                        match self.fresh_id() {
                            Some(id) => id,
                            None => return false,
                        }
                    };
                    let head = Head {
                        source: r.source,
                        destination: r.destination,
                        protocol: r.protocol,
                        tos: r.tos,
                        hop_limit: match r.hop_limit {
                            Some(v) => v,
                            None => self.ttl,
                        },
                        dont_fragment: r.dont_fragment,
                        id,
                        options: wanted.0,
                        options_len: wanted.1,
                    };
                    return self.transmit(head, r.payload, None, 0);
                }
            }
            (Address::V6(s), Address::V6(d)) => {
                // A Jumbo Payload send is not taken yet.
                if r.payload.len() > 65535 {
                    return false;
                }
                // `Sendable6`: IPv6 sends carry no IPv4 options.
                if r.options.is_empty() & self.sendable6(&r, s, d) {
                    let head = Head {
                        source: r.source,
                        destination: r.destination,
                        protocol: r.protocol,
                        tos: r.tos,
                        hop_limit: match r.hop_limit {
                            Some(v) => v,
                            None => self.hop_limit,
                        },
                        dont_fragment: true,
                        id: 0,
                        options: [0u8; 40],
                        options_len: 0,
                    };
                    return self.transmit(head, r.payload, None, 0);
                }
            }
            _ => {}
        }
        self.emit(Output::Refused(r))
    }

    /// Writes the headers for `body` and queues the frame for its next hop,
    /// remembering the packet and, for a non-atomic IPv4 datagram, its
    /// identification. `icmp` is the ICMP header written after the IP header.
    /// `freed` is the storage the caller releases in the same step when this
    /// returns true (the ICMP message the frame replaces): room is checked
    /// for the successor state. Changes nothing and refuses when there is no
    /// next hop or no room.
    fn transmit(&mut self, head: Head, body: Held<B>, icmp: Option<[u8; 8]>, freed: u64) -> bool {
        let hop = match self.next_hop(&head.source, &head.destination, head.tos) {
            Some(hop) => hop,
            None => return false,
        };
        let ipv6 = head.destination.is_v6();
        let extra = match icmp {
            Some(_) => 8usize,
            None => 0,
        };
        let mut frame = Frame {
            next_hop: hop.next,
            head: [0u8; 72],
            head_len: 0,
            body,
        };
        let length = write_head(
            &mut frame.head,
            &head,
            extra + frame.body.len() as usize,
            self.now,
        );
        if let Some(header) = icmp {
            let mut k = 0;
            while k < 8 {
                frame.head[length + k] = header[k];
                k += 1;
            }
        }
        frame.head_len = (length + extra) as u8;
        let remember = !ipv6 & !head.dont_fragment;
        // `IpSpec.Machine.record`: with discovery on for the family, the
        // prefix of the packet a quote can cover, the oldest entry going
        // when the history is full.
        let history = if ipv6 {
            self.config.discover6
        } else {
            self.config.discover4
        };
        let kept = if history {
            Some(sent_prefix(&frame, ipv6, self.now + 2 * self.config.mdl()))
        } else {
            None
        };
        let kept_charge = match &kept {
            Some(p) => sent_storage(p),
            None => 0,
        };
        let evicted = if history & (self.sent.len() >= H) {
            self.oldest_sent_charge()
        } else {
            0
        };
        let charge = 1
            + frame_storage(&frame)
            + kept_charge
            + match hop.added {
                Some(r) => 1 + r.destination.octets() + r.gateway.octets(),
                None => 0,
            }
            + if remember { 1 + 8 } else { 0 };
        if !self.fits_after(charge, evicted + freed) {
            return false;
        }
        if self.transmitted.len() >= Q {
            return false;
        }
        if remember & self.recent_full() {
            return false;
        }
        if let Some(r) = hop.added {
            if self.routes.is_full() {
                return false;
            }
            let _ = self.routes.push(r);
        }
        if remember {
            if let (Address::V4(s), Address::V4(d)) = (head.source, head.destination) {
                let _ = self.recent.push(Recent {
                    key: Key::V4 {
                        source: s,
                        destination: d,
                        protocol: head.protocol,
                        id: head.id,
                    },
                    expires: self.now + self.config.mdl(),
                });
                self.next_id4 = head.id.wrapping_add(1);
            }
        }
        if let Some(p) = kept {
            let _ = self.sent.push_over(p);
            self.release_storage(evicted);
        }
        let _ = self.transmitted.push(frame);
        self.storage += charge;
        true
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
        let encoded = match self.encode_first() {
            Some(encoded) => encoded,
            None => return false,
        };
        let head = encoded.0;
        let data = encoded.1;
        let header = encoded.2;
        let charge = encoded.3;
        let error6 = encoded.4;
        if !self.transmit(head, data, Some(header), charge) {
            return false;
        }
        let _ = self.icmp.pop();
        self.release_storage(charge);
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
            if strict_route4(&area[..], 20 + len) & !self.config.connected4(s, d) {
                return false;
            }
        }
        self.next_hop(&o.source, &o.destination, o.tos).is_some()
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
        let request = match self.first_request() {
            Some(request) => request,
            None => return false,
        };
        let freed = self.first_charge();
        let refused = Output::Refused(request);
        let charge = 1 + output_storage(&refused);
        if self.received.len() >= Q {
            return false;
        }
        // The successor holds the refusal in place of the message.
        if !self.fits_after(charge, freed) {
            return false;
        }
        let _ = self.icmp.pop();
        self.release_storage(freed);
        let _ = self.received.push(refused);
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
    fn encode_icmp(&self, o: &IcmpOutgoing<B>) -> Option<Encoded<B>> {
        let size = 8 + o.message.data.len();
        let ipv6 = o.destination.is_v6();
        let error6 = ipv6 & (o.message.kind >= 1) & (o.message.kind <= 4);
        let id = match (o.source, o.destination) {
            (Address::V4(s), Address::V4(d)) => {
                // `IpSpec.IcmpRoute`: never to {0, ..} or loopback.
                if (d >> 24 == 0) | loopback4(d) {
                    return None;
                }
                let words = o.options.len().div_ceil(4);
                if 20 + 4 * words + size > self.emtu_s4(s, d, o.tos) {
                    return None;
                }
                match self.fresh_id() {
                    Some(id) => id,
                    None => return None,
                }
            }
            (Address::V6(s), Address::V6(d)) => {
                if 40 + size > self.emtu_s6(s, d) {
                    return None;
                }
                if error6 & (self.error_send_credit < 1000) {
                    return None;
                }
                0
            }
            _ => return None,
        };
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
        let wanted = options_of(o.options.bytes());
        let head = Head {
            source: o.source,
            destination: o.destination,
            protocol: if ipv6 { 58 } else { 1 },
            tos: o.tos,
            hop_limit: o.hop_limit,
            dont_fragment: ipv6,
            id,
            options: wanted.0,
            options_len: wanted.1,
        };
        Some((
            head,
            o.message.data.clone(),
            header,
            1 + outgoing_storage(o),
            error6,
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
        let (named, changes, octets) = self.redirected_routes(&sender, &destination, tos, &gateway);
        if named == 0 {
            self.free_slot(release);
            return true;
        }
        if let Address::V4(g) = gateway {
            if !self.config.on_local_net4(g) {
                self.free_slot(release);
                return true;
            }
        }
        if changes as usize > Q - self.received.len() {
            return false;
        }
        if !self.fits_after(octets, self.slot_charge(release)) {
            return false;
        }
        self.free_slot(release);
        let mut i = 0;
        while i < self.routes.len() {
            let (present, r) = self.route_at(i);
            if present & redirected(&r, &sender, &destination, tos) & !r.gateway.same(&gateway) {
                self.move_route(i, r, gateway);
            }
            i += 1;
        }
        self.unfail(&sender);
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

/// The send an outgoing ICMP message is (`IpSpec.IcmpOutgoing.request`), with
/// the message's data as its payload.
fn request_of<B: Clone>(o: &IcmpOutgoing<B>) -> Send<B> {
    let ipv6 = o.destination.is_v6();
    Send {
        source: o.source,
        destination: o.destination,
        protocol: if ipv6 { 58 } else { 1 },
        tos: o.tos,
        hop_limit: Some(o.hop_limit),
        dont_fragment: false,
        options: o.options.clone(),
        payload: o.message.data.clone(),
        receiver_limit: Some(65535),
        initializing: false,
    }
}

/// What the sent history keeps of `frame` (`IpSpec.Machine.record`): the
/// octets a quote can cover, 548 for IPv4 and 1232 for IPv6. The kept octets
/// are the frame's own buffer only when that buffer holds nothing more;
/// otherwise they are copied into a buffer of their own, so what the history
/// keeps alive is exactly what it is charged for.
fn sent_prefix<B: Buffer>(frame: &Frame<B>, ipv6: bool, expires: u64) -> Sent<B> {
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
        expires,
    }
}

/// The storage of a kept sent packet: its record and its octets.
pub(crate) fn sent_storage<B: AsRef<[u8]>>(p: &Sent<B>) -> u64 {
    1 + p.head_len as u64 + p.body.len()
}

impl<B: Buffer, const Q: usize, const S: usize, const F: usize, const H: usize> Ip<B, Q, S, F, H> {
    /// A Path MTU probe (`Message.probe`). Not taken yet.
    pub(crate) fn probe(&mut self, request: Send<B>, mtu: u32) -> bool {
        let _ = (request, mtu);
        false
    }
}
