//! IPv6 sends (`Transition.send6`, `sendFragments6`, the IPv6 arm of
//! `refuse`; RFC 8200 3, 4.5 and 5; RFC 2675 2-3) and the IPv6 headers a
//! send writes (`IpSpec.Emits6`, `IpSpec.Fragments6`). The packet goes
//! whole when it fits EMTU_S, with a Jumbo Hop-by-Hop header when its
//! payload passes 65,535 octets; otherwise it goes in fragments of the
//! largest multiple of eight that fits, under one fresh 32-bit
//! Identification; otherwise it is refused.

use fictionet_core::Address;
use fictionet_core::pool::Packets;
use fictionet_interface_datagrams::SendRefusal;
use fictionet_interface_packets::{Frame, FromIp};

use crate::engine::{Ip, Memory, Send};
use crate::send::{Ext6, Head, Hop, datagram, frame_tos};
use crate::wire::{byte_at, put16, put32, put128};

/// The octets a fragment's headers take: the IPv6 header and the Fragment
/// header.
const FRAGMENT_HEADERS: u64 = 48;

/// RFC 2675 2-3: the Payload Length a send's packet declares
/// (`IpSpec.sendPayloadLength6`): the payload, and the eight octets of an
/// inserted Jumbo Hop-by-Hop header when the payload passes 65,535 octets
/// and the request brings no Hop-by-Hop header of its own (protocol 0).
pub(crate) fn send_payload_length6<B: AsRef<[u8]>>(r: &Send<B>) -> u64 {
    let length = r.payload.as_ref().len() as u64;
    if (length > 65535) & (r.protocol != 0) {
        return length + 8;
    }
    length
}

/// Whether the engine inserts a Jumbo Hop-by-Hop header for `r`.
pub(crate) fn jumbo_inserted<B: AsRef<[u8]>>(r: &Send<B>) -> bool {
    (r.payload.as_ref().len() > 65535) & (r.protocol != 0)
}

/// `IpSpec.jumboFieldFrom p fuel position finish`: the first Jumbo option
/// value among the options from `position` to `finish`, read from `p`
/// (octets past its end read as zero).
fn jumbo_field_from(p: &[u8], fuel: u64, position: usize, finish: usize) -> Option<u32> {
    let mut left = fuel;
    let mut at = position;
    while left > 0 {
        left -= 1;
        if finish <= at {
            return None;
        }
        let kind = byte_at(p, at);
        if kind != 0 {
            let next = at + 2 + byte_at(p, at + 1) as usize;
            if next > finish {
                return None;
            }
            if kind == 194 {
                return Some(crate::wire::be32(p, at + 2));
            }
            at = next;
        } else {
            at += 1;
        }
    }
    None
}

/// The Jumbo option of the Hop-by-Hop header a request brings at the
/// front of its payload (`jumboFieldFrom payload payload.length 2 (8 + 8 *
/// payload[1])`).
fn supplied_jumbo(payload: &[u8]) -> Option<u32> {
    let finish = 8 + 8 * byte_at(payload, 1) as usize;
    jumbo_field_from(payload, payload.len() as u64, 2, finish)
}

/// RFC 2675 2-3 (`IpSpec.jumboOk6`, in `Sendable6`), for a request that
/// brings its own Hop-by-Hop header (protocol 0). With a payload past
/// 65,535 octets, that header lies whole in the payload with every option
/// inside it and one Jumbo option, Opt Data Len 4, at 4n+2 from the
/// header's start, naming the payload's length. With a shorter payload the
/// header has no Jumbo option a receiver would find: the packet's Payload
/// Length is not zero. A payload past 65,535 octets, whoever brings its
/// Jumbo option, has no Fragment header in its chain.
pub(crate) fn supplied_jumbo_ok<B: AsRef<[u8]>>(r: &Send<B>) -> bool {
    let p = r.payload.as_ref();
    let large = p.len() > 65535;
    if large & chain_has_fragment(r.protocol, p) {
        return false;
    }
    if r.protocol != 0 {
        return true;
    }
    if !large {
        return supplied_jumbo(p).is_none();
    }
    let end = 8 + 8 * p[1] as usize;
    if end > p.len() {
        return false;
    }
    match supplied_options6(p, 2, end) {
        Some(jumbo) => jumbo,
        None => false,
    }
}

/// `IpSpec.suppliedOptions6`: the options of a request's Hop-by-Hop header
/// from `start` to `end`, which `p` holds: whether a Jumbo option is among
/// them, or none when an option runs past `end` or a Jumbo option is not
/// one a sender may write (RFC 2675 2: four octets at 4n+2, naming a
/// payload length above 65,535; at most one).
fn supplied_options6(p: &[u8], start: usize, end: usize) -> Option<bool> {
    let mut at = start;
    let mut jumbo = false;
    while at < end {
        let kind = p[at];
        if kind == 0 {
            at += 1;
        } else {
            if end - at < 2 {
                return None;
            }
            let length = p[at + 1] as usize;
            if length > end - at - 2 {
                return None;
            }
            if kind == 194 {
                if jumbo | (length != 4) | (at % 4 != 2) | (p.len() <= 65535) {
                    return None;
                }
                if crate::wire::be32(p, at + 2) as usize != p.len() {
                    return None;
                }
                jumbo = true;
            }
            at += 2 + length;
        }
    }
    Some(jumbo)
}

/// `FictionetSpec.Ip.chainHasFragment nh p`: a Fragment header in the
/// extension chain that `p` starts with, Next Header `nh`, through
/// Hop-by-Hop, Routing, Destination Options and Authentication headers
/// that lie whole in `p`.
fn chain_has_fragment(nh: u8, p: &[u8]) -> bool {
    let mut next = nh;
    let mut at = 0;
    while at <= p.len() {
        if next == 44 {
            return true;
        }
        if !((next == 0) | (next == 43) | (next == 60) | (next == 51)) {
            return false;
        }
        if p.len() - at < 2 {
            return false;
        }
        let size = if next == 51 {
            (p[at + 1] as usize + 2) * 4
        } else {
            8 + 8 * p[at + 1] as usize
        };
        if size > p.len() - at {
            return false;
        }
        next = p[at];
        at += size;
    }
    false
}

/// Writes the IPv6 header for `body` octets after it, with the extension
/// header `h.ext6` asks for, and returns the headers' length
/// (`IpSpec.Emits6`; for a fragment, the offset-zero form of
/// `IpSpec.Fragments6`).
pub(crate) fn write_head6(
    out: &mut [u8; 72],
    h: &Head,
    source: u128,
    destination: u128,
    body: usize,
) -> usize {
    out[0] = 0x60 | (h.tos >> 4);
    out[1] = (h.tos & 15) << 4;
    out[2] = 0;
    out[3] = 0;
    out[7] = h.hop_limit;
    put128(out, 8, source);
    put128(out, 24, destination);
    match h.ext6 {
        Ext6::None => {
            // RFC 2675 3: a payload the request's own Jumbo option names
            // declares a zero Payload Length.
            let declared = if body > 65535 { 0 } else { body as u16 };
            put16(out, 4, declared);
            out[6] = h.protocol;
            40
        }
        Ext6::Jumbo => {
            put16(out, 4, 0);
            out[6] = 0;
            out[40] = h.protocol;
            out[41] = 0;
            out[42] = 194;
            out[43] = 4;
            put32(out, 44, (8 + body) as u32);
            48
        }
        Ext6::Fragment(id) => {
            put16(out, 4, (8 + body) as u16);
            out[6] = 44;
            out[40] = h.protocol;
            out[41] = 0;
            put16(out, 42, 0);
            put32(out, 44, id);
            48
        }
    }
}

impl<M: Memory> Ip<M> {
    /// An IPv6 SEND: whole when it may go whole, else in fragments when it
    /// may be fragmented, else refused.
    pub(crate) fn send6(
        &mut self,
        r: crate::Send<M>,
        source: u128,
        destination: u128,
    ) -> Result<(), SendRefusal> {
        // RFC 4862 5.4.5: the link disabled IPv6 on the interface.
        if self.ipv6_disabled {
            return Err(SendRefusal::Arguments);
        }
        let Some(hop) = self.next_hop(&r.source, &r.destination, r.tos) else {
            return Err(SendRefusal::NoRoute);
        };
        match self.sendable6(&r, source, destination, self.emtu_s6(source, destination)) {
            Ok(()) => {
                let mut head = self.head_of(&r, 0);
                if jumbo_inserted(&r) {
                    head.ext6 = Ext6::Jumbo;
                }
                self.transmit(&head, r.payload, hop)
            }
            // RFC 8200 4.5 and RFC 3542 11.2: an IPv6 SEND with Don't
            // Fragment is never fragmented (`Ipv6DontFragmentHonored`).
            Err(SendRefusal::TooLarge) => {
                if r.dont_fragment {
                    return Err(SendRefusal::TooLarge);
                }
                if self.fragmentable6(&r, source, destination) {
                    let head = self.head_of(&r, 0);
                    self.fragments6(&head, r.payload, hop)
                } else {
                    Err(SendRefusal::TooLarge)
                }
            }
            Err(refusal) => Err(refusal),
        }
    }

    /// Whether the host may send `r` in fragments (RFC 8200 4.5, 5): it is
    /// sendable with the path taken as 65,575 octets, it is no Neighbor
    /// Discovery message (RFC 6980 5), a packet over 1,500 octets goes only
    /// when the receiver said it takes it (RFC 8200 5), it brings no Jumbo
    /// option or Fragment header, it is too large for EMTU_S, and its plan
    /// of fragments fits the link queue.
    fn fragmentable6(&self, r: &crate::Send<M>, source: u128, destination: u128) -> bool {
        // `Result::is_err` is an axiom in Aeneas's library: a match is not.
        if let Err(_) = self.sendable6(r, source, destination, 65575) {
            return false;
        }
        let payload = r.payload.as_ref();
        if neighbor_message6(r.protocol, payload) {
            return false;
        }
        let total = 40 + payload.len() as u64;
        let assured = match r.receiver_limit {
            Some(limit) => limit as u64,
            None => 1500,
        };
        if (total > 1500) & (total > assured) {
            return false;
        }
        if r.protocol == 0 {
            if supplied_jumbo(payload).is_some() {
                return false;
            }
        }
        if payload.len() > 65535 {
            return false;
        }
        if chain_has_fragment(r.protocol, payload) {
            return false;
        }
        let emtu = self.emtu_s6(source, destination);
        if total <= emtu {
            return false;
        }
        match plan_for6(r.protocol, payload, emtu) {
            Some(plan) => plan.count <= self.down.capacity() as u64,
            None => false,
        }
    }

    /// RFC 8200 4.5: the packet of `head` and `body` goes out in fragments,
    /// each but the last carrying the largest multiple of eight octets that
    /// fits EMTU_S, under one fresh Identification.
    pub(crate) fn fragments6(
        &mut self,
        head: &Head,
        body: M::Packet,
        hop: Hop,
    ) -> Result<(), SendRefusal> {
        let (source, destination) = match (head.source, head.destination) {
            (Address::V6(s), Address::V6(d)) => (u128::from_be_bytes(s), u128::from_be_bytes(d)),
            _ => return Err(SendRefusal::Arguments),
        };
        let emtu = self.emtu_s6(source, destination);
        let Some(plan) = plan_for6(head.protocol, body.as_ref(), emtu) else {
            return Err(SendRefusal::TooLarge);
        };
        // Only a request taken without the room `room_for_request` asks finds
        // none here; it is refused as breaking IP's rules.
        if plan.count > self.down.free() as u64 {
            return Err(SendRefusal::Arguments);
        }
        let Some(id) = self.draw_id(&head.source, &head.destination, 44) else {
            return Err(SendRefusal::Arguments);
        };
        let first = Head {
            ext6: Ext6::Fragment(id),
            ..*head
        };
        let before = self.down.len();
        let mut handed = true;
        let mut k = 0;
        while (k < plan.count) & handed {
            handed = self.fragment6_out(
                &first,
                source,
                destination,
                body.as_ref(),
                plan,
                k,
                hop.next,
            );
            k += 1;
        }
        // A fragment the pool has no slot for is a local network error (RFC
        // 791 3.3): the fragments made go back and nothing is sent.
        if !handed {
            self.down.cut(before);
            return Err(SendRefusal::LocalNetwork);
        }
        self.add_route(hop.added);
        Ok(())
    }

    /// Fragment `k` of `plan` to the link, in a packet of its own: the IPv6
    /// header with this fragment's Payload Length, the Per-Fragment headers
    /// with the last one's Next Header 44, the Fragment header with the
    /// offset, the M flag and the Next Header those headers named, then its
    /// range of the octets after the Per-Fragment headers. Returns whether
    /// it went: false when the pool has no slot for it.
    #[allow(clippy::too_many_arguments)]
    fn fragment6_out(
        &mut self,
        first: &Head,
        source: u128,
        destination: u128,
        body: &[u8],
        plan: Plan6,
        k: u64,
        next: Address,
    ) -> bool {
        let start = plan.start(k);
        let end = plan.end(k);
        let more = k + 1 < plan.count;
        let flags = if more { 1u16 } else { 0 };
        let offset = (start as u16 & 0xfff8) | flags;
        let prefix = plan.prefix as usize;
        let data = (end - start) as usize;
        let from = prefix + start as usize;
        let mut head = [0u8; 72];
        let length = if prefix == 0 {
            let length = write_head6(&mut head, first, source, destination, data);
            put16(&mut head, 42, offset);
            length
        } else {
            let plain = Head {
                dont_fragment: false,
                id: 0,
                ext6: Ext6::None,
                ..*first
            };
            let _ = write_head6(&mut head, &plain, source, destination, prefix + 8 + data);
            0
        };
        let id = match first.ext6 {
            Ext6::Fragment(id) => id,
            _ => 0,
        };
        let packet = if prefix == 0 {
            datagram(&mut self.packets, &head[..length], &body[from..from + data])
        } else {
            prefixed6(&mut self.packets, &head, body, plan, offset, id, from, data)
        };
        let Some(packet) = packet else {
            return false;
        };
        self.keep_sent(packet.as_ref());
        let tos = frame_tos(&head);
        self.hand_down(FromIp::Send(Frame {
            next_hop: next,
            bytes: packet,
            tos,
        }));
        true
    }
}

/// A fragment of a request with Per-Fragment headers, whole in a packet of
/// the pool: the IPv6 header `ip`, the Per-Fragment headers of `body` with
/// the last one's Next Header 44, the Fragment header, and `data` octets of
/// `body` from `from`.
#[allow(clippy::too_many_arguments)]
fn prefixed6<P: Packets>(
    packets: &mut P,
    ip: &[u8; 72],
    body: &[u8],
    plan: Plan6,
    offset: u16,
    id: u32,
    from: usize,
    data: usize,
) -> Option<P::Packet> {
    let prefix = plan.prefix as usize;
    let field = plan.field as usize;
    let total = 48 + prefix + data;
    let Some(mut packet) = packets.take(total) else {
        return None;
    };
    let out: &mut [u8] = packet.as_mut();
    if out.len() < total {
        return None;
    }
    out[..40].copy_from_slice(&ip[..40]);
    out[40..40 + prefix].copy_from_slice(&body[..prefix]);
    out[40 + field] = 44;
    out[40 + prefix] = body[field];
    out[41 + prefix] = 0;
    out[42 + prefix] = (offset >> 8) as u8;
    out[43 + prefix] = offset as u8;
    out[44 + prefix] = (id >> 24) as u8;
    out[45 + prefix] = (id >> 16) as u8;
    out[46 + prefix] = (id >> 8) as u8;
    out[47 + prefix] = id as u8;
    out[48 + prefix..total].copy_from_slice(&body[from..from + data]);
    Some(packet)
}

/// The fragments of a packet (`IpSpec.fragmentPlan6`): the `prefix` octets
/// of Per-Fragment headers the request brings repeat in every fragment, the
/// last of them at `field` (its Next Header becomes 44); the `length`
/// octets after them go in `count` fragments, each but the last `chunk`
/// octets (a multiple of eight), the last the rest.
#[derive(Clone, Copy)]
struct Plan6 {
    prefix: u64,
    field: u64,
    length: u64,
    chunk: u64,
    count: u64,
}

impl Plan6 {
    fn start(&self, k: u64) -> u64 {
        k * self.chunk
    }

    fn end(&self, k: u64) -> u64 {
        if k + 1 == self.count {
            self.length
        } else {
            (k + 1) * self.chunk
        }
    }
}

/// RFC 8200 4.5 (`IpSpec.fragmentPlan6`): the fragments of `length` octets
/// after `prefix` octets of Per-Fragment headers at EMTU_S `emtu`, as few
/// as there can be. Each but the last carries `chunk`, the largest multiple
/// of eight that fits after the IPv6 header, the Per-Fragment headers and
/// the Fragment header; the last carries the rest, up to all that fits, so
/// `count` is 1 when `length` fits one fragment and otherwise 1 + the
/// chunks the rest needs. None when no fragment carries eight octets or
/// there is nothing to send.
fn plan6(emtu: u64, prefix: u64, field: u64, length: u64) -> Option<Plan6> {
    if emtu <= FRAGMENT_HEADERS + prefix {
        return None;
    }
    let last_room = emtu - FRAGMENT_HEADERS - prefix;
    let chunk = last_room / 8 * 8;
    if (chunk < 8) | (length == 0) {
        return None;
    }
    let count = if length <= last_room {
        1
    } else {
        1 + (length - last_room).div_ceil(chunk)
    };
    Some(Plan6 {
        prefix,
        field,
        length,
        chunk,
        count,
    })
}

/// RFC 8200 4.5 (`IpSpec.Fragmentable6`'s plan): the plan for `body` sent
/// with Next Header `protocol` after `lead` octets of ICMP header, at EMTU_S
/// `emtu`. The Per-Fragment headers are the request's own
/// (`per_fragment6`); the first fragment must hold every header through the
/// upper-layer header (RFC 7112 5, `walk6::headers_end`), which an ICMP
/// header in `lead` does.
fn plan_for6(protocol: u8, body: &[u8], emtu: u64) -> Option<Plan6> {
    let (prefix, field) = match per_fragment6(body, protocol) {
        Some(split) => split,
        None => return None,
    };
    let length = body.len() as u64 - prefix as u64;
    let plan = match plan6(emtu, prefix as u64, field as u64, length) {
        Some(plan) => plan,
        None => return None,
    };
    let next = if prefix == 0 { protocol } else { body[field] };
    let first = prefix + plan.end(0) as usize;
    if !crate::walk6::headers_end(body, first, next, prefix) {
        return None;
    }
    Some(plan)
}

/// RFC 8200 4.5 (`IpSpec.perFragment6`): the Per-Fragment headers a request
/// brings at the front of its payload with Next Header `protocol`: "all
/// headers up to and including the Routing header if present, else the
/// Hop-by-Hop Options header if present, else no extension headers". The
/// walk passes Hop-by-Hop (first only), Destination Options and Routing
/// headers; the result is the offset after the Per-Fragment headers and the
/// offset of the last of them, both zero when there are none. None when a
/// header runs past the payload or Hop-by-Hop is not first.
fn per_fragment6(p: &[u8], protocol: u8) -> Option<(usize, usize)> {
    let mut nh = protocol;
    let mut at = 0;
    let mut end = 0;
    let mut field = 0;
    let mut fuel = p.len() + 1;
    while fuel > 0 {
        fuel -= 1;
        match split_step6(p, nh, at, end, field) {
            SplitStep::Next {
                nh: next,
                at: position,
                end: finish,
                field: last,
            } => {
                nh = next;
                at = position;
                end = finish;
                field = last;
            }
            SplitStep::Done(result) => return result,
        }
    }
    None
}

/// One header of `per_fragment6`'s walk: the next one, or the result.
#[derive(Clone, Copy)]
enum SplitStep {
    Next {
        nh: u8,
        at: usize,
        end: usize,
        field: usize,
    },
    Done(Option<(usize, usize)>),
}

/// The header `nh` at `at` of `per_fragment6`'s walk, with the Per-Fragment
/// headers so far ending at `end`, the last at `field`. Hop-by-Hop is only
/// at the front (`at` zero).
fn split_step6(p: &[u8], nh: u8, at: usize, end: usize, field: usize) -> SplitStep {
    if (nh == 0) & (at != 0) {
        return SplitStep::Done(None);
    }
    if !((nh == 0) | (nh == 43) | (nh == 60)) {
        return SplitStep::Done(Some((end, field)));
    }
    if p.len() < at + 2 {
        return SplitStep::Done(None);
    }
    let size = 8 + 8 * p[at + 1] as usize;
    if p.len() < at + size {
        return SplitStep::Done(None);
    }
    if nh == 60 {
        return SplitStep::Next {
            nh: p[at],
            at: at + size,
            end,
            field,
        };
    }
    SplitStep::Next {
        nh: p[at],
        at: at + size,
        end: at + size,
        field: at,
    }
}

/// RFC 6980 5 (`IpSpec.neighborMessage6`): the request is a Neighbor
/// Discovery message (types 133 to 137) or a Certification Path
/// Solicitation (148), behind whatever extension headers it brings, which
/// a node must not fragment.
fn neighbor_message6(protocol: u8, p: &[u8]) -> bool {
    match crate::receive::quoted_upper(p, protocol, 0) {
        Some((nh, at)) => {
            if nh != 58 {
                return false;
            }
            let kind = byte_at(p, at);
            ((kind >= 133) & (kind <= 137)) | (kind == 148)
        }
        None => false,
    }
}
