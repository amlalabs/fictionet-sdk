//! IPv6 sends (`Transition.send6`, `sendFragments6`, the IPv6 arm of
//! `refuse`; RFC 8200 3, 4.5 and 5; RFC 2675 2-3) and the IPv6 headers a
//! send writes (`IpSpec.Emits6`, `IpSpec.Fragments6`). The packet goes
//! whole when it fits EMTU_S, with a Jumbo Hop-by-Hop header when its
//! payload passes 65,535 octets; otherwise it goes in fragments of the
//! largest multiple of eight that fits, under one fresh 32-bit
//! Identification; otherwise it is refused.

use fictionet_codec::parse::Span;
use fictionet_core::Stream;

use crate::buffer::Buffer;
use crate::engine::{Frame, Ip, Key, Output, Recent, Send, passed, push_over};
use crate::send::{Ext6, Head, ID_DRAWS, sent_prefix};
use crate::types::{Address, Held};
use crate::wire::{byte_at, put16, put32, put128};

/// The octets a fragment's headers take: the IPv6 header and the Fragment
/// header.
const FRAGMENT_HEADERS: u64 = 48;

/// What the history keeps of an IPv6 packet (`IpSpec.quoteRoom true`).
const QUOTE_ROOM6: u64 = 1232;

/// RFC 2675 2-3: the Payload Length a send's packet declares
/// (`IpSpec.sendPayloadLength6`): the payload, and the eight octets of an
/// inserted Jumbo Hop-by-Hop header when the payload passes 65,535 octets
/// and the request brings no Hop-by-Hop header of its own (protocol 0).
pub(crate) fn send_payload_length6<B: AsRef<[u8]>>(r: &Send<B>) -> u64 {
    let length = r.payload.len();
    if (length > 65535) & (r.protocol != 0) {
        return length + 8;
    }
    length
}

/// Whether the engine inserts a Jumbo Hop-by-Hop header for `r`.
pub(crate) fn jumbo_inserted<B: AsRef<[u8]>>(r: &Send<B>) -> bool {
    (r.payload.len() > 65535) & (r.protocol != 0)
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
    let p = r.payload.bytes();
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

/// The first value after `id`, going round, that `taken` does not hold;
/// it is found within `held + 1` steps, `held` the identifications in use.
fn first_free6<B, const Q: usize, const S: usize, const F: usize, const H: usize>(
    e: &Ip<B, Q, S, F, H>,
    source: u128,
    destination: u128,
    id: u32,
) -> Option<u32> {
    let mut step: u64 = 1;
    let bound = e.recent.len() as u64 + 1;
    while step <= bound {
        let next = id.wrapping_add(step as u32);
        if !e.id_taken6(source, destination, next) {
            return Some(next);
        }
        step += 1;
    }
    None
}

impl<B, const Q: usize, const S: usize, const F: usize, const H: usize> Ip<B, Q, S, F, H> {
    /// Whether `id` is in use for the pair: `recent` keeps it for the same
    /// addresses and its lifetime is not over (RFC 8200 4.5; `Fragments6`).
    pub(crate) fn id_taken6(&self, source: u128, destination: u128, id: u32) -> bool {
        let life = self.config.mdl();
        let mut k = 0;
        let mut taken = false;
        while k < self.recent.len() {
            if let Some(e) = self.recent.get(k) {
                if let Key::V6 {
                    source: s,
                    destination: d,
                    id: i,
                } = e.key
                {
                    let same = (s == source) & (d == destination) & (i == id);
                    taken |= same & !passed(e.at, life, self.now);
                }
            }
            k += 1;
        }
        taken
    }

    /// A Fragment Identification for the pair from the identification
    /// stream (RFC 7739 5), with the draws it took: a draw not in use, after
    /// at most `ID_DRAWS` draws the first value after the last draw not in
    /// use. The stream moves on only when the packet goes out.
    fn fresh_id6(&self, source: u128, destination: u128) -> Option<(u32, u32)> {
        let mut ids: Stream = self.ids.clone();
        let mut draws = 0;
        let mut id = 0;
        while draws < ID_DRAWS {
            id = ids.random_u32();
            draws += 1;
            if !self.id_taken6(source, destination, id) {
                return Some((id, draws));
            }
        }
        match first_free6(self, source, destination, id) {
            Some(free) => Some((free, draws)),
            None => None,
        }
    }
}

impl<B: Buffer, const Q: usize, const S: usize, const F: usize, const H: usize> Ip<B, Q, S, F, H> {
    /// An IPv6 send (`Message.send` with IPv6 addresses): whole when it is
    /// `Sendable6`, else in fragments when it may be fragmented, else
    /// refused. Returns false (busy) when the chosen packets do not fit.
    pub(crate) fn send6(&mut self, r: Send<B>, source: u128, destination: u128) -> bool {
        // `Sendable6`: IPv6 sends carry no IPv4 options.
        let plain = r.options.is_empty();
        if plain & self.sendable6(&r, source, destination, self.emtu_s6(source, destination)) {
            let mut head = self.head_of(&r, 0, 0);
            if jumbo_inserted(&r) {
                head.ext6 = Ext6::Jumbo;
            }
            return self.transmit(head, r.payload, None, 0);
        }
        // A send the host can fragment (`IpSpec.Fragmentable6`) is never
        // refused: when its fragments do not fit now, it waits.
        if plain & self.fragmentable6(&r, source, destination) {
            let head = self.head_of(&r, 0, 0);
            return self.transmit_fragments6(head, r.payload, None, 0);
        }
        self.emit(Output::Refused(r))
    }

    /// `IpSpec.Fragmentable6`: `Transition.sendFragments6`'s conditions
    /// before the fragments (`Sendable6` with the path taken as 65,575
    /// octets, no Neighbor Discovery message (RFC 6980 5), a packet over
    /// 1,500 octets only when the receiver said it takes it (RFC 8200 5), a
    /// request that brings no Jumbo option (`Fragments6`)), and a plan of
    /// fragments that the transmit queue can ever hold (`plan6`).
    fn fragmentable6(&self, r: &Send<B>, source: u128, destination: u128) -> bool {
        if !self.sendable6(r, source, destination, 65575) {
            return false;
        }
        let first = byte_at(r.payload.bytes(), 0);
        if (r.protocol == 58) & (first >= 133) & (first <= 137) {
            return false;
        }
        let total = 40 + r.payload.len();
        let assured = match r.receiver_limit {
            Some(limit) => limit as u64,
            None => 1500,
        };
        if (total > 1500) & (total > assured) {
            return false;
        }
        if r.protocol == 0 {
            if supplied_jumbo(r.payload.bytes()).is_some() {
                return false;
            }
        }
        if r.payload.len() > 65535 {
            return false;
        }
        // RFC 8200 4.5: only a packet too large for EMTU_S, in a plan of
        // fragments within it, with no more fragments than the transmit
        // queue has rows.
        let emtu = self.emtu_s6(source, destination);
        if 40 + r.payload.len() <= emtu {
            return false;
        }
        let needs = Self::first_needs6(r.protocol, r.payload.bytes());
        match plan6(emtu, r.payload.len(), needs) {
            Some(plan) => plan.count <= Q as u64,
            None => false,
        }
    }

    /// Whether the waiting IPv6 message `o` of `size` ICMP octets fits
    /// EMTU_S whole, with a Jumbo header past 65,535 (`emitIcmp6`).
    pub(crate) fn goes_whole6(&self, o: &crate::engine::IcmpOutgoing<B>, size: u64) -> bool {
        let (source, destination) = match (o.source, o.destination) {
            (Address::V6(s), Address::V6(d)) => (s, d),
            _ => return false,
        };
        let jumbo = if size > 65535 { 8 } else { 0 };
        40 + jumbo + size <= self.emtu_s6(source, destination)
    }

    /// The octets of upper-layer header the first fragment must carry
    /// (`Fragments6`: TCP's Data Offset, else the configured size: UDP and
    /// ICMPv6 8, others none).
    fn first_needs6(protocol: u8, body: &[u8]) -> u64 {
        if protocol == 6 {
            let offset = 4 * (byte_at(body, 12) >> 4) as u64;
            return if offset > 20 { offset } else { 20 };
        }
        if (protocol == 17) | (protocol == 58) {
            return 8;
        }
        0
    }

    /// `Transition.sendFragments6` and `emitIcmp6Fragments` (RFC 8200 4.5):
    /// the packet of `head`, the eight octets `icmp` (if any) and `body`
    /// goes out in fragments, each but the last carrying the largest
    /// multiple of eight octets that fits EMTU_S, under one fresh
    /// Identification held for one MDL; every fragment is kept in the sent
    /// history as one packet. `freed` is the storage the caller releases in
    /// the same step. Changes nothing and refuses when there is no next hop,
    /// no Identification, no room, or a first fragment too short for the
    /// upper-layer header.
    pub(crate) fn transmit_fragments6(
        &mut self,
        head: Head,
        body: Held<B>,
        icmp: Option<[u8; 8]>,
        freed: u64,
    ) -> bool {
        let (source, destination) = match (head.source, head.destination) {
            (Address::V6(s), Address::V6(d)) => (s, d),
            _ => return false,
        };
        let hop = match self.next_hop(&head.source, &head.destination, head.tos) {
            Some(hop) => hop,
            None => return false,
        };
        let drawn = match self.fresh_id6(source, destination) {
            Some(drawn) => drawn,
            None => return false,
        };
        let lead = match icmp {
            Some(_) => 8u64,
            None => 0,
        };
        let length = lead + body.len();
        let emtu = self.emtu_s6(source, destination);
        let needs = Self::first_needs6(head.protocol, body.bytes());
        let plan = match plan6(emtu, length, needs) {
            Some(plan) => plan,
            None => return false,
        };
        if plan.count > (Q - self.transmitted.len()) as u64 {
            return false;
        }
        self.commit_fragments6(head, drawn, hop, body, icmp, plan, freed)
    }

    /// The room checks and the commit of `transmit_fragments6`.
    #[allow(clippy::too_many_arguments)]
    fn commit_fragments6(
        &mut self,
        head: Head,
        drawn: (u32, u32),
        hop: crate::send::Hop,
        body: Held<B>,
        icmp: Option<[u8; 8]>,
        plan: Plan6,
        freed: u64,
    ) -> bool {
        let history = self.config.discover6;
        let removed = self.history_removed(history, plan.count);
        let evicted = self.oldest_charges(removed.0);
        // The Identification's row (`Key.v6`, 32 octets).
        let mut charge = 1 + 32;
        let mut k = 0;
        while k < plan.count {
            // Its headers and data octets, the ICMP header counted in the
            // data of the first (`frame_storage`, `kept_charge`).
            let wire = FRAGMENT_HEADERS + plan.end(k) - plan.start(k);
            charge += 1 + hop.next.octets() + wire;
            if history & (k >= removed.1) {
                charge += 1 + if wire < QUOTE_ROOM6 {
                    wire
                } else {
                    QUOTE_ROOM6
                };
            }
            k += 1;
        }
        if let Some(r) = hop.added {
            charge += 1 + r.destination.octets() + r.gateway.octets();
        }
        if !self.fits_after(charge, evicted + freed) {
            return false;
        }
        if self.recent_full() {
            return false;
        }
        if let Some(r) = hop.added {
            if self.routes.is_full() {
                return false;
            }
            let _ = self.routes.push(r);
        }
        let (source, destination) = match (head.source, head.destination) {
            (Address::V6(s), Address::V6(d)) => (s, d),
            _ => (0, 0),
        };
        let _ = self.recent.push_back(Recent {
            key: Key::V6 {
                source,
                destination,
                id: drawn.0,
            },
            at: self.now,
        });
        self.skip_ids(drawn.1);
        let mut first = head;
        first.ext6 = Ext6::Fragment(drawn.0);
        let mut k = 0;
        while k < plan.count {
            let frame = fragment_frame6(&first, hop.next, icmp, &body, plan, k);
            if history & (k >= removed.1) {
                let kept = sent_prefix(&frame, true, self.now);
                let _ = push_over(&mut self.sent, kept);
            }
            let _ = self.transmitted.push(frame);
            k += 1;
        }
        self.account(evicted + freed, charge);
        true
    }

    /// With the history on, how many held rows (first) and how many of
    /// `count` new packets (second) the newest `H` leave out.
    fn history_removed(&self, history: bool, count: u64) -> (u64, u64) {
        let held = self.sent.len() as u64;
        let removed = if history & (held + count > H as u64) {
            held + count - H as u64
        } else {
            0
        };
        let old = if removed < held { removed } else { held };
        (old, removed - old)
    }

    /// The storage of the oldest `n` kept sent packets.
    fn oldest_charges(&self, n: u64) -> u64 {
        let mut total = 0;
        let mut i = 0;
        while (i as u64) < n {
            if let Some(p) = self.sent.get(i) {
                total += crate::send::sent_storage(p);
            }
            i += 1;
        }
        total
    }
}

/// The fragments of `length` octets: `count` of them, each but the last
/// `chunk` octets (a multiple of eight), the last the rest.
#[derive(Clone, Copy)]
struct Plan6 {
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

/// RFC 8200 4.5 (`IpSpec.plan6`): the fragments of `length` octets at
/// EMTU_S `emtu`, as few as there can be. Each but the last carries
/// `chunk`, the largest multiple of eight that fits after the IPv6 and
/// Fragment headers; the last carries the rest, up to all that fits, so
/// `count` is 1 when `length` fits one fragment and otherwise 1 + the
/// chunks the rest needs. None when no fragment carries eight octets,
/// there is nothing to send, or the first fragment cannot hold the
/// upper-layer header's `needs` octets.
fn plan6(emtu: u64, length: u64, needs: u64) -> Option<Plan6> {
    if emtu <= FRAGMENT_HEADERS {
        return None;
    }
    let last_room = emtu - FRAGMENT_HEADERS;
    let chunk = last_room / 8 * 8;
    if (chunk < 8) | (length == 0) {
        return None;
    }
    let count = if length <= last_room {
        1
    } else {
        1 + (length - last_room).div_ceil(chunk)
    };
    let first_len = if count == 1 { length } else { chunk };
    if first_len < needs {
        return None;
    }
    Some(Plan6 {
        length,
        chunk,
        count,
    })
}

/// Fragment `k` of `plan`: the IPv6 and Fragment headers of `first` with
/// this fragment's Payload Length, offset and M flag, the ICMP header in
/// the first, then its range of `body`.
fn fragment_frame6<B: Clone>(
    first: &Head,
    next: Address,
    icmp: Option<[u8; 8]>,
    body: &Held<B>,
    plan: Plan6,
    k: u64,
) -> Frame<B> {
    let start = plan.start(k);
    let end = plan.end(k);
    let more = k + 1 < plan.count;
    let (source, destination) = match (first.source, first.destination) {
        (Address::V6(s), Address::V6(d)) => (s, d),
        _ => (0, 0),
    };
    let mut head = [0u8; 72];
    let mut head_len = write_head6(
        &mut head,
        first,
        source,
        destination,
        (end - start) as usize,
    );
    let flags = if more { 1u16 } else { 0 };
    put16(&mut head, 42, (start as u16 & 0xfff8) | flags);
    let lead = match icmp {
        Some(_) => 8u64,
        None => 0,
    };
    if let Some(bytes) = icmp {
        if k == 0 {
            let mut i = 0;
            while i < 8 {
                head[head_len + i] = bytes[i];
                i += 1;
            }
            head_len += 8;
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
