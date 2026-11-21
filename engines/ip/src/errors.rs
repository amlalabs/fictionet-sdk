//! The ICMP errors IP sends about datagrams it received (RFC 792; RFC 1122
//! 3.2.2; RFC 4443 2.4, 3): Destination Unreachable, Time Exceeded and
//! Parameter Problem, and Port Unreachable when a transport hands a
//! delivery back. Each is written once into a packet of the pool: its ICMP
//! header and the quote of the datagram it is about.

use fictionet_codec::checksum;
use fictionet_codec::parse::Bytewise;
use fictionet_core::net::Address;
use fictionet_core::pool::Packets;

use crate::engine::{Ip, Memory, loopback4};
use crate::send::{Ext6, Head};
use crate::wire::{be32, be128};
use fictionet_interface_datagrams::Options4;

/// An ICMP error due to the source of a datagram: its family, type, code
/// and the value of its second word (a pointer or an MTU).
#[derive(Clone, Copy)]
pub(crate) struct Report {
    pub(crate) ipv6: bool,
    pub(crate) kind: u8,
    pub(crate) code: u8,
    pub(crate) pointer: u32,
}

/// The second word of an error's ICMP header (RFC 792; RFC 1191 4; RFC 4443
/// 3), and its type: a kind with no format of its own is a Parameter
/// Problem.
const fn second_word(r: &Report) -> (u8, u32) {
    if r.ipv6 {
        match r.kind {
            1 | 3 => (r.kind, 0),
            // RFC 4443 3.2: the next-hop MTU.
            2 => (2, r.pointer),
            // RFC 4443 3.4: the pointer.
            _ => (4, r.pointer),
        }
    } else {
        match r.kind {
            // RFC 1191 4: Fragmentation Needed carries the next-hop MTU in
            // the low 16 bits; the other codes leave the word zero.
            3 => (3, if r.code == 4 { r.pointer & 0xffff } else { 0 }),
            11 => (11, 0),
            // RFC 792: the pointer in the first octet of the second word.
            _ => (12, (r.pointer & 0xff) << 24),
        }
    }
}

/// How much of the invoking datagram of `length` octets an error quotes:
/// IPv6 as much as fits the minimum MTU (RFC 4443 2.4(c)); IPv4 the
/// datagram up to 548 octets, 576 in all (RFC 1122 3.2.2; RFC 1812
/// 4.3.2.3), at least its header and eight data octets (RFC 792).
pub(crate) const fn quote_length(ipv6: bool, length: usize) -> usize {
    let cap = if ipv6 { 1232 } else { 548 };
    if length < cap { length } else { cap }
}

/// The error `r` from `source` to `destination` quoting `invoking`, as an
/// ICMP message in a packet of `packets`: the type, the code, the Internet
/// checksum of the whole message (behind the IPv6 pseudo-header, RFC 4443
/// 2.3), the second word, then the quote. None when the pool has no slot.
pub(crate) fn build_error<P: Packets>(
    packets: &mut P,
    r: &Report,
    source: &Address,
    destination: &Address,
    invoking: &[u8],
) -> Option<P::Packet> {
    let quoted = quote_length(r.ipv6, invoking.len());
    let size = 8 + quoted;
    let Some(mut packet) = packets.take(size) else {
        return None;
    };
    let (kind, rest) = second_word(r);
    let out: &mut [u8] = packet.as_mut();
    if out.len() < size {
        return None;
    }
    out[0] = kind;
    out[1] = r.code;
    out[2] = 0;
    out[3] = 0;
    out[4] = (rest >> 24) as u8;
    out[5] = (rest >> 16) as u8;
    out[6] = (rest >> 8) as u8;
    out[7] = rest as u8;
    out[8..size].copy_from_slice(&invoking[..quoted]);
    let mut sum = checksum::Internet::new();
    if let (Address::V6(s), Address::V6(d)) = (source, destination) {
        let mut pseudo = [0u8; 40];
        let mut i = 0;
        while i < 16 {
            pseudo[i] = (*s >> (120 - 8 * i)) as u8;
            pseudo[16 + i] = (*d >> (120 - 8 * i)) as u8;
            i += 1;
        }
        let length = size as u32;
        pseudo[32] = (length >> 24) as u8;
        pseudo[33] = (length >> 16) as u8;
        pseudo[34] = (length >> 8) as u8;
        pseudo[35] = length as u8;
        pseudo[39] = 58;
        sum.run(&pseudo);
    }
    sum.run(&out[..size]);
    let value = sum.value();
    out[2] = (value >> 8) as u8;
    out[3] = value as u8;
    Some(packet)
}

impl<P: Packets, M: Memory<Packet = P::Packet>> Ip<P, M> {
    /// Where an error about the datagram `invoking` goes, from where: to its
    /// source, from the host's first address (IPv4), or for IPv6 from the
    /// address the datagram went to when that is the host's own unicast
    /// address, else the host's first source address (RFC 4443 2.2). None
    /// when the error may not go: no source, a rate limit spent (RFC 4443
    /// 2.4(f): every IPv6 error spends a token), Destination Unreachable
    /// turned off for IPv6, or a destination that is {0, ..} or loopback.
    pub(crate) fn error_ends(&self, r: &Report, invoking: &[u8]) -> Option<(Address, Address)> {
        if r.ipv6 {
            if (r.kind == 1) & !self.config.unreachable6 {
                return None;
            }
            if self.error_credit < 1000 {
                return None;
            }
            let invoked = be128(invoking, 24);
            let source = if self.addresses.own(invoked) & !self.addresses.anycast(invoked) {
                if self.addresses.source(invoked) {
                    invoked
                } else {
                    return None;
                }
            } else {
                match self.addresses.first_source() {
                    Some(a) => a,
                    None => return None,
                }
            };
            return Some((Address::V6(source), Address::V6(be128(invoking, 8))));
        }
        let Some(source) = self.config.first_local4() else {
            return None;
        };
        let destination = be32(invoking, 12);
        if (destination >> 24 == 0) | loopback4(destination) {
            return None;
        }
        Some((Address::V4(source), Address::V4(destination)))
    }

    /// Sends the error message `message` from `source` to `destination`:
    /// whole when it fits, an IPv4 one in fragments when it does not (RFC
    /// 1122 3.2.2 lets an error be up to 576 octets, above some links' MTU).
    /// An IPv6 error spends a token of the rate limit. Dropped when it has no
    /// next hop or no room: errors may be dropped (RFC 1122 3.2.2).
    pub(crate) fn send_error(
        &mut self,
        ipv6: bool,
        source: Address,
        destination: Address,
        message: P::Packet,
    ) {
        let size = message.as_ref().len() as u64;
        let whole = match (source, destination) {
            (Address::V4(s), Address::V4(d)) => 20 + size <= self.emtu_s4(s, d, 0),
            (Address::V6(s), Address::V6(d)) => 40 + size <= self.emtu_s6(s, d),
            _ => return,
        };
        let id = if ipv6 | !whole {
            Some(0)
        } else {
            match self.draw_id(&source, &destination, 1) {
                Some(id) => Some(id as u16),
                None => None,
            }
        };
        let Some(id) = id else {
            return;
        };
        let head = Head {
            source,
            destination,
            protocol: if ipv6 { 58 } else { 1 },
            tos: 0,
            hop_limit: if ipv6 { self.hop_limit } else { self.ttl },
            dont_fragment: ipv6,
            id,
            options: Options4::NONE,
            ext6: Ext6::None,
        };
        let Some(hop) = self.next_hop(&source, &destination, 0) else {
            return;
        };
        let sent = if whole {
            self.transmit(&head, message, hop).is_ok()
        } else {
            self.fragments4(&head, message, hop).is_ok()
        };
        if sent & ipv6 {
            self.error_credit -= 1000;
        }
    }

    /// The error `r` about the datagram `invoking`, when it may go.
    pub(crate) fn report(&mut self, r: Report, invoking: &[u8]) {
        let Some((source, destination)) = self.error_ends(&r, invoking) else {
            return;
        };
        let Some(message) = build_error(&mut self.packets, &r, &source, &destination, invoking)
        else {
            return;
        };
        self.send_error(r.ipv6, source, destination, message);
    }

    /// `min(full, credit + elapsed * rate)` without overflow: the token
    /// bucket of RFC 4443 2.4(f), `error_rate` tokens a second up to
    /// `error_burst`, a token being 1000 here.
    pub(crate) fn refill(&self, credit: u64, elapsed: u64) -> u64 {
        let full = self.config.error_burst as u64 * 1000;
        let rate = self.config.error_rate as u64;
        if credit >= full {
            return full;
        }
        let gap = full - credit;
        if elapsed > gap / rate {
            return full;
        }
        let added = elapsed * rate;
        if added >= gap { full } else { credit + added }
    }
}
