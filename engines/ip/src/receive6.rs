//! Received IPv6 packets (RFC 8200 3, 4; RFC 4443) and the ICMPv6 messages
//! they carry. The header walk is `walk6.rs`; the Fragment header is
//! `reassembly6.rs`.
//!
//! A packet is walked in a loop. A Fragment header of a whole packet goes
//! on with the header after it; a reassembly that completes goes on with
//! the rebuilt packet.

use fictionet_interface_datagrams::{LinkCast, Up, Upward};

use crate::engine::{Arrived, Ip, Memory};
use crate::errors::Report;
use crate::receive::icmp_checksum_ok;
use crate::walk6::{Order, Walk, error_limit6, payload_length6};
use crate::wire::{be128, byte_at};

/// Where the walk of a packet stands: the packet's length, the Next Header
/// to read, where its header starts and the octet that named it, whether it
/// is straight after the IPv6 header, whether the packet came as a link
/// multicast, and whether a Fragment header was passed.
#[derive(Clone, Copy)]
pub(crate) struct Walking {
    pub(crate) limit: usize,
    pub(crate) nh: u8,
    pub(crate) position: usize,
    pub(crate) field: usize,
    pub(crate) order: Order,
    pub(crate) group: bool,
    pub(crate) fragmented: bool,
}

/// What a header of the walk leaves: nothing more to do, or a packet to go
/// on with.
pub(crate) enum Next6<B> {
    Done,
    Again { packet: B, at: Walking },
}

/// RFC 4443 2.4: the ICMPv6 types taken besides Neighbor Discovery: every
/// error type, Echo, and the Multicast Listener messages.
const fn known_icmp6(kind: u8) -> bool {
    if kind < 128 {
        return true;
    }
    (kind == 128) | (kind == 129) | (kind == 130) | (kind == 131) | (kind == 132) | (kind == 143)
}

impl<M: Memory> Ip<M> {
    /// One received IPv6 packet, `group` when it came as a link multicast or
    /// broadcast. The caller checked room for what it makes.
    pub(crate) fn packet6(&mut self, packet: M::Packet, group: bool) {
        if self.ipv6_disabled {
            return;
        }
        let p = packet.as_ref();
        if p.len() < 40 {
            return;
        }
        if p[0] >> 4 != 6 {
            return;
        }
        let length = payload_length6(p);
        if length > p.len() - 40 {
            return;
        }
        let limit = 40 + length;
        if !self.addressed6(be128(p, 8), be128(p, 24)) {
            return;
        }
        let at = Walking {
            limit,
            nh: p[6],
            position: 40,
            field: 6,
            order: Order::First,
            group,
            fragmented: false,
        };
        let mut current = packet;
        let mut here = at;
        loop {
            match self.step6(current, here) {
                Next6::Done => return,
                Next6::Again { packet, at } => {
                    current = packet;
                    here = at;
                }
            }
        }
    }

    /// One header of the walk and what it leads to.
    fn step6(&mut self, packet: M::Packet, at: Walking) -> Next6<M::Packet> {
        let walked = self.config.walk6(
            packet.as_ref(),
            at.limit,
            at.nh,
            at.position,
            at.field,
            at.order,
        );
        match walked {
            Walk::Upper { protocol, position } => {
                self.dispatch6(packet, at, protocol, position);
                Next6::Done
            }
            Walk::Fragment { position, field } => self.fragment6(packet, at, position, field),
            Walk::Problem {
                code,
                pointer,
                exempt,
            } => {
                self.problem6(&packet, at, code, pointer, exempt);
                Next6::Done
            }
            Walk::NoNext => Next6::Done,
            Walk::Discard => Next6::Done,
            Walk::Truncated => Next6::Done,
        }
    }

    /// The packet is discarded with a Parameter Problem of `code` at
    /// `pointer` when RFC 4443 2.4(e) allows; the report quotes the packet up
    /// to its error limit.
    pub(crate) fn problem6(
        &mut self,
        packet: &M::Packet,
        at: Walking,
        code: u8,
        pointer: usize,
        exempt: bool,
    ) {
        let p = packet.as_ref();
        let limit = error_limit6(p, at.limit);
        if !self.may_report6(p, limit, at.group, exempt) {
            return;
        }
        self.report(
            Report {
                ipv6: true,
                kind: 4,
                code,
                pointer: pointer as u32,
            },
            &p[..limit],
        );
    }

    /// An upper-layer header with `protocol` at `position`: ICMPv6 to IP's
    /// own processing, any other to its protocol (`IpTransport.received6`).
    fn dispatch6(&mut self, packet: M::Packet, at: Walking, protocol: u8, position: usize) {
        if protocol == 58 {
            self.icmp6(packet, at, position);
            return;
        }
        self.deliver6(packet, at, protocol, position);
    }

    /// RECV: the packet goes up to `protocol` with its record
    /// (`IpTransport.received6`).
    fn deliver6(&mut self, packet: M::Packet, at: Walking, protocol: u8, position: usize) {
        let p = packet.as_ref();
        let limit = error_limit6(p, at.limit);
        let reportable = if limit == at.limit {
            self.may_report6_at(p, protocol, position, limit, at.group)
        } else {
            self.may_report6(p, limit, at.group, false)
        };
        self.hand_up(Up::Upward(Upward::Transport {
            protocol,
            d: Arrived {
                packet,
                start: position as u32,
                end: at.limit as u32,
                quoted: 0,
                link: if at.group {
                    LinkCast::Multicast
                } else {
                    LinkCast::Unicast
                },
                reportable,
                fragmented: at.fragmented,
            },
        }));
    }

    /// An ICMPv6 message reached by the walk (RFC 4443). Neighbor Discovery
    /// is the link's (RFC 4861): a message of its types that reaches IP
    /// failed the link's checks and is dropped (RFC 4861 6.1, 7.1). The rest
    /// must hold eight octets, be of a known type and pass the checksum;
    /// errors go to the transport their quote names, a Packet Too Big
    /// lowering the path's estimate first (RFC 8201 4), and Echo and the
    /// Multicast Listener messages to the host's ICMP part (protocol 58).
    fn icmp6(&mut self, packet: M::Packet, at: Walking, position: usize) {
        let p = packet.as_ref();
        let source = be128(p, 8);
        let destination = be128(p, 24);
        let bytes = &p[position..at.limit];
        let kind = byte_at(bytes, 0);
        if (kind >= 133) & (kind <= 137) {
            return;
        }
        if (bytes.len() < 8) | !known_icmp6(kind) {
            return;
        }
        if !icmp_checksum_ok(bytes, Some((source, destination))) {
            return;
        }
        if kind >= 128 {
            self.deliver6(packet, at, 58, position);
            return;
        }
        if (kind == 2) & self.config.discover6 {
            self.too_big6(bytes);
        }
        self.transport_error(packet, position, at.limit, at.fragmented, true);
    }
}
