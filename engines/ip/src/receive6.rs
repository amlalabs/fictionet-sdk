//! Received IPv6 packets (`Message.packet6`, `IpSpec.Receive6`,
//! `IpSpec.Dispatch6`) and the ICMPv6 messages they carry
//! (`IpSpec.IcmpAction`, IPv6). The header walk is `walk6.rs`; the
//! Fragment header is `reassembly6.rs`.
//!
//! A packet is walked in a loop. A Fragment header of a whole packet goes
//! on with the header after it; a reassembly that completes goes on with
//! the rebuilt packet. Every reassembly completed on the way is removed
//! only when the packet's last action is taken: the action is checked for
//! room with their storage freed, and when it does not fit nothing changes
//! (`Admitted.congested`).

use fictionet_codec::parse::Span;

use crate::buffer::Buffer;
use crate::engine::{Control, Delivery, IcmpOut, IcmpOutgoing, Ip, Output, Report, multicast6};
use crate::receive::icmp_checksum_ok;
use crate::types::{END, Held};
use crate::walk6::{Order, Walk, error_limit6, payload_length6};
use crate::wire::{be32, be128, byte_at};
use fictionet_core::net::Address;

/// Where the walk of a packet stands (`IpSpec.Receive6`'s arguments): the
/// packet's length, the Next Header to read, where its header starts and
/// the octet that named it, whether it is straight after the IPv6 header,
/// whether the packet came as a link multicast, and whether a Fragment
/// header was passed.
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

/// The reassembly rows completed on the way to the current packet, oldest
/// first: in the spec they are gone already (`Machine.put key none`).
#[derive(Clone, Copy)]
pub(crate) struct Released<const S: usize> {
    pub(crate) rows: [usize; S],
    pub(crate) count: usize,
}

impl<const S: usize> Released<S> {
    pub(crate) const NONE: Self = Self {
        rows: [END; S],
        count: 0,
    };

    /// The row the packet's last action frees itself: the completed
    /// reassembly when it is the only one, else `END` (with several, `lend`
    /// sets them all aside and `settle` frees them).
    pub(crate) fn alone(&self) -> usize {
        if self.count != 1 {
            return END;
        }
        if S == 0 {
            return END;
        }
        self.rows[0]
    }

    /// Whether `row` is one of them.
    pub(crate) fn holds(&self, row: usize) -> bool {
        let mut i = 0;
        let mut found = false;
        while i < self.count {
            if i < S {
                found |= self.rows[i] == row;
            }
            i += 1;
        }
        found
    }

    /// The same with `row` completed last.
    pub(crate) fn with(self, row: usize) -> Self {
        if row >= S {
            return self;
        }
        if self.count >= S {
            return self;
        }
        let mut rows = self.rows;
        rows[self.count] = row;
        Self {
            rows,
            count: self.count + 1,
        }
    }
}

/// What a header of the walk leaves: nothing more to do, or a packet to go
/// on with.
pub(crate) enum Next6<B, const S: usize> {
    Done,
    Again {
        packet: B,
        at: Walking,
        released: Released<S>,
    },
}

/// RFC 4443 2.4: the ICMPv6 types taken here besides Neighbor Discovery:
/// every error type, Echo, and the Multicast Listener messages
/// (`IpSpec.ValidIcmp`, IPv6).
fn known_icmp6(kind: u8) -> bool {
    if kind < 128 {
        return true;
    }
    (kind == 128) | (kind == 129) | (kind == 130) | (kind == 131) | (kind == 132) | (kind == 143)
}

impl<B: Buffer, const Q: usize, const S: usize, const F: usize, const H: usize> Ip<B, Q, S, F, H> {
    /// One received IPv6 packet (`Message.packet6`), `group` when it came
    /// as a link multicast. Always taken; when its result does not fit, the
    /// engine is left as it was.
    pub(crate) fn packet6(&mut self, packet: B, group: bool) -> bool {
        let p = packet.as_ref();
        // `IpSpec.WellFormed6`.
        if p.len() < 40 {
            return true;
        }
        if p[0] >> 4 != 6 {
            return true;
        }
        // By subtraction (`p.len() >= 40` above): a Jumbo Payload Length
        // near 2^32 cannot make `40 + length` pass `usize::MAX`.
        let length = payload_length6(p);
        if length > p.len() - 40 {
            return true;
        }
        let limit = 40 + length;
        if !self.addressed6(be128(p, 8), be128(p, 24)) {
            return true;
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
        self.receive6(packet, at, Released::NONE)
    }

    /// `IpSpec.Receive6` from `at`, until an action is taken or refused.
    pub(crate) fn receive6(&mut self, packet: B, at: Walking, released: Released<S>) -> bool {
        let mut current = packet;
        let mut here = at;
        let mut done = released;
        loop {
            match self.step6(current, here, &done) {
                Next6::Done => return true,
                Next6::Again {
                    packet,
                    at,
                    released,
                } => {
                    current = packet;
                    here = at;
                    done = released;
                }
            }
        }
    }

    /// One header of the walk and what it leads to.
    fn step6(&mut self, packet: B, at: Walking, released: &Released<S>) -> Next6<B, S> {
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
                let _ = self.dispatch6(packet, at, protocol, position, released);
                Next6::Done
            }
            Walk::Fragment { position, field } => {
                self.fragment6(packet, at, position, field, released)
            }
            Walk::Problem {
                code,
                pointer,
                exempt,
            } => {
                let _ = self.problem6(packet, at, code, pointer, exempt, released);
                Next6::Done
            }
            Walk::NoNext => {
                self.free_released(released);
                Next6::Done
            }
            Walk::Discard => {
                self.free_released(released);
                Next6::Done
            }
            Walk::Truncated => {
                self.free_released(released);
                Next6::Done
            }
        }
    }

    /// The packet is discarded with a Parameter Problem of `code` at
    /// `pointer` when RFC 4443 2.4(e) allows (`IpSpec.problem6`,
    /// `mayReport6`). The report quotes the packet up to its error limit.
    #[cold]
    #[inline(never)]
    pub(crate) fn problem6(
        &mut self,
        packet: B,
        at: Walking,
        code: u8,
        pointer: usize,
        exempt: bool,
        released: &Released<S>,
    ) -> bool {
        let p = packet.as_ref();
        let limit = error_limit6(p, at.limit);
        if !self.may_report6(p, limit, at.group, exempt) {
            self.free_released(released);
            return true;
        }
        let r = Report {
            ipv6: true,
            kind: 4,
            code,
            pointer: pointer as u32,
            invoking: Held {
                buf: packet,
                span: Span {
                    start: 0,
                    end: limit,
                },
            },
        };
        let lent = self.lend(released);
        let taken = self.report(r, released.alone());
        self.settle(taken, lent, released);
        taken
    }

    /// An upper-layer header with `protocol` at `position`
    /// (`IpSpec.Dispatch6`). Returns whether the result fit.
    #[inline(always)]
    fn dispatch6(
        &mut self,
        packet: B,
        at: Walking,
        protocol: u8,
        position: usize,
        released: &Released<S>,
    ) -> bool {
        let p = packet.as_ref();
        let source = be128(p, 8);
        let destination = be128(p, 24);
        let spec = self.spec_dest6(destination);
        let header = Held {
            buf: packet.clone(),
            span: Span {
                start: 0,
                end: position,
            },
        };
        let payload = Held {
            buf: packet.clone(),
            span: Span {
                start: position,
                end: at.limit,
            },
        };
        if protocol == 58 {
            let c = Control {
                source: Address::V6(source),
                destination: Address::V6(destination),
                hop_limit: byte_at(p, 7),
                fragment_header: at.fragmented,
                spec_dest: spec,
                header,
                bytes: payload,
            };
            return self.control6(c, source, destination, released);
        }
        let reportable = self.may_report6(p, error_limit6(p, at.limit), at.group, false);
        let d = Delivery {
            source: Address::V6(source),
            destination: Address::V6(destination),
            protocol,
            spec_dest: spec,
            reportable,
            header,
            payload,
            invoking: Held {
                buf: packet,
                span: Span {
                    start: 0,
                    end: at.limit,
                },
            },
        };
        if (protocol == 50) | (protocol == 51) {
            return self.emit_released(Output::Ipsec(d), released);
        }
        let lent = self.lend(released);
        let taken = self.deliver(d, released.alone());
        self.settle(taken, lent, released);
        taken
    }

    /// An ICMPv6 message reached by the walk: Neighbor Discovery to its
    /// service unless a Fragment header was passed (RFC 6980 5), else the
    /// checks of `IpSpec.ValidIcmp` and its action.
    #[cold]
    #[inline(never)]
    fn control6(
        &mut self,
        c: Control<B>,
        source: u128,
        destination: u128,
        released: &Released<S>,
    ) -> bool {
        let kind = byte_at(c.bytes.bytes(), 0);
        if (kind >= 133) & (kind <= 137) {
            if c.fragment_header {
                self.free_released(released);
                return true;
            }
            return self.emit_released(Output::Neighbor(c), released);
        }
        let valid = (c.bytes.len() >= 8) & known_icmp6(kind);
        if !valid {
            self.free_released(released);
            return true;
        }
        if !icmp_checksum_ok(c.bytes.bytes(), Some((source, destination))) {
            self.free_released(released);
            return true;
        }
        self.icmp6(c, kind, released)
    }

    /// A checked ICMPv6 message (`IpSpec.IcmpAction`, IPv6).
    fn icmp6(&mut self, c: Control<B>, kind: u8, released: &Released<S>) -> bool {
        if kind == 128 {
            return self.echo6(c, released);
        }
        if kind == 129 {
            return self.emit_released(Output::IcmpUser(c), released);
        }
        if kind < 128 {
            let lent = self.lend(released);
            // RFC 8201 4: a Packet Too Big with discovery on, after the
            // checks above (`reportReceived`).
            let taken = if (kind == 2) & self.config.discover6 {
                self.too_big6(c, released.alone())
            } else {
                self.transport_error(c, true, released.alone())
            };
            self.settle(taken, lent, released);
            return taken;
        }
        // Multicast Listener messages go to their service.
        self.emit_released(Output::Icmp(c), released)
    }

    /// RFC 4443 4.2: an Echo Reply with the request's identifier, sequence
    /// and whole data, from the address the request went to, or for a
    /// multicast or anycast request from a unicast address of this node
    /// (`IcmpAction.echo6`, `EchoSource6`). None to an unspecified or
    /// loopback source (`echo6NoDestination`).
    fn echo6(&mut self, c: Control<B>, released: &Released<S>) -> bool {
        let sender = match c.source {
            Address::V6(a) => a,
            Address::V4(_) => 0,
        };
        let to = match c.destination {
            Address::V6(a) => a,
            Address::V4(_) => 0,
        };
        if (sender == 0) | (sender == crate::config::LOOPBACK6) {
            self.free_released(released);
            return true;
        }
        let source = if multicast6(to) | self.config.anycast6(to) {
            match crate::config::first_source6(&self.config) {
                Some(a) => a,
                None => {
                    self.free_released(released);
                    return true;
                }
            }
        } else {
            to
        };
        let id_sequence = be32(c.bytes.bytes(), 4);
        let data = Held {
            buf: c.bytes.buf.clone(),
            span: Span {
                start: c.bytes.span.start + 8,
                end: c.bytes.span.end,
            },
        };
        let o = IcmpOutgoing {
            source: Address::V6(source),
            destination: Address::V6(sender),
            tos: 0,
            hop_limit: self.hop_limit,
            options: Held {
                buf: c.bytes.buf,
                span: Span { start: 0, end: 0 },
            },
            message: IcmpOut {
                kind: 129,
                code: 0,
                rest: id_sequence,
                data,
            },
            fragment: true,
        };
        let lent = self.lend(released);
        let taken = self.outgoing(o, released.alone());
        self.settle(taken, lent, released);
        taken
    }

    /// Queues `o` for the upper layer with every completed reassembly
    /// removed, when that fits.
    fn emit_released(&mut self, o: Output<B>, released: &Released<S>) -> bool {
        let lent = self.lend(released);
        let taken = self.emit_freeing(o, released.alone());
        self.settle(taken, lent, released);
        taken
    }

    /// Removes every completed reassembly (`Machine.put key none`).
    pub(crate) fn free_released(&mut self, released: &Released<S>) {
        let mut i = 0;
        while i < released.count {
            if i < S {
                self.free_slot(released.rows[i]);
            }
            i += 1;
        }
    }

    /// The storage of every completed reassembly.
    pub(crate) fn released_charge(&self, released: &Released<S>) -> u64 {
        let mut i = 0;
        let mut charge = 0;
        while i < released.count {
            if i < S {
                charge += self.slot_charge(released.rows[i]);
            }
            i += 1;
        }
        charge
    }

    /// Before the packet's last action, with two or more completed
    /// reassemblies (the action then frees no row, `alone`): their storage
    /// is counted as freed already, so the action's room check sees the
    /// engine the spec sees. Returns the octets set aside.
    fn lend(&mut self, released: &Released<S>) -> u64 {
        if released.count < 2 {
            return 0;
        }
        let all = self.released_charge(released);
        self.storage -= all;
        all
    }

    /// After that action. Refused: the storage set aside is counted again.
    /// Taken: the completed reassemblies go, in the order `free_released`
    /// frees them, and the storage stays as the action left it, which
    /// counts them freed already (`free_released` runs on exactly the
    /// octets set aside, so nothing is added past the budget on the way).
    fn settle(&mut self, taken: bool, lent: u64, released: &Released<S>) {
        if released.count < 2 {
            return;
        }
        if !taken {
            self.storage += lent;
            return;
        }
        let counted = self.storage;
        self.storage = lent;
        self.free_released(released);
        self.storage = counted;
    }
}
