//! The engine as a machine of a stack: what it takes from the link and
//! from the transports above it (through a demux, which stamps each request
//! with the number of the protocol that sent it), what it gives each way,
//! when it has room, and when it next has work.
//!
//! The engine takes an input only when its queues have room for everything
//! that input can make: a received packet makes at most two items up (a
//! Path MTU notice and the error that caused it) or one down (an ICMP
//! error); a request makes one item up and as many down as its fragments.
//! The wake is the first reassembly to time out or the first Path MTU
//! estimate to age; with neither, none.

use fictionet_codec::parse::Span;
use fictionet_core::net::Address;
use fictionet_core::pool::Packets;
use fictionet_core::{Down, Holds, Outgoing, Room, SM, Source, Time, Up, Wake};
use fictionet_interface_datagrams::{Control, PortUnreachable, Request as Asked};
use fictionet_interface_packets::{AddressUnreachable, IpInput, ToIp};

use crate::engine::{Downward, Incoming, Ip, Memory, Request, Upward as Item};
use crate::errors::{Report, build_error, quote_length};
use crate::wire::byte_at;

impl<P: Packets, M: Memory<Packet = P::Packet>> Ip<P, M> {
    /// Moves the clock to `now` when it is behind: the error tokens refill,
    /// timed-out reassemblies go, sent packets past their life are
    /// released, and due aging notices go up. Returns whether it moved.
    pub fn advance(&mut self, now: u64) -> bool {
        if now <= self.now {
            return false;
        }
        let elapsed = now - self.now;
        self.error_credit = self.refill(self.error_credit, elapsed);
        self.now = now;
        self.expire_slots(now);
        self.expire_sent();
        self.announce_aging(now);
        true
    }

    /// Whether the queues have room for what any input from the link makes.
    #[must_use]
    pub fn room_below(&self) -> bool {
        (self.up.free() >= 2) & (self.down.free() >= 1)
    }

    /// Whether the queues have room for what the request `r` makes: one item
    /// up, and the frames of a send (at most the link queue's rows).
    #[must_use]
    pub fn room_for_request(&self, r: &Request<P::Packet>) -> bool {
        if self.up.free() < 1 {
            return false;
        }
        let frames = match r {
            Asked::Send(s) => self.send_frames(s),
            Asked::Probe { .. } => 1,
            Asked::PortUnreachable(_) => 1,
            Asked::Query(_) => 1,
            Asked::Install { .. } => 1,
            Asked::Withdraw(_) => 1,
            Asked::ProbeSucceeded { .. } => 0,
            Asked::SetTtl(_) => 0,
            Asked::SetHopLimit(_) => 0,
            Asked::Redirect { .. } => 0,
        };
        self.down.free() >= frames
    }

    /// The frames a SEND may make; more than the link queue holds when it
    /// must wait: RFC 6864 4.3, a non-atomic datagram waits while its
    /// tuple's Identifications are spent for this MDL (`ids.rs`). A
    /// fragmented IPv6 packet takes one too (RFC 8200 4.5).
    fn send_frames(&self, s: &crate::engine::Send<P::Packet>) -> usize {
        let length = s.payload.as_ref().len();
        let ipv6 = s.destination.is_v6();
        let fragment6 = ipv6 & (length + 40 > 1280);
        let atomic = s.dont_fragment | (ipv6 & !fragment6);
        let protocol = if ipv6 { 44 } else { s.protocol };
        if !atomic & !self.id_ready(&s.source, &s.destination, protocol) {
            return usize::MAX;
        }
        self.frames_needed(length, ipv6)
    }

    /// Whether the queues have room for any request: one item up and the
    /// frames of the largest datagram either family sends in fragments.
    #[must_use]
    pub fn room_above(&self) -> bool {
        let four = self.frames_needed(65535, false);
        let six = self.frames_needed(65535, true);
        let most = if four > six { four } else { six };
        (self.up.free() >= 1) & (self.down.free() >= most)
    }

    /// The frames a send of `length` octets can make: one when it fits the
    /// first hop whole, else its fragments at the first hop's MTU (a path's
    /// estimate is never above it), at most the link queue's rows.
    fn frames_needed(&self, length: usize, ipv6: bool) -> usize {
        let mtu = if ipv6 {
            self.config.mtu6 as usize
        } else {
            self.config.mtu4 as usize
        };
        let header = if ipv6 { 48 } else { 60 };
        if length + header <= mtu {
            return 1;
        }
        let room = if mtu > header {
            (mtu - header) / 8 * 8
        } else {
            8
        };
        let room = if room < 8 { 8 } else { room };
        let count = length.div_ceil(room) + 1;
        if count < self.down.capacity() {
            count
        } else {
            self.down.capacity()
        }
    }

    /// One item from the link. The caller checked `room_below`.
    #[inline(always)]
    pub fn from_link(&mut self, item: Incoming<P::Packet>) {
        match item {
            ToIp::Packet(IpInput::Ipv4 { bytes, link }) => self.packet4(bytes, link),
            ToIp::Packet(IpInput::Ipv6 { bytes, multicast }) => self.packet6(bytes, multicast),
            ToIp::Packet(IpInput::Failure(failure)) => self.link_failure(&failure),
            ToIp::Address(report) => self.address_report(report),
            ToIp::Unreachable(u) => self.address_unreachable(u),
            ToIp::Parameters(l) => self.link_parameters(l),
        }
    }

    /// One request of the protocol numbered `protocol`. The caller checked
    /// room for it.
    #[inline(always)]
    pub fn request(&mut self, protocol: u8, r: Request<P::Packet>) {
        match r {
            Asked::Send(s) => self.send(protocol, s),
            Asked::Probe { send: asked, mtu } => self.probe(protocol, asked, mtu),
            Asked::ProbeSucceeded {
                source,
                destination,
                tos,
                mtu,
            } => self.probe_succeeded(protocol, source, destination, tos, mtu),
            Asked::PortUnreachable(PortUnreachable { datagram }) => self.unreachable(datagram),
            Asked::Query(q) => self.query(protocol, q),
            Asked::SetTtl(v) => self.set_ttl(protocol, v),
            Asked::SetHopLimit(v) => self.set_hop_limit(protocol, v),
            Asked::Redirect {
                sender,
                destination,
                tos,
                gateway,
            } => self.redirect(sender, destination, tos, gateway),
            Asked::Install {
                address,
                anycast,
                preferred_lifetime,
                valid_lifetime,
            } => self.install(address, anycast, preferred_lifetime, valid_lifetime),
            Asked::Withdraw(address) => self.withdraw(address),
        }
    }

    /// A packet the link could not send because resolution of its next hop
    /// failed (RFC 4861 7.2.2): the protocol that sent it learns, as if the
    /// host had received a Destination Unreachable, code 3 (Address
    /// Unreachable) for IPv6, code 1 (Host Unreachable) for IPv4, quoting it:
    /// on the originating node "an implementation is not required to
    /// actually create and send an ICMP error packet to the source, as long
    /// as the upper-layer sender is notified through an appropriate
    /// mechanism" (RFC 4861 2.1).
    fn address_unreachable(&mut self, u: AddressUnreachable<P::Packet>) {
        let w = u.packet.as_ref();
        let ipv6 = byte_at(w, 0) >> 4 == 6;
        let length = quote_length(ipv6, w.len());
        let invoking = &w[..length];
        let (source, destination) = if ipv6 {
            (
                Address::V6(crate::wire::be128(invoking, 8)),
                Address::V6(crate::wire::be128(invoking, 8)),
            )
        } else {
            (
                Address::V4(crate::wire::be32(invoking, 12)),
                Address::V4(crate::wire::be32(invoking, 12)),
            )
        };
        let r = Report {
            ipv6,
            kind: if ipv6 { 1 } else { 3 },
            code: if ipv6 { 3 } else { 1 },
            pointer: 0,
        };
        let Some(message) = build_error(&mut self.packets, &r, &source, &destination, invoking)
        else {
            return;
        };
        let size = message.as_ref().len();
        let control = Control {
            source,
            destination,
            hop_limit: if ipv6 { self.hop_limit } else { self.ttl },
            fragment_header: false,
            header: Span { start: 0, end: 0 },
            spec_dest: Some(destination),
            bytes: Span {
                start: 0,
                end: size,
            },
        };
        self.transport_error(message, control, ipv6);
    }

    /// Whether the queues have room for the request `inputs` shows next, or
    /// for any request when it shows none.
    fn fits_front<I: Source<Down<Outgoing<Request<P::Packet>>>>>(&self, inputs: &I) -> bool {
        match inputs.front() {
            Some(Down(Outgoing::Stamped(_, r))) => self.room_for_request(r),
            Some(Down(Outgoing::Unclaimed(_))) => true,
            None => self.room_above(),
        }
    }

    /// The engine's next moment of work with no input: the first reassembly
    /// to time out or the first estimate to age.
    #[must_use]
    pub fn deadline(&self) -> Option<Time> {
        let slots = self.slots_due();
        let aging = self.aging_due();
        let first = match (slots, aging) {
            (Some(a), Some(b)) => Some(if a < b { a } else { b }),
            (Some(a), None) => Some(a),
            (None, b) => b,
        };
        match first {
            Some(t) => Some(Time(t)),
            None => None,
        }
    }
}

/// From below: the link's items, taken while the queues have room.
impl<P: Packets, M: Memory<Packet = P::Packet>> SM<Up<Incoming<P::Packet>>> for Ip<P, M> {
    fn step<I: Source<Up<Incoming<P::Packet>>>>(
        &mut self,
        now: Time,
        inputs: &mut I,
    ) -> Option<Time> {
        let mut did = self.advance(now.0);
        while self.room_below() {
            match inputs.next() {
                Some(Up(item)) => {
                    self.from_link(item);
                    did = true;
                }
                None => break,
            }
        }
        if did { Some(now) } else { self.deadline() }
    }
}

/// From above: the demux's requests, each stamped with its protocol's
/// number, taken while the queues have room for them. A number no route
/// claimed (`Outgoing::Unclaimed`) needs nothing of IP: it answered that
/// protocol's datagrams already, from its configuration.
impl<P: Packets, M: Memory<Packet = P::Packet>> SM<Down<Outgoing<Request<P::Packet>>>>
    for Ip<P, M>
{
    fn step<I: Source<Down<Outgoing<Request<P::Packet>>>>>(
        &mut self,
        now: Time,
        inputs: &mut I,
    ) -> Option<Time> {
        let mut did = self.advance(now.0);
        loop {
            let fits = self.fits_front(inputs);
            if !fits {
                break;
            }
            match inputs.next() {
                Some(Down(Outgoing::Stamped(protocol, r))) => {
                    self.request(protocol, r);
                    did = true;
                }
                Some(Down(Outgoing::Unclaimed(_))) => did = true,
                None => break,
            }
        }
        if did { Some(now) } else { self.deadline() }
    }
}

/// Upward: the upper queue, oldest first.
impl<P: Packets, M: Memory<Packet = P::Packet>> Source<Up<Item<P::Packet>>> for Ip<P, M> {
    fn next(&mut self) -> Option<Up<Item<P::Packet>>> {
        match self.up.pop() {
            Some(item) => Some(Up(item)),
            None => None,
        }
    }
}

/// Downward: the link queue, oldest first.
impl<P: Packets, M: Memory<Packet = P::Packet>> Source<Down<Downward<P::Packet>>> for Ip<P, M> {
    fn next(&mut self) -> Option<Down<Downward<P::Packet>>> {
        match self.down.pop() {
            Some(item) => Some(Down(item)),
            None => None,
        }
    }
}

impl<P: Packets, M: Memory<Packet = P::Packet>> Holds<Up<Item<P::Packet>>> for Ip<P, M> {
    fn holds(&self) -> bool {
        !self.up.is_empty()
    }
}

impl<P: Packets, M: Memory<Packet = P::Packet>> Holds<Down<Downward<P::Packet>>> for Ip<P, M> {
    fn holds(&self) -> bool {
        !self.down.is_empty()
    }
}

impl<P: Packets, M: Memory<Packet = P::Packet>> Room<Up<Incoming<P::Packet>>> for Ip<P, M> {
    fn room(&self) -> bool {
        self.room_below()
    }
}

impl<P: Packets, M: Memory<Packet = P::Packet>> Room<Down<Outgoing<Request<P::Packet>>>>
    for Ip<P, M>
{
    fn room(&self) -> bool {
        self.room_above()
    }

    fn room_for(&self, item: &Down<Outgoing<Request<P::Packet>>>) -> bool {
        match &item.0 {
            Outgoing::Stamped(_, r) => self.room_for_request(r),
            Outgoing::Unclaimed(_) => true,
        }
    }
}

impl<P: Packets, M: Memory<Packet = P::Packet>> Wake for Ip<P, M> {
    fn wake(&self) -> Option<Time> {
        self.deadline()
    }
}
