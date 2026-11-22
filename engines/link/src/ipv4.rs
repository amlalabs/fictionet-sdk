//! IPv4 over Ethernet: received frames handed up (RFC 894; RFC 1122 2.3.3,
//! 2.4), datagrams sent to the next hop IP chose (RFC 826 Packet
//! Generation; RFC 1122 2.3.2.2), ARP received and answered (RFC 826
//! Packet Reception), and the cache flushed (RFC 1122 2.3.2.1).

use fictionet_core::Address;
use fictionet_core::pool::{Id, Packet};
use fictionet_interface_packets as packets;

use crate::memory::Memory;
use fictionet_interface_frames::Payload;
use fictionet_interface_packets::{IpInput, LinkCast};
use fictionet_proto_link::arp;

use crate::discovery::Nd;
use crate::machine::{Ipv6, Link};
use crate::rows::{Arp, Body, Resolution, Waiting};
use crate::setup::{ArpAging, Mac};
use crate::table::Key;
use crate::wire::{self, ARP, ArpPacket, BROADCAST, IPV4, IPV6};
use crate::{ALL_NODES, Frame, IpFrame, multicast_mac};

/// RFC 1122 2.4's flag: how the frame was addressed (RFC 1812 3.2).
const fn cast(dst: Mac) -> LinkCast {
    if dst[0] == 0xff
        && dst[1] == 0xff
        && dst[2] == 0xff
        && dst[3] == 0xff
        && dst[4] == 0xff
        && dst[5] == 0xff
    {
        LinkCast::Broadcast
    } else if dst[0] & 1 != 0 {
        LinkCast::Multicast
    } else {
        LinkCast::Unicast
    }
}

/// The source of an IPv4 datagram (RFC 791 3.1).
const fn source4(bytes: &[u8]) -> u32 {
    u32::from_be_bytes([bytes[12], bytes[13], bytes[14], bytes[15]])
}

impl<M: Memory> Link<M> {
    /// Whether a frame to `dst` is for this interface: to its own address,
    /// to broadcast, or to a group it listens to: all-nodes, the
    /// solicited-node group of one of its addresses (RFC 4861 7.2.1; RFC
    /// 2464 section 7), or a group IP joined (RFC 1112 7.3).
    fn addressed(&self, dst: Mac) -> bool {
        if dst == self.config.mac || dst == BROADCAST || dst == multicast_mac(ALL_NODES) {
            return true;
        }
        if dst[0] & 1 == 0 {
            return false;
        }
        if dst[0] == 0x33 && dst[1] == 0x33 && dst[2] == 0xff {
            let low = u128::from(dst[3]) << 16 | u128::from(dst[4]) << 8 | u128::from(dst[5]);
            if self.listens(low) {
                return true;
            }
        }
        self.delivers(dst)
    }

    /// A frame from the wire.
    pub(crate) fn receive(&mut self, frame: Frame<M>) {
        if !self.addressed(frame.dst) {
            return;
        }
        let dst = frame.dst;
        match frame.payload {
            Payload::Typed { ether_type, data } => self.client(dst, ether_type, data),
            Payload::Llc { data } => self.snap(dst, data),
        }
    }

    /// An RFC 1042 packet: LLC DSAP and SSAP 170, control 3, organization
    /// code 0, then the `EtherType`. A host "SHOULD be able to receive" these
    /// (RFC 1122 2.3.3); IPv4 and ARP are taken.
    fn snap(&mut self, dst: Mac, data: M::Packet) {
        let bytes = data.as_ref();
        let len = bytes.len();
        if len < 8
            || bytes[0] != 170
            || bytes[1] != 170
            || bytes[2] != 3
            || bytes[3] != 0
            || bytes[4] != 0
            || bytes[5] != 0
        {
            return;
        }
        let ether_type = u16::from_be_bytes([bytes[6], bytes[7]]);
        if ether_type != IPV4 && ether_type != ARP {
            return;
        }
        if let Some(inner) = data.part(8, len) {
            self.client(dst, ether_type, inner);
        }
    }

    /// A frame's client data of `ether_type`.
    fn client(&mut self, dst: Mac, ether_type: u16, data: M::Packet) {
        if ether_type == ARP {
            self.receive_arp(data.as_ref());
        } else if ether_type == IPV4 {
            let link = cast(dst);
            self.give_up(packets::ToIp::Packet(IpInput::Ipv4 { bytes: data, link }));
        } else if ether_type == IPV6 {
            self.receive_ipv6(dst, data);
        }
    }

    /// An IPv6 packet: Neighbor Discovery stays in the link, the rest goes
    /// up. With IP disabled, nothing is taken (RFC 4862 5.4.5).
    fn receive_ipv6(&mut self, dst: Mac, data: M::Packet) {
        if matches!(self.ipv6, Ipv6::Disabled) {
            return;
        }
        let taken = match wire::nd_envelope(data.as_ref()) {
            Some(envelope) => self.receive_nd(data.as_ref(), &envelope),
            None => Nd::Ip,
        };
        match taken {
            Nd::Ip => {
                let multicast = dst[0] & 1 != 0;
                self.give_up(packets::ToIp::Packet(IpInput::Ipv6 {
                    bytes: data,
                    multicast,
                }));
            }
            Nd::Taken => {}
            Nd::Paused(rest) => self.park(data, rest),
        }
    }

    /// Whether `address` is one of the station's own IPv4 addresses.
    pub(crate) fn own4(&self, address: u32) -> bool {
        if let Some(first) = self.ipv4
            && first == address
        {
            return true;
        }
        self.table.find(Key::Own4(address)).is_some()
    }

    /// A datagram IP sends, to the next hop it chose, with its TOS. The TOS
    /// changes nothing on Ethernet (RFC 1122 3.2.1.6: RFC 795's link-layer
    /// mappings "SHOULD NOT be implemented"). A datagram that does not fit
    /// the link, or whose next hop is not of its version, is not sent.
    pub(crate) fn send_ip(&mut self, frame: IpFrame<M>) {
        let bytes = frame.bytes.as_ref();
        if bytes.is_empty() {
            return;
        }
        let version = bytes[0] >> 4;
        match frame.next_hop {
            Address::V4(hop) => {
                if version == 4 {
                    self.send4(u32::from_be_bytes(hop), frame.bytes);
                }
            }
            Address::V6(hop) => {
                if version == 6 {
                    self.send6(u128::from_be_bytes(hop), frame.bytes);
                }
            }
        }
    }

    /// RFC 826 Packet Generation: the translation of the next hop, or the
    /// request for it, the datagram waiting (RFC 1122 2.3.2.2). The
    /// limited broadcast address goes to the broadcast Ethernet address
    /// (RFC 894). "The link layer MUST NOT report a Destination Unreachable
    /// error to IP solely because there is no ARP cache entry for a
    /// destination" (RFC 1122 2.4): nothing is reported.
    fn send4(&mut self, hop: u32, packet: M::Packet) {
        let bytes = packet.as_ref();
        if bytes.len() < 20 || bytes.len() > 1500 {
            return;
        }
        let source = source4(bytes);
        let owned = self.own4(source);
        if hop == u32::MAX && (owned || source == 0) {
            self.send(BROADCAST, IPV4, packet);
            return;
        }
        if !owned {
            return;
        }
        let Some(id) = self.table.find(Key::Arp(hop)) else {
            self.resolve4(hop, packet);
            return;
        };
        match self.translation(id) {
            Some(mac) => {
                self.send(mac, IPV4, packet);
            }
            None => self.wait4(id, source, packet),
        }
    }

    /// The Ethernet address entry `id` translates to, when it is resolved
    /// and may be used (`ArpAging::Timeout`: until it times out); the
    /// entry is then marked used.
    fn translation(&mut self, id: Id) -> Option<Mac> {
        let now = self.now;
        let timeout = matches!(self.config.arp_aging, ArpAging::Timeout);
        let Some(row) = self.table.get_mut(id) else {
            return None;
        };
        let Body::Arp(arp) = &mut row.body else {
            return None;
        };
        if !matches!(arp.state, Resolution::Resolved) || (timeout && now >= arp.expires) {
            return None;
        }
        arp.used = now;
        Some(arp.mac)
    }

    /// Entry `id`, in place.
    fn arp_mut(&mut self, id: Id) -> Option<&mut Arp> {
        match self.table.get_mut(id) {
            Some(row) => match &mut row.body {
                Body::Arp(arp) => Some(arp),
                _ => None,
            },
            None => None,
        }
    }

    pub(crate) fn arp_entry(&self, id: Id) -> Option<&Arp> {
        match self.table.get(id) {
            Some(row) => match &row.body {
                Body::Arp(arp) => Some(arp),
                _ => None,
            },
            None => None,
        }
    }

    /// A new entry for `hop`, resolving, with `packet` waiting.
    fn resolve4(&mut self, hop: u32, packet: M::Packet) {
        if self.table.free() <= 1 {
            return;
        }
        let source = source4(packet.as_ref());
        let entry = Arp {
            address: hop,
            mac: [0; 6],
            state: Resolution::Resolving,
            expires: 0,
            polls: 0,
            quiet_until: 0,
            used: self.now,
            queue: Waiting::EMPTY,
        };
        let Some(id) = self.table.add_keyed(Body::Arp(entry)) else {
            return;
        };
        self.wait4(id, source, packet);
    }

    /// Keeps `packet` for the address of entry `id`, the latest of at most
    /// `queue_packets_max` (RFC 1122 2.3.2.2: "SHOULD save ... at least one
    /// (the latest) packet"), and asks for the address when a request may
    /// be sent.
    fn wait4(&mut self, id: Id, source: u32, packet: M::Packet) {
        let queue = match self.arp_mut(id) {
            Some(arp) => {
                arp.state = Resolution::Resolving;
                arp.queue
            }
            None => return,
        };
        let queue = self.enqueue(queue, packet);
        if let Some(arp) = self.arp_mut(id) {
            arp.queue = queue;
        }
        self.request4(id, source);
    }

    /// Puts `packet` at the tail of `queue`, dropping the oldest beyond
    /// `queue_packets_max`.
    pub(crate) fn enqueue(&mut self, mut queue: Waiting, packet: M::Packet) -> Waiting {
        while queue.len >= self.config.queue_packets_max {
            let (rest, head) = self.next_waiting(queue);
            queue = rest;
            if let Some(old) = head {
                let _ = self.table.remove(old);
            }
        }
        let Some(id) = self.table.add(Body::Waiting(packet)) else {
            return queue;
        };
        if let Some(last) = self.last_waiting(queue)
            && let Some(row) = self.table.get_mut(last)
        {
            row.chain = Some(id);
        }
        if queue.head.is_none() {
            queue.head = Some(id);
        }
        queue.len += 1;
        queue
    }

    /// The row of the newest packet in `queue`: `len - 1` links on from
    /// its head.
    fn last_waiting(&self, queue: Waiting) -> Option<Id> {
        let mut at = queue.head;
        let mut steps = 1;
        while steps < queue.len {
            at = match at {
                Some(id) => match self.table.get(id) {
                    Some(row) => row.chain,
                    None => None,
                },
                None => None,
            };
            steps += 1;
        }
        at
    }

    /// Takes the oldest packet's row out of `queue`.
    pub(crate) fn next_waiting(&self, mut queue: Waiting) -> (Waiting, Option<Id>) {
        let Some(head) = queue.head else {
            return (queue, None);
        };
        queue.head = match self.table.get(head) {
            Some(row) => row.chain,
            None => None,
        };
        queue.len -= 1;
        (queue, Some(head))
    }

    /// Drops every packet in `queue`.
    pub(crate) fn drop_queue(&mut self, mut queue: Waiting) {
        while queue.len > 0 {
            let (rest, head) = self.next_waiting(queue);
            queue = rest;
            if let Some(old) = head {
                let _ = self.table.remove(old);
            }
        }
    }

    /// Broadcasts the request for the address of entry `id` from `source`,
    /// unless one went less than `arp_request_interval_ms` ago (RFC 1122
    /// 2.3.2.1: "prevent ARP flooding"), and arms the next try.
    fn request4(&mut self, id: Id, source: u32) {
        let now = self.now;
        let next = now.saturating_add(self.config.arp_request_interval_ms);
        let (address, quiet) = match self.arp_mut(id) {
            Some(arp) => {
                let quiet = arp.quiet_until;
                if quiet <= now {
                    arp.quiet_until = next;
                }
                (arp.address, quiet)
            }
            None => return,
        };
        if quiet > now {
            self.table.arm(id, quiet);
            return;
        }
        self.send_arp(None, source, address, 1, None);
        self.table.arm(id, next);
    }

    /// Sends an ARP packet of `operation` about `target`, in the frame the
    /// ARP codec addresses: broadcast when `frame_to` is `None`, else to
    /// `frame_to`. A reply names `to` as the target's hardware address.
    fn send_arp(
        &mut self,
        frame_to: Option<Mac>,
        sender: u32,
        target: u32,
        operation: u16,
        to: Option<Mac>,
    ) {
        let Some(mut packet) = self.packet(28) else {
            return;
        };
        let target_mac = match to {
            Some(mac) => mac,
            None => self.config.arp_request_hardware,
        };
        let fields = ArpPacket {
            hardware: 1,
            protocol: IPV4,
            operation,
            sender_mac: self.config.mac,
            sender,
            target_mac,
            target,
        };
        if !wire::write_arp(&fields, packet.as_mut()) {
            return;
        }
        let frame = arp::ethernet_request(self.config.mac, frame_to, packet.as_ref());
        let dst = frame.destination;
        let src = frame.source;
        self.send_from(dst, src, arp::ETHER_TYPE, packet);
    }

    /// RFC 826 Packet Reception for Ethernet and IPv4: merge the sender's
    /// pair when it is in the table, add it when the packet is for this
    /// station, then answer a request with a unicast reply.
    fn receive_arp(&mut self, bytes: &[u8]) {
        let Some(packet) = wire::read_arp(bytes) else {
            return;
        };
        if packet.hardware != 1 || packet.protocol != IPV4 || self.ipv4.is_none() {
            return;
        }
        let found = self.table.find(Key::Arp(packet.sender));
        let known = match found {
            Some(id) => match self.arp_entry(id) {
                Some(entry) => !matches!(entry.state, Resolution::Gone),
                None => false,
            },
            None => false,
        };
        let targeted = self.own4(packet.target);
        if known || targeted {
            self.learn4(found, packet.sender, packet.sender_mac);
        }
        if targeted && packet.operation == 1 {
            let to = Some(packet.sender_mac);
            self.send_arp(to, packet.target, packet.sender, 2, to);
        }
    }

    /// The pair <`address`, `mac`> goes in the table (in entry `found` when
    /// there is one), and the packets waiting for it are sent.
    fn learn4(&mut self, found: Option<Id>, address: u32, mac: Mac) {
        let now = self.now;
        let expires = now.saturating_add(self.config.arp_timeout_ms);
        let id = if let Some(id) = found {
            id
        } else {
            let entry = Arp {
                address,
                mac,
                state: Resolution::Resolved,
                expires,
                polls: 0,
                quiet_until: 0,
                used: now,
                queue: Waiting::EMPTY,
            };
            match self.table.add_keyed(Body::Arp(entry)) {
                Some(id) => id,
                None => return,
            }
        };
        let (waiting, due) = match self.arp_mut(id) {
            Some(arp) => {
                let waiting = arp.queue;
                arp.mac = mac;
                arp.state = Resolution::Resolved;
                arp.expires = expires;
                arp.polls = 0;
                arp.queue = Waiting::EMPTY;
                (waiting, arp.used)
            }
            None => return,
        };
        if waiting.len > 0 {
            self.release(waiting, mac, IPV4);
        }
        let due = match self.config.arp_aging {
            ArpAging::Timeout | ArpAging::Poll(_) => expires,
            ArpAging::Advice => due.saturating_add(self.config.idle_retention_ms),
        };
        self.table.arm(id, due);
    }

    /// Sends every packet of `queue` to `mac` as `ether_type`, in order.
    /// An IPv6 packet goes only while its source is still the interface's
    /// (RFC 4862 5.4.5, 5.5.4).
    pub(crate) fn release(&mut self, mut queue: Waiting, mac: Mac, ether_type: u16) {
        while queue.len > 0 {
            let (rest, head) = self.next_waiting(queue);
            queue = rest;
            let Some(id) = head else {
                return;
            };
            let Some(Body::Waiting(packet)) = self.take_body(id) else {
                let _ = self.table.remove(id);
                continue;
            };
            if ether_type == IPV6 && !self.assigned(wire::source6(packet.as_ref())) {
                let _ = self.table.remove(id);
                continue;
            }
            let _ = self.table.remove(id);
            self.send(mac, ether_type, packet);
        }
    }

    /// Entry `id`'s timer.
    pub(crate) fn arp_timer(&mut self, id: Id) {
        let Some(entry) = self.arp_entry(id) else {
            return;
        };
        let state = entry.state;
        let waiting = entry.queue;
        match state {
            Resolution::Gone => self.delete4(id),
            Resolution::Resolving => {
                if waiting.len == 0 {
                    self.delete4(id);
                } else {
                    let source = self.waiting_source4(waiting);
                    self.request4(id, source);
                }
            }
            Resolution::Resolved => self.age4(id),
        }
    }

    /// The sender of a request for the packets of `queue`: the first one's
    /// source.
    fn waiting_source4(&self, queue: Waiting) -> u32 {
        if let Some(head) = queue.head
            && let Some(row) = self.table.get(head)
            && let Body::Waiting(packet) = &row.body
        {
            return source4(packet.as_ref());
        }
        match self.ipv4 {
            Some(address) => address,
            None => 0,
        }
    }

    /// A translation's timer: it times out, is polled, or is collected
    /// idle (RFC 1122 2.3.2.1).
    fn age4(&mut self, id: Id) {
        let now = self.now;
        match self.config.arp_aging {
            ArpAging::Timeout => self.delete4(id),
            ArpAging::Advice => {
                let used = match self.arp_entry(id) {
                    Some(arp) => arp.used,
                    None => return,
                };
                let idle = used.saturating_add(self.config.idle_retention_ms);
                if idle <= now {
                    self.delete4(id);
                } else {
                    self.table.arm(id, idle);
                }
            }
            ArpAging::Poll(attempts) => self.poll4(id, attempts),
        }
    }

    /// A unicast poll of entry `id`, or its deletion after `attempts`
    /// unanswered (RFC 1122 2.3.2.1 (3)).
    fn poll4(&mut self, id: Id, attempts: u8) {
        let now = self.now;
        let expires = now.saturating_add(self.config.arp_poll_interval_ms);
        let quiet = now.saturating_add(self.config.arp_request_interval_ms);
        let (mac, address) = match self.arp_mut(id) {
            Some(arp) => {
                if arp.polls >= attempts {
                    (None, arp.address)
                } else {
                    arp.polls += 1;
                    arp.quiet_until = quiet;
                    arp.expires = expires;
                    (Some(arp.mac), arp.address)
                }
            }
            None => return,
        };
        let Some(mac) = mac else {
            self.delete4(id);
            return;
        };
        let sender = match self.ipv4 {
            Some(own) => own,
            None => 0,
        };
        self.send_arp(Some(mac), sender, address, 1, None);
        self.table.arm(id, expires);
    }

    /// Deletes entry `id` and the packets waiting in it. While the next
    /// request for the address may not be sent yet, the row stays, gone,
    /// so that no request follows sooner.
    pub(crate) fn delete4(&mut self, id: Id) {
        let now = self.now;
        let (waiting, quiet) = match self.arp_mut(id) {
            Some(arp) => {
                let waiting = arp.queue;
                arp.queue = Waiting::EMPTY;
                if arp.quiet_until > now {
                    arp.state = Resolution::Gone;
                }
                (waiting, arp.quiet_until)
            }
            None => return,
        };
        self.drop_queue(waiting);
        if quiet > now {
            self.table.arm(id, quiet);
        } else {
            let _ = self.table.remove_keyed(id);
        }
    }

    /// IP's advice that delivery to `neighbor` fails: its entry is
    /// invalidated (RFC 1122 2.3.2.1 (4)); for IPv6, the neighbor is
    /// deleted and its waiting packets returned (RFC 4861 7.3.3).
    pub(crate) fn delivery_problem(&mut self, neighbor: Address) {
        match neighbor {
            Address::V4(address) => {
                if let Some(id) = self.table.find(Key::Arp(u32::from_be_bytes(address))) {
                    self.delete4(id);
                }
            }
            Address::V6(address) => {
                if let Some(id) = self.table.find(Key::Neighbor(u128::from_be_bytes(address))) {
                    self.fail_neighbor(id);
                }
            }
        }
    }
}
