//! IPv6 over Ethernet: the Neighbor Cache (RFC 4861 5.1, 7.3), address
//! resolution (7.2.2), Neighbor Unreachability Detection (7.3.3), the
//! Destination Cache (5.2), and packets sent to the next hop IP chose
//! (RFC 2464 section 3).

use fictionet_core::net::Address;
use fictionet_core::pool::Id;
use fictionet_interface_packets as packets;

use crate::memory::Memory;
use fictionet_interface_packets::AddressUnreachable;
use fictionet_proto_link::ndp;

use crate::machine::{Ipv6, Link, Need};
use crate::rows::{Body, Destination, Neighbor, Nud, Waiting};
use crate::setup::Mac;
use crate::table::Key;
use crate::wire::{self, IPV6};
use crate::{is_multicast, multicast_mac, solicited_node};

/// `MAX_MULTICAST_SOLICIT` and `MAX_UNICAST_SOLICIT` (RFC 4861 10).
const SOLICITATIONS_MAX: u8 = 3;
/// How a packet goes through a Neighbor Cache entry.
enum Path {
    /// To this address; with the end of DELAY to arm, when it began.
    Send(Mac, Option<u64>),
    /// Into the entry's queue, which is this.
    Wait(Waiting),
    /// The entry is gone: resolve the neighbor anew.
    Resolve,
}

/// `DELAY_FIRST_PROBE_TIME` (RFC 4861 10).
const DELAY_FIRST_PROBE_MS: u64 = 5000;

impl<M: Memory> Link<M> {
    pub(crate) fn neighbor(&self, id: Id) -> Option<Neighbor> {
        match self.table.get(id) {
            Some(row) => match &row.body {
                Body::Neighbor(n) => Some(*n),
                _ => None,
            },
            None => None,
        }
    }

    pub(crate) fn set_neighbor(&mut self, id: Id, entry: Neighbor) {
        if let Some(row) = self.table.get_mut(id)
            && let Body::Neighbor(n) = &mut row.body
        {
            *n = entry;
        }
    }

    /// The live entry of `address`, if there is one.
    pub(crate) fn find_neighbor(&self, address: u128) -> Option<(Id, Neighbor)> {
        let Some(id) = self.table.find(Key::Neighbor(address)) else {
            return None;
        };
        match self.neighbor(id) {
            Some(n) => {
                if matches!(n.state, Nud::Gone) {
                    None
                } else {
                    Some((id, n))
                }
            }
            None => None,
        }
    }

    /// Whether an entry is REACHABLE: confirmed within `ReachableTime` (RFC
    /// 4861 7.3.2). Once that time passes, the entry is STALE.
    const fn reachable(&self, n: &Neighbor) -> bool {
        matches!(n.state, Nud::Reachable)
            && self.now < n.confirmed.saturating_add(self.reachable_ms)
    }

    /// An IPv6 packet IP sends to the next hop `hop` (RFC 4861 5.2: "the
    /// sender ... uses the Neighbor Cache"). One larger than the link MTU
    /// is not sent (RFC 2464 2).
    pub(crate) fn send6(&mut self, hop: u128, packet: M::Packet) {
        if matches!(self.ipv6, Ipv6::Disabled) {
            return;
        }
        let bytes = packet.as_ref();
        if bytes.len() < 40 || bytes.len() > usize::from(self.mtu) {
            return;
        }
        let destination = wire::destination6(bytes);
        self.note_destination(destination, hop);
        self.deliver(hop, packet);
    }

    /// Sends `packet` to the neighbor `hop`, resolving its address first
    /// when needed. A multicast destination maps to its group address (RFC
    /// 2464 section 7); "address resolution is never performed on multicast
    /// addresses" (RFC 4861 7.2).
    pub(crate) fn deliver(&mut self, hop: u128, packet: M::Packet) {
        let destination = wire::destination6(packet.as_ref());
        if is_multicast(destination) {
            self.send(multicast_mac(destination), IPV6, packet);
            return;
        }
        if hop == 0 || is_multicast(hop) {
            return;
        }
        let Some(id) = self.table.find(Key::Neighbor(hop)) else {
            self.resolve6(hop, destination, packet);
            return;
        };
        match self.through_entry(id) {
            Path::Send(mac, delay) => {
                if let Some(due) = delay {
                    self.table.arm(id, due);
                }
                self.send(mac, IPV6, packet);
            }
            Path::Wait(queue) => {
                let queue = self.enqueue(queue, packet);
                if let Some(n) = self.neighbor_mut(id) {
                    n.queue = queue;
                }
            }
            Path::Resolve => self.resolve6(hop, destination, packet),
        }
    }

    /// Entry `id`, in place.
    fn neighbor_mut(&mut self, id: Id) -> Option<&mut Neighbor> {
        match self.table.get_mut(id) {
            Some(row) => match &mut row.body {
                Body::Neighbor(n) => Some(n),
                _ => None,
            },
            None => None,
        }
    }

    /// The way a packet goes through entry `id`, which is marked used: to
    /// its address, into its queue while INCOMPLETE, or by a new
    /// resolution when it is gone. A STALE entry goes to DELAY (RFC 4861
    /// 7.3.3: "the first time a node sends a packet to a neighbor whose
    /// entry is STALE, the sender changes the state to DELAY"), whose end
    /// is then to be armed.
    fn through_entry(&mut self, id: Id) -> Path {
        let now = self.now;
        let reachable_ms = self.reachable_ms;
        let Some(n) = self.neighbor_mut(id) else {
            return Path::Resolve;
        };
        match n.state {
            Nud::Gone => Path::Resolve,
            Nud::Incomplete => {
                n.used = now;
                Path::Wait(n.queue)
            }
            Nud::Reachable | Nud::Stale | Nud::Delay | Nud::Probe => {
                n.used = now;
                let lapsed = matches!(n.state, Nud::Reachable)
                    && now >= n.confirmed.saturating_add(reachable_ms);
                if matches!(n.state, Nud::Stale) || lapsed {
                    n.state = Nud::Delay;
                    n.due = now.saturating_add(DELAY_FIRST_PROBE_MS);
                    n.probes = 0;
                    return Path::Send(n.mac, Some(n.due));
                }
                Path::Send(n.mac, None)
            }
        }
    }

    /// A new INCOMPLETE entry for `hop`, `packet` waiting in it, and its
    /// first solicitation (RFC 4861 7.2.2). `IsRouter` starts true when the
    /// hop is a router or carries a packet for another destination.
    fn resolve6(&mut self, hop: u128, destination: u128, packet: M::Packet) {
        let router = hop != destination || self.is_router(hop);
        let fresh = Neighbor {
            address: hop,
            mac: [0; 6],
            state: Nud::Incomplete,
            router,
            probes: 0,
            due: self.now,
            used: self.now,
            confirmed: 0,
            quiet_until: 0,
            queue: Waiting::EMPTY,
        };
        let id = if let Some(id) = self.table.find(Key::Neighbor(hop)) {
            match self.neighbor(id) {
                Some(gone) => {
                    let mut n = fresh;
                    n.quiet_until = gone.quiet_until;
                    self.set_neighbor(id, n);
                    id
                }
                None => return,
            }
        } else {
            if self.table.free() <= 1 {
                return;
            }
            match self.table.add_keyed(Body::Neighbor(fresh)) {
                Some(id) => id,
                None => return,
            }
        };
        let Some(mut n) = self.neighbor(id) else {
            return;
        };
        n.queue = self.enqueue(n.queue, packet);
        self.set_neighbor(id, n);
        self.solicit(id);
    }

    /// The source of a solicitation: the prompting packet's source when it
    /// is assigned, otherwise any assigned address (RFC 4861 7.2.2).
    pub(crate) fn solicitation_source(&self, prompt: u128) -> Option<u128> {
        if self.assigned(prompt) {
            return Some(prompt);
        }
        self.first_assigned()
    }

    /// The next solicitation of an INCOMPLETE or PROBE entry: multicast to
    /// the solicited-node group while INCOMPLETE (RFC 4861 7.2.2), unicast
    /// while probing (7.3.3), with the Source Link-Layer Address option. No
    /// two go to one neighbor within `RetransTimer`.
    fn solicit(&mut self, id: Id) {
        let Some(mut n) = self.neighbor(id) else {
            return;
        };
        if n.quiet_until > self.now {
            n.due = n.quiet_until;
            self.set_neighbor(id, n);
            self.table.arm(id, n.due);
            return;
        }
        let probing = matches!(n.state, Nud::Probe);
        let (destination, mac) = if probing {
            (n.address, n.mac)
        } else {
            let group = solicited_node(n.address);
            (group, multicast_mac(group))
        };
        let prompt = self.waiting_source6(n.queue);
        if let Some(source) = self.solicitation_source(prompt) {
            let header = ndp::Header::NeighborSolicitation { target: n.address };
            self.send_nd(source, destination, mac, header, Some(1));
        }
        n.probes += 1;
        n.quiet_until = self.now.saturating_add(self.retrans_ms);
        n.due = n.quiet_until;
        self.set_neighbor(id, n);
        self.table.arm(id, n.due);
    }

    /// The source of the oldest packet waiting in `queue`, the one that
    /// prompted the solicitation (RFC 4861 7.2.2); zero for none.
    fn waiting_source6(&self, queue: Waiting) -> u128 {
        if let Some(head) = queue.head
            && let Some(row) = self.table.get(head)
            && let Body::Waiting(packet) = &row.body
        {
            return wire::source6(packet.as_ref());
        }
        0
    }

    /// Sends a Neighbor Discovery message from the interface to `mac`, with
    /// the station's link-layer address as option `option` (1 source, 2
    /// target) when one is named.
    pub(crate) fn send_nd(
        &mut self,
        source: u128,
        destination: u128,
        mac: Mac,
        header: ndp::Header,
        option: Option<u8>,
    ) {
        let link = match option {
            Some(kind) => Some((kind, self.config.mac)),
            None => None,
        };
        let length = wire::nd_length(&header, link.is_some());
        let Some(mut packet) = self.packet(length) else {
            return;
        };
        if wire::write_nd(source, destination, header, link, packet.as_mut()).is_some() {
            self.send(mac, IPV6, packet);
        }
    }

    /// Entry `id`'s timer: DELAY ends in PROBE; a solicitation is repeated,
    /// or the entry fails after `MAX_MULTICAST_SOLICIT` or `MAX_UNICAST_SOLICIT`
    /// of them (RFC 4861 7.2.2, 7.3.3); an idle entry is collected (5.3); a
    /// gone one ends.
    pub(crate) fn neighbor_timer(&mut self, id: Id) {
        let Some(mut n) = self.neighbor(id) else {
            return;
        };
        match n.state {
            Nud::Gone => {
                let _ = self.table.remove_keyed(id);
            }
            Nud::Delay => {
                n.state = Nud::Probe;
                n.probes = 0;
                self.set_neighbor(id, n);
                self.solicit(id);
            }
            Nud::Incomplete | Nud::Probe => {
                if n.probes >= SOLICITATIONS_MAX {
                    self.fail_neighbor(id);
                } else {
                    self.solicit(id);
                }
            }
            Nud::Reachable | Nud::Stale => {
                let idle = n.used.saturating_add(self.config.idle_retention_ms);
                if idle <= self.now {
                    self.delete_neighbor(id);
                } else {
                    self.table.arm(id, idle);
                }
            }
        }
    }

    /// The places entry `id`'s timer may fill: an Address Unreachable
    /// report for each waiting packet when resolution or probing fails, or
    /// one solicitation.
    pub(crate) fn neighbor_need(&self, id: Id) -> Need {
        let Some(n) = self.neighbor(id) else {
            return Need::NOTHING;
        };
        match n.state {
            Nud::Incomplete | Nud::Probe => {
                if n.probes >= SOLICITATIONS_MAX {
                    Need {
                        down: 0,
                        up: usize::from(n.queue.len),
                    }
                } else {
                    Need::FRAME
                }
            }
            Nud::Delay => Need::FRAME,
            Nud::Reachable | Nud::Stale | Nud::Gone => Need::NOTHING,
        }
    }

    /// Arms a REACHABLE or STALE entry's collection for when it has been
    /// idle for `idle_retention_ms`.
    pub(crate) fn arm_idle(&mut self, id: Id) {
        if let Some(n) = self.neighbor(id) {
            self.table
                .arm(id, n.used.saturating_add(self.config.idle_retention_ms));
        }
    }

    /// Address resolution or probing failed: each waiting packet goes back
    /// to IP as Address Unreachable (RFC 4861 7.2.2: "MUST return ICMP
    /// destination unreachable indications with code 3 (Address
    /// Unreachable) for each packet queued"), and the entry is deleted.
    pub(crate) fn fail_neighbor(&mut self, id: Id) {
        let Some(mut n) = self.neighbor(id) else {
            return;
        };
        let mut queue = n.queue;
        n.queue = Waiting::EMPTY;
        self.set_neighbor(id, n);
        while queue.len > 0 {
            let (rest, head) = self.next_waiting(queue);
            queue = rest;
            let Some(row) = head else {
                break;
            };
            let Some(Body::Waiting(packet)) = self.take_body(row) else {
                let _ = self.table.remove(row);
                continue;
            };
            let next_hop = Address::V6(n.address);
            let item = packets::ToIp::Unreachable(AddressUnreachable { next_hop, packet });
            let _ = self.table.remove(row);
            self.give_up(item);
        }
        self.delete_neighbor(id);
    }

    /// Deletes entry `id` and what waits in it. While a solicitation went
    /// to the neighbor less than `RetransTimer` ago, the row stays, gone, so
    /// that the next one keeps its distance.
    pub(crate) fn delete_neighbor(&mut self, id: Id) {
        let Some(mut n) = self.neighbor(id) else {
            return;
        };
        self.drop_queue(n.queue);
        if n.quiet_until > self.now {
            n.state = Nud::Gone;
            n.queue = Waiting::EMPTY;
            self.set_neighbor(id, n);
            self.table.arm(id, n.quiet_until);
            return;
        }
        let _ = self.table.remove_keyed(id);
    }

    /// Upper-layer advice that `address` is reachable: a resolved entry
    /// becomes REACHABLE (RFC 4861 7.3.1).
    pub(crate) fn confirm(&mut self, address: u128) {
        if matches!(self.ipv6, Ipv6::Disabled) {
            return;
        }
        let Some((id, mut n)) = self.find_neighbor(address) else {
            return;
        };
        if matches!(n.state, Nud::Incomplete) {
            return;
        }
        n.state = Nud::Reachable;
        n.confirmed = self.now;
        n.probes = 0;
        self.set_neighbor(id, n);
        self.arm_idle(id);
    }

    /// Learns `mac` for `address` without confirming reachability: a new
    /// entry, or a changed address, is STALE, and an INCOMPLETE entry's
    /// packets go out (RFC 4861 7.2.3, 7.3.3). `router`, when given, sets
    /// `IsRouter`.
    pub(crate) fn learn6(&mut self, address: u128, mac: Mac, router: Option<bool>) {
        if let Some((id, mut n)) = self.find_neighbor(address) {
            let waiting = n.queue;
            let changed = matches!(n.state, Nud::Incomplete) || n.mac != mac;
            n.mac = mac;
            if let Some(flag) = router {
                n.router = flag;
            }
            if changed {
                n.state = Nud::Stale;
                n.probes = 0;
            }
            n.queue = Waiting::EMPTY;
            self.set_neighbor(id, n);
            self.release(waiting, mac, IPV6);
            self.arm_neighbor(id);
            return;
        }
        let flag = match router {
            Some(flag) => flag,
            None => false,
        };
        let fresh = Neighbor {
            address,
            mac,
            state: Nud::Stale,
            router: flag,
            probes: 0,
            due: self.now,
            used: self.now,
            confirmed: 0,
            quiet_until: 0,
            queue: Waiting::EMPTY,
        };
        let id = match self.table.find(Key::Neighbor(address)) {
            Some(id) => {
                let mut n = fresh;
                if let Some(gone) = self.neighbor(id) {
                    n.quiet_until = gone.quiet_until;
                }
                self.set_neighbor(id, n);
                id
            }
            None => match self.table.add_keyed(Body::Neighbor(fresh)) {
                Some(id) => id,
                None => return,
            },
        };
        self.arm_idle(id);
    }

    /// Arms entry `id` for its state's next change.
    pub(crate) fn arm_neighbor(&mut self, id: Id) {
        let Some(n) = self.neighbor(id) else {
            return;
        };
        match n.state {
            Nud::Incomplete | Nud::Probe | Nud::Delay => self.table.arm(id, n.due),
            Nud::Reachable | Nud::Stale => self.arm_idle(id),
            Nud::Gone => {}
        }
    }

    /// A received Neighbor Advertisement for an entry (RFC 4861 7.2.5).
    pub(crate) fn advertised(
        &mut self,
        target: u128,
        flags: (bool, bool, bool),
        supplied: Option<Mac>,
    ) {
        let (router, solicited, overrides) = flags;
        let Some((id, mut n)) = self.find_neighbor(target) else {
            return;
        };
        if n.router && !router {
            self.remove_router(target);
        }
        if matches!(n.state, Nud::Incomplete) {
            let Some(mac) = supplied else {
                return;
            };
            let waiting = n.queue;
            n.mac = mac;
            n.router = router;
            n.state = if solicited {
                Nud::Reachable
            } else {
                Nud::Stale
            };
            if solicited {
                n.confirmed = self.now;
            }
            n.probes = 0;
            n.queue = Waiting::EMPTY;
            self.set_neighbor(id, n);
            self.release(waiting, mac, IPV6);
            self.arm_neighbor(id);
            return;
        }
        let changed = match supplied {
            Some(mac) => mac != n.mac,
            None => false,
        };
        if !overrides && changed {
            if self.reachable(&n) {
                n.state = Nud::Stale;
                self.set_neighbor(id, n);
                self.arm_neighbor(id);
            }
            return;
        }
        if let Some(mac) = supplied {
            n.mac = mac;
        }
        n.router = router;
        if solicited {
            n.state = Nud::Reachable;
            n.confirmed = self.now;
            n.probes = 0;
        } else if changed {
            n.state = Nud::Stale;
        }
        self.set_neighbor(id, n);
        self.arm_neighbor(id);
    }

    /// Records that packets to `destination` go to `hop` (RFC 4861 5.2: the
    /// Destination Cache "maps a destination IP address to the IP address
    /// of the next-hop neighbor").
    pub(crate) fn note_destination(&mut self, destination: u128, hop: u128) {
        if let Some(id) = self.table.find(Key::Destination(destination)) {
            if let Some(row) = self.table.get_mut(id)
                && let Body::Destination(d) = &mut row.body
            {
                d.hop = hop;
                d.used = self.now;
            }
            return;
        }
        if self.table.free() <= 1 {
            return;
        }
        let entry = Destination {
            address: destination,
            hop,
            used: self.now,
        };
        if let Some(id) = self.table.add_keyed(Body::Destination(entry)) {
            self.table
                .arm(id, self.now.saturating_add(self.config.idle_retention_ms));
        }
    }

    /// A Destination Cache entry's timer: collected once idle (RFC 4861
    /// 5.3).
    pub(crate) fn destination_timer(&mut self, id: Id) {
        let used = match self.table.get(id) {
            Some(row) => match &row.body {
                Body::Destination(d) => d.used,
                _ => return,
            },
            None => return,
        };
        let idle = used.saturating_add(self.config.idle_retention_ms);
        if idle <= self.now {
            let _ = self.table.remove_keyed(id);
        } else {
            self.table.arm(id, idle);
        }
    }

    /// The first hop for `destination` (RFC 4861 5.2): the Destination
    /// Cache's, or by next-hop determination, on-link for a link-local or
    /// multicast address or one an on-link prefix covers, else a default
    /// router, one not known unreachable first (RFC 4861 6.3.6).
    pub(crate) fn first_hop(&self, destination: u128) -> Option<u128> {
        if let Some(id) = self.table.find(Key::Destination(destination))
            && let Some(row) = self.table.get(id)
            && let Body::Destination(d) = &row.body
        {
            return Some(d.hop);
        }
        if is_multicast(destination) || crate::is_link_local(destination) {
            return Some(destination);
        }
        if self.on_link(destination) {
            return Some(destination);
        }
        self.select_router()
    }

    /// A default router whose entry is not INCOMPLETE, or else the first.
    fn select_router(&self) -> Option<u128> {
        let mut first = None;
        let mut at = self.routers;
        while let Some(id) = at {
            let Some(router) = self.router(id) else {
                return first;
            };
            if router.expires > self.now {
                if first.is_none() {
                    first = Some(router.address);
                }
                if let Some((_, n)) = self.find_neighbor(router.address)
                    && !matches!(n.state, Nud::Incomplete)
                {
                    return Some(router.address);
                }
            }
            at = router.next;
        }
        first
    }
}
