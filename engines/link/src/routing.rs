//! Neighbor reachability, next-hop selection, and optional cache collection.

use crate::draw::{Draw, Draws};
use crate::engine::Link;
use crate::ordered::Rows;
use crate::solicited_node;
use crate::types::*;

/// A natural key for `LinkEngineSpec.oldestBy` stable least-key selection.
pub(crate) trait OldestKey<T> {
    /// The row's key, without changing the row.
    fn key(&self, row: &T) -> u128;
}

/// `LinkEngineSpec.oldestBy`: equal keys retain the earlier row.
pub(crate) fn oldest_by<T: Clone, K: OldestKey<T>, const C: usize>(
    key: &K,
    candidates: &Rows<T, C>,
) -> Option<T> {
    let mut oldest = None;
    let mut least = 0;
    let mut at = 0;
    while at < candidates.len() {
        let row = candidates.get(at).expect("live candidate");
        let value = key.key(row);
        if oldest.is_none() || value < least {
            oldest = Some(row.clone());
            least = value;
        }
        at += 1;
    }
    oldest
}

struct NeighborAge;
impl<B, const Q: usize> OldestKey<Neighbor<B, Q>> for NeighborAge {
    fn key(&self, row: &Neighbor<B, Q>) -> u128 {
        let last_used = row.last_used;
        match last_used {
            None => 0,
            // Last use is a u64 clock; adding one fits u128.
            Some(used) => used + 1,
        }
    }
}

struct ArpExpiry;
impl OldestKey<ArpEntry> for ArpExpiry {
    fn key(&self, row: &ArpEntry) -> u128 {
        row.expires
    }
}

struct DestinationUse;
impl OldestKey<Destination> for DestinationUse {
    fn key(&self, row: &Destination) -> u128 {
        row.last_used
    }
}

impl<
    B: AsRef<[u8]> + Clone,
    const A: usize,
    const P: usize,
    const H: usize,
    const N: usize,
    const Q: usize,
    const D: usize,
    const R: usize,
    const X: usize,
    const L: usize,
    const Y: usize,
    const Z: usize,
    const O: usize,
> Link<B, A, P, H, N, Q, D, R, X, L, Y, Z, O>
{
    /// `LinkEngineSpec.neighbor`: shared neighbor lookup, RFC 4861 section 5.1.
    pub(crate) fn neighbor(&self, address: Ip6) -> Option<Neighbor<B, Q>> {
        let mut at = 0;
        while at < self.neighbors.len() {
            let row = self.neighbors.get(at).expect("live row");
            if row.address == address {
                return Some(row.clone());
            }
            at += 1;
        }
        None
    }

    /// `LinkEngineSpec.putNeighbor`: replace and append, RFC 4861 section 5.1.
    pub(crate) fn put_neighbor(&mut self, peer: Neighbor<B, Q>) {
        let mut at = 0;
        while at < self.neighbors.len() {
            if self.neighbors.get(at).expect("live row").address == peer.address {
                self.neighbors.set(at, peer);
                self.neighbors.move_to_end(at);
                return;
            }
            at += 1;
        }
        assert!(self.neighbors.push(peer).is_ok());
    }

    /// `LinkEngineSpec.removeRouter`: invalidate dependent routes, RFC 4861 sections 5.3 and 6.3.5.
    pub(crate) fn remove_router(&mut self, address: Ip6) {
        let mut at = 0;
        while at < self.routers.len() {
            if self.routers.get(at).expect("live row").address == address {
                let _ = self.routers.remove(at);
            } else {
                at += 1;
            }
        }
        at = 0;
        while at < self.router_tried.len() {
            if *self.router_tried.get(at).expect("live row") == address {
                let _ = self.router_tried.remove(at);
            } else {
                at += 1;
            }
        }
        self.remove_dependent_destinations(address);
    }

    /// `LinkEngineSpec.removeNeighbor`: force next-hop determination, RFC 4861 section 7.3.3.
    pub(crate) fn remove_neighbor(&mut self, address: Ip6) {
        let mut at = 0;
        while at < self.neighbors.len() {
            if self.neighbors.get(at).expect("live row").address == address {
                let _ = self.neighbors.remove(at);
            } else {
                at += 1;
            }
        }
        self.remove_dependent_destinations(address);
    }

    /// The destination erasure in `removeRouter` and `removeNeighbor`, RFC 4861 section 7.3.3.
    fn remove_dependent_destinations(&mut self, next_hop: Ip6) {
        let mut at = 0;
        while at < self.destinations.len() {
            if self.destinations.get(at).expect("live row").next_hop == next_hop {
                let _ = self.destinations.remove(at);
            } else {
                at += 1;
            }
        }
    }

    /// `LinkEngineSpec.failNeighbor`: return every waiting packet, RFC 4861 section 7.2.2.
    pub(crate) fn fail_neighbor(&mut self, address: Ip6) {
        if let Some(peer) = self.neighbor(address) {
            let mut at = 0;
            while at < peer.queue.len() {
                self.emit(
                    Output::AddressUnreachable(peer.queue.get(at).expect("live row").clone(), 3),
                    false,
                );
                at += 1;
            }
        }
        self.remove_neighbor(address);
    }

    /// `LinkEngineSpec.neighborIdle`: never used or idle long enough, RFC 4861 section 5.3.
    fn neighbor_idle(&self, peer: &Neighbor<B, Q>) -> bool {
        // Both the clock and idle retention fit u64; their sum is below 2^65.
        let last_used = peer.last_used;
        match last_used {
            None => true,
            Some(used) => used + u128::from(self.config.idle_retention) <= u128::from(self.now),
        }
    }

    /// Eligibility in `collectibleNeighbors`, RFC 4861 section 5.3.
    fn neighbor_collectible(&self, peer: &Neighbor<B, Q>) -> bool {
        peer.queue.is_empty()
            && (peer.nud == Nud::Stale || peer.nud == Nud::Reachable)
            && self.neighbor_idle(peer)
    }

    /// `LinkEngineSpec.collectNeighbor`: preserve active work and cooldown, RFC 4861 section 5.3.
    pub(crate) fn collect_neighbor(&mut self, address: Ip6) {
        let mut at = 0;
        while at < self.neighbors.len() {
            let row = self.neighbors.get(at).expect("live row");
            if row.address == address && self.neighbor_collectible(row) {
                let _ = self.neighbors.remove(at);
            } else {
                at += 1;
            }
        }
    }

    /// Queued-traffic protection in `collectDestination` and `collectOne`, RFC 4861 section 5.3.
    fn destination_pending(&self, address: Ip6) -> bool {
        let mut at = 0;
        while at < self.neighbors.len() {
            let peer = self.neighbors.get(at).expect("live row");
            if Self::queue_pending(&peer.queue, address) {
                return true;
            }
            at += 1;
        }
        false
    }

    fn queue_pending(queue: &Rows<Packet6<B>, Q>, address: Ip6) -> bool {
        let mut queued = 0;
        while queued < queue.len() {
            if queue.get(queued).expect("live row").destination == address {
                return true;
            }
            queued += 1;
        }
        false
    }

    /// `LinkEngineSpec.collectDestination`: retain recent and pending mappings, RFC 4861 section 5.3.
    pub(crate) fn collect_destination(&mut self, address: Ip6) {
        let pending = self.destination_pending(address);
        let mut at = 0;
        while at < self.destinations.len() {
            let row = self.destinations.get(at).expect("live row");
            // A u64 last-use clock plus u64 retention is below 2^65.
            if row.address == address
                && !pending
                && row.last_used + u128::from(self.config.idle_retention) <= u128::from(self.now)
            {
                let _ = self.destinations.remove(at);
            } else {
                at += 1;
            }
        }
    }

    /// Router membership used by `collectibleNeighbors` and `sendToHop`, RFC 4861 section 5.3.
    fn has_router(&self, address: Ip6) -> bool {
        let mut at = 0;
        while at < self.routers.len() {
            if self.routers.get(at).expect("live row").address == address {
                return true;
            }
            at += 1;
        }
        false
    }

    /// `LinkEngineSpec.collectibleNeighbors`: prefer ordinary idle neighbors, RFC 4861 section 5.3.
    pub(crate) fn collectible_neighbors(&self) -> Rows<Neighbor<B, Q>, N> {
        let mut eligible = Rows::new();
        let mut ordinary = Rows::new();
        let mut at = 0;
        while at < self.neighbors.len() {
            let row = self.neighbors.get(at).expect("live neighbor");
            if self.neighbor_collectible(row) {
                assert!(eligible.push(row.clone()).is_ok());
                if !self.has_router(row.address) {
                    assert!(ordinary.push(row.clone()).is_ok());
                }
            }
            at += 1;
        }
        if ordinary.is_empty() {
            eligible
        } else {
            ordinary
        }
    }

    /// ARP candidates in `collectOne`, RFC 826 and RFC 1122 section 2.3.2.1.
    fn collectible_arp(&self) -> Rows<ArpEntry, A> {
        let mut quiet = Rows::new();
        let mut at = 0;
        while at < self.arp.len() {
            let row = self.arp.get(at).expect("live ARP entry");
            if row.polls == 0 {
                assert!(quiet.push(row.clone()).is_ok());
            }
            at += 1;
        }
        if quiet.is_empty() {
            self.arp.clone()
        } else {
            quiet
        }
    }

    /// Destination candidates in `collectOne`, RFC 4861 section 5.3.
    fn collectible_destinations(&self) -> Rows<Destination, D> {
        let mut candidates = Rows::new();
        let mut at = 0;
        while at < self.destinations.len() {
            let row = self.destinations.get(at).expect("live destination");
            if !self.destination_pending(row.address) {
                assert!(candidates.push(*row).is_ok());
            }
            at += 1;
        }
        candidates
    }

    /// `LinkEngineSpec.collectOne`: stable oldest eligible row, RFC 4861 section 5.3.
    pub(crate) fn collect_one(&mut self) {
        let mut collected = false;
        if let Some(row) = oldest_by(&NeighborAge, &self.collectible_neighbors()) {
            let mut at = 0;
            while !collected && at < self.neighbors.len() {
                if self.neighbors.get(at).expect("live neighbor").address == row.address {
                    let _ = self.neighbors.remove(at);
                    collected = true;
                }
                at += 1;
            }
        }
        if collected {
            return;
        }
        if let Some(row) = oldest_by(&ArpExpiry, &self.collectible_arp()) {
            let mut at = 0;
            while !collected && at < self.arp.len() {
                if self.arp.get(at).expect("live ARP entry").spa == row.spa {
                    let _ = self.arp.remove(at);
                    collected = true;
                }
                at += 1;
            }
        }
        if collected {
            return;
        }
        if let Some(row) = oldest_by(&DestinationUse, &self.collectible_destinations()) {
            let mut at = 0;
            while !collected && at < self.destinations.len() {
                if self.destinations.get(at).expect("live destination").address == row.address {
                    let _ = self.destinations.remove(at);
                    collected = true;
                }
                at += 1;
            }
        }
    }

    /// `LinkEngineSpec.assigned`: deprecated addresses remain usable, RFC 4862 section 5.5.4.
    pub(crate) fn assigned(&self, address: Ip6) -> bool {
        let mut at = 0;
        while at < self.addresses.len() {
            let row = self.addresses.get(at).expect("live row");
            if row.address == address
                && row.status != AddressStatus::Tentative
                && alive(self.now, row.valid_until)
            {
                return true;
            }
            at += 1;
        }
        false
    }

    /// `LinkEngineSpec.solicitationSource`: prefer the prompting source, RFC 4861 section 7.2.2.
    pub(crate) fn solicitation_source(&self, prompt: Ip6) -> Option<Ip6> {
        if self.assigned(prompt) {
            return Some(prompt);
        }
        let mut at = 0;
        while at < self.addresses.len() {
            let row = self.addresses.get(at).expect("live row");
            if row.status != AddressStatus::Tentative && alive(self.now, row.valid_until) {
                return Some(row.address);
            }
            at += 1;
        }
        None
    }

    /// `LinkEngineSpec.enqueue`: retain the newest bounded queue, RFC 4861 section 7.2.2.
    fn enqueue(&self, queue: &mut Rows<Packet6<B>, Q>, packet: Packet6<B>) {
        if self.config.queue_capacity == 0 {
            queue.clear();
            return;
        }
        while queue.len() as u64 >= self.config.queue_capacity {
            let _ = queue.remove(0);
        }
        assert!(queue.push(packet).is_ok());
    }

    /// `LinkEngineSpec.nsAllowed`: independent NS cooldown, RFC 4861 section 7.3.3.
    pub(crate) fn ns_allowed(&self, address: Ip6) -> bool {
        let mut at = 0;
        while at < self.last_ns.len() {
            let (key, sent) = *self.last_ns.get(at).expect("live row");
            if key == address {
                // The u64 clock and semantic retransmission timer sum below 2^65.
                return sent + self.retrans_timer <= u128::from(self.now);
            }
            at += 1;
        }
        true
    }

    /// `LinkEngineSpec.markNs`: cooldown survives cache deletion, RFC 4861 section 7.3.3.
    pub(crate) fn mark_ns(&mut self, address: Ip6) {
        let mut at = 0;
        while at < self.last_ns.len() {
            if self.last_ns.get(at).expect("live row").0 == address {
                self.last_ns.set(at, (address, u128::from(self.now)));
                self.last_ns.move_to_end(at);
                return;
            }
            at += 1;
        }
        assert!(self.last_ns.push((address, u128::from(self.now))).is_ok());
    }

    /// `LinkEngineSpec.nsPacket`: SLLA accompanies resolution, RFC 4861 sections 4.3 and 7.2.2.
    fn ns_packet(&self, source: Ip6, target: Ip6, unicast: bool) -> Packet6<B> {
        let destination = if unicast {
            target
        } else {
            solicited_node(target)
        };
        let mut message = NdMessage::new(NdBody::Ns(target));
        assert!(
            message
                .options
                .push(NdOption::SourceLinkAddr(self.config.mac))
                .is_ok()
        );
        Packet6 {
            source,
            destination,
            content: Content::Nd(message),
            next_hop: None,
        }
    }

    /// `LinkEngineSpec.serviceNeighbor`: due NS or final failure, RFC 4861 sections 7.2.2 and 7.3.3.
    pub(crate) fn service_neighbor(&mut self, address: Ip6) {
        let Some(mut peer) = self.neighbor(address) else {
            return;
        };
        if peer.nud == Nud::Delay && peer.due <= u128::from(self.now) {
            peer.nud = Nud::Probe;
            peer.probes = 0;
            peer.due = u128::from(self.now);
        }
        // ReachableTime is at most 3 * u64::MAX / 2; the deadline is below 2^66.
        if peer.nud == Nud::Reachable
            && peer.confirmed_at + self.reachable_time <= u128::from(self.now)
        {
            peer.nud = Nud::Stale;
            self.put_neighbor(peer);
        } else if (peer.nud == Nud::Incomplete || peer.nud == Nud::Probe)
            && peer.due <= u128::from(self.now)
        {
            self.service_neighbor_solicitation(peer);
        }
    }

    /// The solicitation branch of `serviceNeighbor`, RFC 4861 sections 7.2.2 and 7.3.3.
    fn service_neighbor_solicitation(&mut self, mut peer: Neighbor<B, Q>) {
        if peer.probes >= 3 {
            self.fail_neighbor(peer.address);
            return;
        }
        if !self.ns_allowed(peer.address) {
            self.put_neighbor(peer);
            return;
        }
        let Some(source) = self.solicitation_source(peer.source) else {
            return;
        };
        let packet = self.ns_packet(source, peer.address, peer.nud == Nud::Probe);
        let mac = if peer.nud == Nud::Probe {
            peer.mac
        } else {
            Some(multicast_mac(packet.destination))
        };
        let Some(mac) = mac else {
            return;
        };
        self.mark_ns(peer.address);
        self.emit(Output::Ipv6(mac, packet), false);
        // The earlier guard establishes probes < 3; the next count fits u8.
        peer.probes += 1;
        // A u64 clock plus the semantic u64 retransmission timer is below 2^65.
        peer.due = u128::from(self.now) + self.retrans_timer;
        self.put_neighbor(peer);
    }

    /// `LinkEngineSpec.selectRouter`: prefer resolved routers, RFC 4861 section 6.3.6.
    pub(crate) fn select_router(&self) -> Option<Ip6> {
        let mut known = 0usize;
        let mut at = 0;
        while at < self.routers.len() {
            let address = self.routers.get(at).expect("live router").address;
            known = self.count_resolved(address, known);
            at += 1;
        }
        if known == 0 {
            return self.select_untried_router();
        }
        let mut selected = self.router_cursor.remainder(known);
        at = 0;
        while at < self.routers.len() {
            let address = self.routers.get(at).expect("live router").address;
            if self.router_resolved(address) {
                if selected == 0 {
                    return Some(address);
                }
                selected -= 1;
            }
            at += 1;
        }
        None
    }

    fn router_resolved(&self, address: Ip6) -> bool {
        match self.neighbor(address) {
            Some(peer) => peer.nud != Nud::Incomplete,
            None => false,
        }
    }

    fn count_resolved(&self, address: Ip6, known: usize) -> usize {
        if self.router_resolved(address) {
            known + 1
        } else {
            known
        }
    }

    /// The untried/LRU branch of `selectRouter`, RFC 4861 section 6.3.6.
    fn select_untried_router(&self) -> Option<Ip6> {
        if let Some(address) = self.first_untried_router() {
            return Some(address);
        }
        let mut at = 0;
        while at < self.router_tried.len() {
            let address = *self.router_tried.get(at).expect("live tried router");
            if self.has_router(address) {
                return Some(address);
            }
            at += 1;
        }
        None
    }

    fn first_untried_router(&self) -> Option<Ip6> {
        let mut at = 0;
        while at < self.routers.len() {
            let address = self.routers.get(at).expect("live router").address;
            if !self.router_was_tried(address) {
                return Some(address);
            }
            at += 1;
        }
        None
    }

    fn router_was_tried(&self, address: Ip6) -> bool {
        let mut tried = 0;
        while tried < self.router_tried.len() {
            if *self.router_tried.get(tried).expect("live tried router") == address {
                return true;
            }
            tried += 1;
        }
        false
    }

    /// `LinkEngineSpec.determineHop`: explicit on-link knowledge, RFC 4861 sections 5.1 and 5.2.
    pub(crate) fn determine_hop(&self, destination: Ip6) -> Option<Ip6> {
        if is_multicast(destination) || is_link_local(destination) {
            return Some(destination);
        }
        let mut at = 0;
        while at < self.prefixes.len() {
            let prefix = self.prefixes.get(at).expect("live prefix");
            if alive(self.now, prefix.expires)
                && matches_prefix(destination, prefix.address, prefix.length)
            {
                return Some(destination);
            }
            at += 1;
        }
        self.select_router()
    }

    /// `LinkEngineSpec.currentHop`: consult destination cache first, RFC 4861 sections 5.2 and 8.3.
    pub(crate) fn current_hop(&self, destination: Ip6) -> Option<Ip6> {
        let mut at = 0;
        while at < self.destinations.len() {
            let row = self.destinations.get(at).expect("live destination");
            if row.address == destination {
                return Some(row.next_hop);
            }
            at += 1;
        }
        self.determine_hop(destination)
    }

    /// Router status in `sendToHop`, RFC 4861 section 5.2.
    fn hop_is_router(&self, hop: Ip6) -> bool {
        if self.has_router(hop) {
            return true;
        }
        let mut at = 0;
        while at < self.destinations.len() {
            let row = self.destinations.get(at).expect("live destination");
            if row.next_hop == hop && row.address != hop {
                return true;
            }
            at += 1;
        }
        false
    }

    /// `LinkEngineSpec.sendToHop`: queue unresolved traffic and start NUD, RFC 4861 sections 5.2 and 7.3.3.
    pub(crate) fn send_to_hop(&mut self, packet: Packet6<B>, hop: Ip6) {
        if is_multicast(packet.destination) {
            self.emit(
                Output::Ipv6(multicast_mac(packet.destination), packet),
                false,
            );
            return;
        }
        let Some(mut peer) = self.neighbor(hop) else {
            let mut peer = Neighbor::new(hop, packet.source, self.now);
            peer.is_router = self.hop_is_router(hop);
            peer.last_used = Some(u128::from(self.now));
            assert!(peer.queue.push(packet).is_ok());
            self.put_neighbor(peer);
            self.service_neighbor(hop);
            return;
        };
        peer.last_used = Some(u128::from(self.now));
        let cached_mac = peer.mac;
        match cached_mac {
            None => {
                self.enqueue(&mut peer.queue, packet);
                self.put_neighbor(peer);
                self.service_neighbor(hop);
            }
            Some(mac) => {
                // The clock plus ReachableTime is below 2^66; now + 5000 is below 2^65.
                if peer.nud == Nud::Stale
                    || (peer.nud == Nud::Reachable
                        && peer.confirmed_at + self.reachable_time <= u128::from(self.now))
                {
                    peer.nud = Nud::Delay;
                    peer.due = u128::from(self.now) + 5000;
                    peer.probes = 0;
                }
                self.put_neighbor(peer);
                self.emit(Output::Ipv6(mac, packet), false);
            }
        }
    }

    /// The replace-key destination update in `routePacket`, RFC 4861 section 5.2.
    pub(crate) fn put_destination(&mut self, destination: Destination) -> bool {
        let mut at = 0;
        while at < self.destinations.len() {
            if self.destinations.get(at).expect("live destination").address == destination.address {
                self.destinations.set(at, destination);
                self.destinations.move_to_end(at);
                return false;
            }
            at += 1;
        }
        assert!(self.destinations.push(destination).is_ok());
        true
    }

    /// Router selection order in `routePacket`, RFC 4861 section 6.3.6.
    fn mark_router_tried(&mut self, hop: Ip6) {
        let mut at = 0;
        while at < self.router_tried.len() {
            if *self.router_tried.get(at).expect("live tried router") == hop {
                self.router_tried.move_to_end(at);
                return;
            }
            at += 1;
        }
        assert!(self.router_tried.push(hop).is_ok());
    }

    /// `LinkEngineSpec.routePacket`: preserve IP's supplied next hop, RFC 4861 section 5.2.
    pub(crate) fn route_packet(&mut self, packet: Packet6<B>) {
        let next_hop = packet.next_hop;
        let hop = match next_hop {
            Some(hop) => Some(hop),
            None => self.current_hop(packet.destination),
        };
        let Some(hop) = hop else {
            self.emit(Output::NoRoute(packet), false);
            return;
        };
        let fresh = self.put_destination(Destination {
            address: packet.destination,
            next_hop: hop,
            last_used: u128::from(self.now),
        });
        if fresh && hop != packet.destination {
            self.router_cursor.advance();
            self.mark_router_tried(hop);
        }
        self.send_to_hop(packet, hop);
    }

    /// `LinkEngineSpec.send6`: reject invalid sources and oversized data, RFC 4862 section 5.5.4.
    pub(crate) fn send6(&mut self, packet: Packet6<B>) {
        if !self.ipv6_enabled {
            return;
        }
        if !self.assigned(packet.source) {
            self.emit(Output::InvalidSource(packet), false);
            return;
        }
        let content = &packet.content;
        if let Content::Data(bytes) = content {
            // RFC 2464 section 2: no IPv6 packet longer than the link MTU.
            let mtu = usize::from(self.link_mtu);
            if bytes.len() > mtu {
                self.emit(
                    Output::PacketTooLarge(true, bytes.len(), mtu),
                    false,
                );
            } else {
                self.route_packet(packet);
            }
        }
    }

    /// `LinkEngineSpec.learn`: install without confirming forward progress, RFC 4861 section 7.3.1.
    pub(crate) fn learn(&mut self, address: Ip6, mac: Mac, router: Option<bool>) {
        let prior = self.neighbor(address);
        let mut peer = match &prior {
            Some(row) => row.clone(),
            None => Neighbor::new(address, unspecified(), self.now),
        };
        let cached_mac = peer.mac;
        let changed = match cached_mac {
            None => true,
            Some(previous) => previous != mac,
        };
        peer.mac = Some(mac);
        if let Some(router) = router {
            peer.is_router = router;
        }
        if prior.is_none() || changed {
            peer.nud = Nud::Stale;
        }
        peer.queue.clear();
        self.put_neighbor(peer);
        if let Some(prior) = prior {
            self.release_assigned(&prior.queue, mac);
        }
    }

    /// Queue release in `learn` and `receiveNa`, RFC 4861 sections 7.2.2 and 7.2.5.
    fn release_assigned(&mut self, queue: &Rows<Packet6<B>, Q>, mac: Mac) {
        let mut at = 0;
        while at < queue.len() {
            let packet = queue.get(at).expect("live queued packet");
            if self.assigned(packet.source) {
                self.emit(Output::Ipv6(mac, packet.clone()), false);
            }
            at += 1;
        }
    }

    /// `LinkEngineSpec.sourceMac`: choose an actual repeated SLLA, RFC 4861 section 9.
    pub(crate) fn source_mac(message: &NdMessage<B>, draws: &mut impl Draws) -> Option<Mac> {
        Self::option_mac(message, draws, true)
    }

    /// `LinkEngineSpec.targetMac`: choose an actual repeated TLLA, RFC 4861 section 7.2.5.
    pub(crate) fn target_mac(message: &NdMessage<B>, draws: &mut impl Draws) -> Option<Mac> {
        Self::option_mac(message, draws, false)
    }

    /// Ordered repeated-address sampling in `sourceMac` and `targetMac`, RFC 4861 section 9.
    fn option_mac(message: &NdMessage<B>, draws: &mut impl Draws, source: bool) -> Option<Mac> {
        // At most ND_OPTIONS (8191) instances, so the count and draw bound fit u64.
        let mut count = 0u64;
        let mut cursor = 0;
        while let Some(option) = message.options.next(&mut cursor) {
            if Self::link_option_mac(&option, source).is_some() {
                count += 1;
            }
        }
        let draw = Draw::Fixed(if source { 7 } else { 8 });
        let mut selected = draws.sample(draw, count.saturating_sub(1));
        cursor = 0;
        while let Some(option) = message.options.next(&mut cursor) {
            if let Some(mac) = Self::link_option_mac(&option, source) {
                if selected == 0 {
                    return Some(mac);
                }
                selected -= 1;
            }
        }
        None
    }

    /// Ethernet link options used by `sourceMac` and `targetMac`, RFC 2464 section 6.
    const fn link_option_mac(option: &NdOption, source: bool) -> Option<Mac> {
        match option {
            NdOption::SourceLinkAddr(mac) if source => Some(*mac),
            NdOption::TargetLinkAddr(mac) if !source => Some(*mac),
            _ => None,
        }
    }

    /// `LinkEngineSpec.receiveNa`: process advertisement flags, RFC 4861 sections 7.2.5 and 7.3.3.
    pub(crate) fn receive_na(&mut self, message: &NdMessage<B>, draws: &mut impl Draws) {
        let body = message.body;
        let NdBody::Na {
            router,
            solicited,
            override_,
            target,
        } = body
        else {
            return;
        };
        let Some(mut peer) = self.neighbor(target) else {
            return;
        };
        if peer.is_router && !router {
            self.remove_router(target);
        }
        let supplied = Self::target_mac(message, draws);
        if peer.nud == Nud::Incomplete {
            if let Some(mac) = supplied {
                let waiting = peer.queue.clone();
                peer.mac = Some(mac);
                peer.is_router = router;
                peer.nud = if solicited {
                    Nud::Reachable
                } else {
                    Nud::Stale
                };
                // A u64 clock plus ReachableTime is below 2^66.
                peer.due = u128::from(self.now) + self.reachable_time;
                if solicited {
                    peer.confirmed_at = u128::from(self.now);
                }
                peer.queue.clear();
                peer.probes = 0;
                self.put_neighbor(peer);
                self.release_assigned(&waiting, mac);
            }
        } else {
            self.update_resolved_na(peer, supplied, router, solicited, override_);
        }
    }

    /// The resolved branch of `receiveNa`, RFC 4861 section 7.2.5.
    fn update_resolved_na(
        &mut self,
        mut peer: Neighbor<B, Q>,
        supplied: Option<Mac>,
        router: bool,
        solicited: bool,
        override_: bool,
    ) {
        let cached_mac = peer.mac;
        let changed = match supplied {
            None => false,
            Some(mac) => match cached_mac {
                None => true,
                Some(previous) => previous != mac,
            },
        };
        if !override_ && changed {
            if peer.nud == Nud::Reachable {
                peer.nud = Nud::Stale;
                self.put_neighbor(peer);
            }
            return;
        }
        if let Some(mac) = supplied {
            peer.mac = Some(mac);
        }
        peer.is_router = router;
        if solicited {
            peer.nud = Nud::Reachable;
            // A u64 clock plus ReachableTime is below 2^66.
            peer.due = u128::from(self.now) + self.reachable_time;
            peer.confirmed_at = u128::from(self.now);
            peer.probes = 0;
        } else if changed {
            peer.nud = Nud::Stale;
        }
        self.put_neighbor(peer);
    }

    /// `LinkEngineSpec.confirm`: confirm only resolved neighbors, RFC 4861 section 7.3.1.
    pub(crate) fn confirm(&mut self, next_hop: Ip6) {
        let Some(mut peer) = self.neighbor(next_hop) else {
            return;
        };
        if peer.nud == Nud::Incomplete {
            return;
        }
        peer.nud = Nud::Reachable;
        // A u64 clock plus ReachableTime is below 2^66.
        peer.due = u128::from(self.now) + self.reachable_time;
        peer.confirmed_at = u128::from(self.now);
        peer.probes = 0;
        self.put_neighbor(peer);
    }
}
