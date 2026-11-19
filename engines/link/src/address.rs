//! Address lifetimes and host Neighbor Discovery reception.

use crate::draw::{Draw, Draws};
use crate::engine::Link;
use crate::rows::Rows;
use crate::types::*;

/// Lean `updatedValid`: the valid lifetime floor, RFC 4862 section 5.5.3.
#[must_use]
pub fn updated_valid(
    now: u64,
    old: Option<u128>,
    new: Lifetime,
    authenticated: bool,
) -> Option<u128> {
    let Lifetime::Seconds(seconds) = new else {
        return None;
    };
    // A u64 lifetime in milliseconds plus a u64 clock is less than 2^75.
    let advertised = u128::from(seconds) * 1000;
    let now_wide = u128::from(now);
    match remaining(now, old) {
        None => Some(now_wide + advertised.max(7_200_000)),
        Some(rem) => {
            if advertised > 7_200_000 || advertised > rem {
                Some(now_wide + advertised)
            } else if rem <= 7_200_000 {
                if authenticated {
                    Some(now_wide + advertised)
                } else {
                    old
                }
            } else {
                Some(now_wide + 7_200_000)
            }
        }
    }
}

/// Lean `dadPacket`: an unspecified-source NS, RFC 4862 section 5.4.2.
#[must_use]
pub fn dad_packet<B>(target: Ip6) -> Packet6<B> {
    Packet6 {
        source: unspecified(),
        destination: crate::solicited_node(target),
        content: Content::Nd(NdMessage::new(NdBody::Ns(target))),
        next_hop: None,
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
    /// Find an address in its retained order.
    pub(crate) fn local_address(&self, address: Ip6) -> Option<LocalAddress> {
        let mut i = 0;
        while i < self.addresses.len() {
            if let Some(a) = self.addresses.get(i)
                && a.address == address
            {
                return Some(*a);
            }
            i += 1;
        }
        None
    }

    fn replace_address(&mut self, address: LocalAddress) {
        let mut i = 0;
        while i < self.addresses.len() {
            if let Some(a) = self.addresses.get_mut(i)
                && a.address == address.address
            {
                *a = address;
            }
            i += 1;
        }
    }

    /// Lean `onLinkPrefix`, RFC 4861 sections 5.3 and 6.3.4.
    pub(crate) fn on_link_prefix(&mut self, p: &PrefixInfo) {
        if !p.on_link
            || (p.prefix_length >= 10 && is_link_local(p.prefix_addr))
            || p.prefix_length > 128
        {
            return;
        }
        let mut i = 0;
        while i < self.prefixes.len() {
            let remove = match self.prefixes.get(i) {
                Some(old) => {
                    old.length == p.prefix_length
                        && matches_prefix(old.address, p.prefix_addr, p.prefix_length)
                }
                None => false,
            };
            if remove {
                self.prefixes.remove(i);
            } else {
                i += 1;
            }
        }
        let expires = expiration(self.now, p.valid_lifetime);
        if !alive(self.now, expires) {
            return;
        }
        if self.config.prefix_capacity == 0 {
            self.prefixes.clear();
            return;
        }
        while self.prefixes.len() as u64 >= self.config.prefix_capacity {
            self.prefixes.remove(0);
        }
        assert!(
            self.prefixes
                .push(Prefix {
                    address: mask_prefix(p.prefix_addr, p.prefix_length),
                    length: p.prefix_length,
                    expires,
                })
                .is_ok()
        );
    }

    /// Lean `makeAddress`, RFC 2464 section 4 and RFC 4862 section 5.5.3.
    #[must_use]
    pub(crate) fn make_address(&self, mut network: Ip6) -> Ip6 {
        let mut i = 0;
        while i < 8 {
            network[i + 8] = self.config.interface_id[i];
            i += 1;
        }
        network
    }

    fn group_members(&self, group: Ip6) -> (bool, bool) {
        let mut listening = false;
        let mut joined = false;
        let mut i = 0;
        while i < self.addresses.len() {
            if let Some(a) = self.addresses.get(i)
                && crate::solicited_node(a.address) == group
            {
                listening = true;
                joined |= a.joined;
            }
            i += 1;
        }
        (listening, joined)
    }

    /// Lean `installAddress`, RFC 4862 sections 5.4.2 and 5.5.3.
    pub(crate) fn install_address(
        &mut self,
        mut a: LocalAddress,
        draws: &mut impl Draws,
        multicast_ra: bool,
        front: bool,
    ) {
        if self.local_address(a.address).is_some()
            || is_multicast(a.address)
            || a.address == unspecified()
            || !alive(self.now, a.valid_until)
        {
            return;
        }
        let dad = !a.anycast && self.config.dup_addr_detect_transmits != 0;
        let delay = if dad && (self.addresses.is_empty() || multicast_ra) {
            draws.sample(Draw::Address(a.address, 2), 1000)
        } else {
            0
        };
        a.status = if dad {
            AddressStatus::Tentative
        } else if alive(self.now, a.preferred_until) {
            AddressStatus::Preferred
        } else {
            AddressStatus::Deprecated
        };
        // The delay is at most 1000, so this sum is less than 2^65.
        a.dad_due = u128::from(self.now) + u128::from(delay);
        a.dad_sent = 0;
        a.dad_received = 0;
        a.joined = !dad;
        let group = crate::solicited_node(a.address);
        let (listening, joined) = self.group_members(group);
        if !listening {
            self.emit(Output::Listen(group), front);
        }
        if !dad && !joined {
            self.emit(Output::Join(group), front);
        }
        assert!(self.addresses.push(a).is_ok());
        if !dad {
            self.report_assigned(a, front);
        }
    }

    /// Lean `reportAssigned`, RFC 4862 section 5.5.4.
    pub(crate) fn report_assigned(&mut self, a: LocalAddress, front: bool) {
        let mut i = 0;
        while i < self.out.len() {
            let remove = match self.out.get(i) {
                Some(o) => o.obsolete_on_assignment(a.address),
                None => false,
            };
            if remove {
                self.out.remove(i);
            } else {
                i += 1;
            }
        }
        self.emit(Output::Assigned(a.address), front);
        if a.status == AddressStatus::Deprecated {
            self.emit(Output::Deprecated(a.address), front);
        }
    }

    fn slaac_address(&self, p: &PrefixInfo) -> Option<LocalAddress> {
        let mut i = 0;
        while i < self.addresses.len() {
            if let Some(a) = self.addresses.get(i)
                && a.autoconfigured
                && a.prefix_length == p.prefix_length
                && matches_prefix(a.address, p.prefix_addr, p.prefix_length)
            {
                return Some(*a);
            }
            i += 1;
        }
        None
    }

    fn global_slaac_count(&self) -> u64 {
        let mut count = 0;
        let mut i = 0;
        while i < self.addresses.len() {
            if let Some(a) = self.addresses.get(i)
                && a.autoconfigured
                && !is_link_local(a.address)
            {
                count += 1;
            }
            i += 1;
        }
        count
    }

    /// Lean `autonomousPrefix`, RFC 4862 section 5.5.3 and RFC 8981 section 4.
    pub(crate) fn autonomous_prefix(
        &mut self,
        p: &PrefixInfo,
        authenticated: bool,
        multicast_ra: bool,
        draws: &mut impl Draws,
        front: bool,
    ) {
        if !self.config.autoconfigure
            || !p.autonomous
            || is_link_local(p.prefix_addr)
            || !lifetime_le(p.preferred_lifetime, p.valid_lifetime)
            || p.prefix_length != 64
        {
            return;
        }
        match self.slaac_address(p) {
            None => {
                if self.global_slaac_count() >= self.config.slaac_capacity {
                    return;
                }
                let mut a = LocalAddress::new(self.make_address(p.prefix_addr));
                a.autoconfigured = true;
                a.prefix_length = p.prefix_length;
                a.valid_until = expiration(self.now, p.valid_lifetime);
                a.preferred_until = expiration(self.now, p.preferred_lifetime);
                self.install_address(a, draws, multicast_ra, front);
            }
            Some(a) => {
                let mut next = a;
                next.valid_until =
                    updated_valid(self.now, a.valid_until, p.valid_lifetime, authenticated);
                next.preferred_until = expiration(self.now, p.preferred_lifetime);
                next.status = if a.status == AddressStatus::Tentative {
                    AddressStatus::Tentative
                } else if alive(self.now, next.preferred_until) {
                    AddressStatus::Preferred
                } else {
                    AddressStatus::Deprecated
                };
                self.replace_address(next);
                if a.status != AddressStatus::Deprecated && next.status == AddressStatus::Deprecated
                {
                    self.emit(Output::Deprecated(a.address), front);
                } else if a.status == AddressStatus::Deprecated
                    && next.status == AddressStatus::Preferred
                {
                    self.emit(Output::Preferred(a.address), front);
                }
            }
        }
    }

    /// Lean `raOption`, RFC 4861 section 6.3.4 and RFC 2464 section 2.
    pub(crate) fn ra_option(
        &mut self,
        option: &NdOption,
        authenticated: bool,
        multicast_ra: bool,
        draws: &mut impl Draws,
        front: bool,
    ) {
        match option {
            NdOption::PrefixInfo(p) => {
                self.on_link_prefix(p);
                self.autonomous_prefix(p, authenticated, multicast_ra, draws, front);
            }
            NdOption::Mtu(mtu) => {
                let maximum = self.config.manual_mtu.unwrap_or(1500);
                if 1280 <= *mtu && *mtu <= u32::from(maximum) {
                    self.link_mtu = *mtu as u16;
                }
            }
            _ => {}
        }
    }

    /// Lean `reverseOut`: reverse the internal RA output batch.
    pub(crate) fn reverse_out(&mut self) {
        self.out.reverse();
    }

    /// Lean `raOptions`, RFC 4861 section 9, preserving every option's order.
    pub(crate) fn ra_options(
        &mut self,
        options: &Rows<NdOption, 8191>,
        authenticated: bool,
        multicast_ra: bool,
        draws: &mut impl Draws,
    ) {
        self.reverse_out();
        let mut i = 0;
        while i < options.len() {
            if let Some(option) = options.get(i) {
                self.ra_option(option, authenticated, multicast_ra, draws, true);
            }
            i += 1;
        }
        self.reverse_out();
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
    fn ra_router(&mut self, source: Ip6, lifetime: u64, draws: &mut impl Draws) {
        let mut existing = false;
        let mut i = 0;
        while i < self.routers.len() {
            if let Some(router) = self.routers.get(i) {
                existing |= router.address == source;
            }
            i += 1;
        }
        // Router count never exceeds the configured u64 router capacity.
        let victim = draws.sample(Draw::Fixed(9), self.routers.len() as u64);
        if lifetime > 0
            && !existing
            && self.routers.len() as u64 >= self.config.router_capacity
            && victim > 0
            && let Some(router) = self.routers.get((victim - 1) as usize)
        {
            self.remove_router(router.address);
        }
        if lifetime == 0 {
            self.remove_router(source);
            return;
        }
        // A u64 seconds lifetime plus the clock is less than 2^75 milliseconds.
        let expires = u128::from(self.now) + 1000 * u128::from(lifetime);
        if existing {
            i = 0;
            while i < self.routers.len() {
                if let Some(router) = self.routers.get_mut(i)
                    && router.address == source
                {
                    router.expires = expires;
                }
                i += 1;
            }
        } else if (self.routers.len() as u64) < self.config.router_capacity {
            assert!(
                self.routers
                    .push(Router {
                        address: source,
                        expires,
                    })
                    .is_ok()
            );
        }
    }

    fn ra_parameters(&mut self, message: &NdMessage, draws: &mut impl Draws) {
        let body = message.body;
        let NdBody::Ra {
            hop,
            lifetime,
            reachable,
            retrans,
            ..
        } = body
        else {
            return;
        };
        if let Some(n) = hop
            && n != 0
        {
            self.cur_hop_limit = n;
        }
        if let Some(n) = reachable
            && n != 0
            && u128::from(n) != self.base_reachable_time
        {
            self.base_reachable_time = u128::from(n);
            self.reachable_time = crate::draw::reachable_sample(draws, u128::from(n));
            // A u64 clock plus 7200000 is below 2^65.
            self.randomize_at = u128::from(self.now) + 7_200_000;
        }
        if let Some(n) = retrans
            && n != 0
        {
            self.retrans_timer = u128::from(n);
        }
        self.saw_ra = true;
        self.rs_stopped |= self.rs_sent > 0 && lifetime > 0;
    }

    /// Lean `receiveRa`, RFC 4861 sections 6.3.4 and 6.3.7.
    pub(crate) fn receive_ra(
        &mut self,
        ip: &IpFields,
        message: &NdMessage,
        authenticated: bool,
        draws: &mut impl Draws,
    ) {
        let body = message.body;
        let NdBody::Ra {
            managed,
            other,
            lifetime,
            ..
        } = body
        else {
            return;
        };
        self.ra_router(ip.src, lifetime, draws);
        self.ra_parameters(message, draws);
        match Self::source_mac(message, draws) {
            Some(mac) => self.learn(ip.src, mac, Some(true)),
            None => {
                if let Some(mut n) = self.neighbor(ip.src) {
                    n.is_router = true;
                    self.put_neighbor(n);
                }
            }
        }
        self.ra_options(&message.options, authenticated, is_multicast(ip.dst), draws);
        self.emit(Output::ConfigurationFlags(managed, other), false);
        self.emit(
            Output::Parameters(
                self.cur_hop_limit,
                self.link_mtu,
                self.reachable_time,
                self.retrans_timer,
            ),
            false,
        );
    }

    fn remove_address_rows(&mut self, address: Ip6, group: Ip6, was_joined: bool) -> bool {
        let mut shared = false;
        let mut i = 0;
        while i < self.addresses.len() {
            let same = match self.addresses.get(i) {
                Some(a) => a.address == address,
                None => false,
            };
            if same {
                self.addresses.remove(i);
                continue;
            }
            if let Some(a) = self.addresses.get_mut(i)
                && crate::solicited_node(a.address) == group
            {
                shared = true;
                if was_joined {
                    a.joined = true;
                }
            }
            i += 1;
        }
        shared
    }

    fn remove_address_packets(&mut self, address: Ip6) {
        let mut i = 0;
        while i < self.out.len() {
            let remove = match self.out.get(i) {
                Some(o) => o.control_uses_address(address),
                None => false,
            };
            if remove {
                self.out.remove(i);
            } else {
                i += 1;
            }
        }
        i = 0;
        while i < self.neighbors.len() {
            if let Some(n) = self.neighbors.get_mut(i) {
                let mut j = 0;
                while j < n.queue.len() {
                    let remove = match n.queue.get(j) {
                        Some(p) => p.source == address,
                        None => false,
                    };
                    if remove {
                        n.queue.remove(j);
                    } else {
                        j += 1;
                    }
                }
            }
            i += 1;
        }
        i = 0;
        while i < self.announcements.len() {
            let remove = match self.announcements.get(i) {
                Some(a) => a.target == address,
                None => false,
            };
            if remove {
                self.announcements.remove(i);
            } else {
                i += 1;
            }
        }
        i = 0;
        while i < self.delayed.len() {
            let remove = match self.delayed.get(i) {
                Some(d) => d.packet.source == address,
                None => false,
            };
            if remove {
                self.delayed.remove(i);
            } else {
                i += 1;
            }
        }
    }

    /// Lean `removeAddress`, RFC 4862 sections 5.4.5 and 5.5.4.
    pub(crate) fn remove_address(&mut self, address: Ip6) {
        let group = crate::solicited_node(address);
        let was_joined = match self.local_address(address) {
            Some(a) => a.joined,
            None => false,
        };
        let shared = self.remove_address_rows(address, group, was_joined);
        self.remove_address_packets(address);
        if !shared {
            self.emit(Output::Leave(group), false);
        }
    }

    fn discard_nd_outputs(&mut self) {
        let mut i = 0;
        while i < self.out.len() {
            let remove = match self.out.get(i) {
                Some(o) => o.is_nd(),
                None => false,
            };
            if remove {
                self.out.remove(i);
            } else {
                i += 1;
            }
        }
    }

    /// Lean `duplicateAddress`, RFC 4862 section 5.4.5.
    pub(crate) fn duplicate_address(&mut self, address: Ip6) {
        let derived = match self.local_address(address) {
            Some(a) => a.hardware_derived,
            None => false,
        };
        self.remove_address(address);
        self.emit(Output::Duplicate(address), false);
        if is_link_local(address) && derived {
            self.ipv6_enabled = false;
            self.delayed.clear();
            self.announcements.clear();
            self.discard_nd_outputs();
            let mut i = 0;
            while i < self.neighbors.len() {
                if let Some(n) = self.neighbors.get_mut(i) {
                    n.queue.clear();
                }
                i += 1;
            }
            self.emit(Output::Ipv6Disabled, false);
        }
    }

    /// Lean `dadSolicitation`, RFC 4862 section 5.4.3.
    pub(crate) fn dad_solicitation(&mut self, a: LocalAddress, source: Ip6) {
        if source != unspecified() {
            return;
        }
        // dad_received <= u64::MAX, so the excess observation fits below 2^65.
        let received = u128::from(a.dad_received) + 1;
        let expected = if self.config.multicast_loopback {
            a.dad_sent
        } else {
            0
        };
        if a.dad_sent == 0 || received > u128::from(expected) {
            self.duplicate_address(a.address);
        } else {
            let mut next = a;
            // This branch has received <= expected <= dad_sent <= u64::MAX.
            next.dad_received = received as u64;
            self.replace_address(next);
        }
    }

    fn na_packet(
        &self,
        source: Ip6,
        destination: Ip6,
        solicited: bool,
        override_: bool,
    ) -> Packet6<B> {
        let mut message = NdMessage::new(NdBody::Na {
            router: false,
            solicited,
            override_,
            target: source,
        });
        assert!(
            message
                .options
                .push(NdOption::TargetLinkAddr(self.config.mac))
                .is_ok()
        );
        Packet6 {
            source,
            destination,
            content: Content::Nd(message),
            next_hop: None,
        }
    }

    /// Lean `receiveNs`, RFC 4861 sections 7.2.3, 7.2.4 and 7.2.7.
    pub(crate) fn receive_ns(
        &mut self,
        ip: &IpFields,
        message: &NdMessage,
        target: Ip6,
        draws: &mut impl Draws,
    ) {
        let Some(a) = self.local_address(target) else {
            return;
        };
        if !alive(self.now, a.valid_until) {
            return;
        }
        if a.status == AddressStatus::Tentative {
            self.dad_solicitation(a, ip.src);
            return;
        }
        if ip.src != unspecified()
            && let Some(mac) = Self::source_mac(message, draws)
        {
            self.learn(ip.src, mac, None);
        }
        let destination = if ip.src == unspecified() {
            all_nodes()
        } else {
            ip.src
        };
        let packet = self.na_packet(target, destination, ip.src != unspecified(), !a.anycast);
        if a.anycast {
            let delay = draws.sample(Draw::Address(target, 3), 1000);
            assert!(
                self.delayed
                    .push(Delayed {
                        due: u128::from(self.now) + u128::from(delay),
                        packet,
                    })
                    .is_ok()
            );
        } else {
            self.send_to_hop(packet, destination);
        }
    }

    /// Lean `receiveRedirect`, RFC 4861 sections 8.1 and 8.3.
    pub(crate) fn receive_redirect(
        &mut self,
        ip: &IpFields,
        message: &NdMessage,
        target: Ip6,
        destination: Ip6,
        draws: &mut impl Draws,
    ) {
        let first_hop = self.current_hop(destination);
        let accepted = match first_hop {
            Some(hop) => hop == ip.src,
            None => false,
        };
        if !accepted
            || is_multicast(destination)
            || (!is_link_local(target) && target != destination)
        {
            return;
        }
        self.put_destination(Destination {
            address: destination,
            next_hop: target,
            last_used: u128::from(self.now),
        });
        match Self::target_mac(message, draws) {
            None => {
                if target != destination
                    && let Some(mut n) = self.neighbor(target)
                {
                    n.is_router = true;
                    self.put_neighbor(n);
                }
            }
            Some(mac) => {
                let router = if target != destination {
                    Some(true)
                } else {
                    None
                };
                self.learn(target, mac, router);
            }
        }
    }

    /// Lean `receiveNd`, RFC 4861 sections 6 through 8 and RFC 4862 section 5.4.
    pub(crate) fn receive_nd(
        &mut self,
        ip: &IpFields,
        message: &NdMessage,
        authenticated: bool,
        draws: &mut impl Draws,
    ) {
        if !self.ipv6_enabled {
            return;
        }
        if let Some(a) = self.local_address(ip.dst)
            && a.status == AddressStatus::Tentative
        {
            return;
        }
        if !is_multicast(ip.dst) && !self.assigned(ip.dst) {
            return;
        }
        let body = message.body;
        match body {
            NdBody::Rs => {}
            NdBody::Ra { .. } => self.receive_ra(ip, message, authenticated, draws),
            NdBody::Ns(target) => self.receive_ns(ip, message, target, draws),
            NdBody::Na { target, .. } => match self.local_address(target) {
                Some(a) => {
                    if a.status == AddressStatus::Tentative {
                        self.duplicate_address(target);
                    }
                }
                None => self.receive_na(message, draws),
            },
            NdBody::Redirect {
                target,
                destination,
            } => self.receive_redirect(ip, message, target, destination, draws),
        }
    }

    /// Lean `serviceDad`, RFC 4862 sections 5.4 and 5.4.2.
    pub(crate) fn service_dad(&mut self, address: Ip6) {
        let Some(mut a) = self.local_address(address) else {
            return;
        };
        if a.status != AddressStatus::Tentative || a.dad_due > u128::from(self.now) {
            return;
        }
        if a.dad_sent >= self.config.dup_addr_detect_transmits {
            a.status = if alive(self.now, a.preferred_until) {
                AddressStatus::Preferred
            } else {
                AddressStatus::Deprecated
            };
            self.replace_address(a);
            self.report_assigned(a, false);
        } else if self.ns_allowed(address) {
            let group = crate::solicited_node(address);
            let (_, shared) = self.group_members(group);
            if !a.joined && !shared {
                self.emit(Output::Join(group), false);
            }
            a.joined = true;
            // The branch has dad_sent < the configured u64 transmit count.
            a.dad_sent += 1;
            // A u64 clock plus the semantic u64 retransmission timer is below 2^65.
            a.dad_due = u128::from(self.now) + self.retrans_timer;
            self.replace_address(a);
            self.mark_ns(address);
            self.emit(
                Output::Ipv6(multicast_mac(group), dad_packet(address)),
                false,
            );
        }
    }

    /// Lean `serviceRs`, RFC 4861 section 6.3.7.
    pub(crate) fn service_rs(&mut self) {
        if self.rs_stopped || self.rs_due > u128::from(self.now) {
            return;
        }
        if self.rs_sent >= self.config.rs_limit {
            if !self.saw_ra && !self.reported_no_routers {
                self.reported_no_routers = true;
                self.emit(Output::NoRouters, false);
            }
        } else {
            let source = match self.solicitation_source(unspecified()) {
                Some(a) => a,
                None => unspecified(),
            };
            let mut message = NdMessage::new(NdBody::Rs);
            if source != unspecified() {
                assert!(
                    message
                        .options
                        .push(NdOption::SourceLinkAddr(self.config.mac))
                        .is_ok()
                );
            }
            let packet = Packet6 {
                source,
                destination: all_routers(),
                content: Content::Nd(message),
                next_hop: None,
            };
            // The branch has rs_sent < rs_limit <= 3.
            self.rs_sent += 1;
            // A u64 clock plus at most 4000 is below 2^65.
            self.rs_due = u128::from(self.now)
                + if self.rs_sent == self.config.rs_limit {
                    1000
                } else {
                    4000
                };
            self.emit(Output::Ipv6(multicast_mac(all_routers()), packet), false);
        }
    }

    fn announcement_ready(&self, target: Ip6) -> bool {
        let mut i = 0;
        while i < self.last_na.len() {
            if let Some((address, last)) = self.last_na.get(i)
                && *address == target
            {
                // The u64 timer times 1000 plus a u64 clock is less than 2^75.
                return *last + 1000 * self.retrans_timer <= u128::from(self.now);
            }
            i += 1;
        }
        true
    }

    fn mark_na(&mut self, target: Ip6) {
        let mut i = 0;
        while i < self.last_na.len() {
            let remove = match self.last_na.get(i) {
                Some((a, _)) => *a == target,
                None => false,
            };
            if remove {
                self.last_na.remove(i);
            } else {
                i += 1;
            }
        }
        assert!(self.last_na.push((target, u128::from(self.now))).is_ok());
    }

    /// Lean `serviceAnnouncement`, RFC 4861 section 7.2.6.
    pub(crate) fn service_announcement(&mut self, target: Ip6) {
        let mut i = 0;
        while i < self.announcements.len() {
            if let Some(a) = self.announcements.get(i)
                && a.target == target
            {
                if a.due > u128::from(self.now)
                    || a.sent >= a.limit
                    || !self.assigned(target)
                    || !self.announcement_ready(target)
                {
                    return;
                }
                let packet = self.na_packet(target, all_nodes(), false, a.override_);
                if let Some(a) = self.announcements.get_mut(i) {
                    // The guard established sent < limit <= 3.
                    a.sent += 1;
                    // A u64 clock plus 1000 * a u64 retransmission timer is below 2^75.
                    a.due = u128::from(self.now) + 1000 * self.retrans_timer;
                }
                self.mark_na(target);
                self.emit(Output::Ipv6(multicast_mac(all_nodes()), packet), false);
                return;
            }
            i += 1;
        }
    }

    /// Lean `expireAddress`, RFC 4862 section 5.5.4.
    pub(crate) fn expire_address(&mut self, address: Ip6) {
        let Some(mut a) = self.local_address(address) else {
            return;
        };
        if !alive(self.now, a.valid_until) {
            self.remove_address(address);
            self.emit(Output::Invalidated(address), false);
        } else if a.status == AddressStatus::Preferred && !alive(self.now, a.preferred_until) {
            a.status = AddressStatus::Deprecated;
            self.replace_address(a);
            self.emit(Output::Deprecated(address), false);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::updated_valid;
    use crate::types::Lifetime;

    #[test]
    fn valid_lifetime_floor_and_authentication_follow_remaining_time() {
        assert_eq!(
            updated_valid(100, Some(10_000_100), Lifetime::Seconds(0), false),
            Some(7_200_100)
        );
        assert_eq!(
            updated_valid(100, Some(3_600_100), Lifetime::Seconds(0), false),
            Some(3_600_100)
        );
        assert_eq!(
            updated_valid(100, Some(3_600_100), Lifetime::Seconds(0), true),
            Some(100)
        );
        assert_eq!(
            updated_valid(100, Some(10_000_100), Lifetime::Seconds(0), true),
            Some(7_200_100)
        );
        assert_eq!(
            updated_valid(100, None, Lifetime::Seconds(0), true),
            Some(7_200_100)
        );
        assert_eq!(
            updated_valid(100, Some(100), Lifetime::Infinity, false),
            None
        );
    }

    #[test]
    fn valid_lifetime_accepts_growth_and_preserves_exact_floor() {
        assert_eq!(
            updated_valid(100, Some(3_600_100), Lifetime::Seconds(3601), false),
            Some(3_601_100)
        );
        assert_eq!(
            updated_valid(100, Some(7_200_100), Lifetime::Seconds(0), false),
            Some(7_200_100)
        );
        assert_eq!(
            updated_valid(100, Some(7_200_101), Lifetime::Seconds(0), false),
            Some(7_200_100)
        );
        assert_eq!(
            updated_valid(u64::MAX, None, Lifetime::Seconds(u64::MAX), false),
            Some(u128::from(u64::MAX) * 1001)
        );
    }
}
