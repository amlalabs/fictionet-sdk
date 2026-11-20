//! The runnable transitions of `LinkEngineSpec`.

use crate::draw::{Draw, Draws, Keyed, reachable_sample};
use crate::ordered::Rows;
use crate::types::*;
use fictionet_core::Stream;

/// Extra outputs one complete action can temporarily append before admission.
/// Address retirement and DAD need four events per local address. Reinitializing
/// returns N * Q queued packets and invalidates L addresses before filtering ND.
/// Reinstalling those addresses needs at most four more events each, hence 5 L.
/// A received RA adds at most four events per option. Delayed replies may resolve
/// Y neighbors; ARP service adds A polls and P requests; Z announcements add one
/// each. Eight cover RS, RA parameters, and initialization's final events.
pub const fn output_growth(
    l: usize,
    n: usize,
    q: usize,
    y: usize,
    a: usize,
    p: usize,
    z: usize,
) -> u128 {
    5 * l as u128
        + n as u128 * q as u128
        + 4 * ND_OPTIONS as u128
        + y as u128 * (q as u128 + 1)
        + a as u128
        + p as u128
        + z as u128
        + 8
}

/// One interface's `State` (RFC 826, RFC 4861 sections 5 and 6.3.2, RFC 4862 section 5.2).
#[derive(Clone)]
pub struct Link<
    B,
    const A: usize = 257,
    const P: usize = 257,
    const H: usize = 257,
    const N: usize = 514,
    const Q: usize = 3,
    const D: usize = 257,
    const R: usize = 16,
    const X: usize = 32,
    const L: usize = 8448,
    const Y: usize = 257,
    const Z: usize = 257,
    const O: usize = 180000,
> {
    pub(crate) config: Config,
    pub(crate) now: u64,
    pub(crate) ipv6_enabled: bool,
    pub(crate) arp: Rows<ArpEntry, A>,
    pub(crate) arp_pending: Rows<Packet4<B>, P>,
    pub(crate) last_arp: Rows<(Ip4, u128), H>,
    pub(crate) neighbors: Rows<Neighbor<B, Q>, N>,
    pub(crate) destinations: Rows<Destination, D>,
    pub(crate) prefixes: Rows<Prefix, X>,
    pub(crate) routers: Rows<Router, R>,
    pub(crate) router_cursor: RouterCursor<R>,
    pub(crate) router_tried: Rows<Ip6, D>,
    pub(crate) addresses: Rows<LocalAddress, L>,
    pub(crate) last_ns: Rows<(Ip6, u128), H>,
    pub(crate) last_na: Rows<(Ip6, u128), H>,
    pub(crate) link_mtu: u16,
    pub(crate) cur_hop_limit: u8,
    pub(crate) base_reachable_time: u128,
    pub(crate) reachable_time: u128,
    pub(crate) randomize_at: u128,
    pub(crate) retrans_timer: u128,
    pub(crate) rs_sent: u64,
    pub(crate) rs_due: u128,
    pub(crate) rs_stopped: bool,
    pub(crate) saw_ra: bool,
    pub(crate) reported_no_routers: bool,
    pub(crate) delayed: Rows<Delayed<B>, Y>,
    pub(crate) announcements: Rows<Announcement, Z>,
    pub(crate) out: Rows<Output<B>, O>,
    entropy: Stream,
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
    /// Copies mutable state while the caller retains its IPv4 configuration.
    fn snapshot(&self) -> Self {
        Self {
            config: self.config.without_ipv4(),
            now: self.now,
            ipv6_enabled: self.ipv6_enabled,
            arp: self.arp.clone(),
            arp_pending: self.arp_pending.clone(),
            last_arp: self.last_arp.clone(),
            neighbors: self.neighbors.clone(),
            destinations: self.destinations.clone(),
            prefixes: self.prefixes.clone(),
            routers: self.routers.clone(),
            router_cursor: self.router_cursor.clone(),
            router_tried: self.router_tried.clone(),
            addresses: self.addresses.clone(),
            last_ns: self.last_ns.clone(),
            last_na: self.last_na.clone(),
            link_mtu: self.link_mtu,
            cur_hop_limit: self.cur_hop_limit,
            base_reachable_time: self.base_reachable_time,
            reachable_time: self.reachable_time,
            randomize_at: self.randomize_at,
            retrans_timer: self.retrans_timer,
            rs_sent: self.rs_sent,
            rs_due: self.rs_due,
            rs_stopped: self.rs_stopped,
            saw_ra: self.saw_ra,
            reported_no_routers: self.reported_no_routers,
            delayed: self.delayed.clone(),
            announcements: self.announcements.clone(),
            out: self.out.clone(),
            entropy: self.entropy.clone(),
        }
    }

    /// `initial` for valid configuration and sufficient speculative storage.
    /// RFC 4861 section 6.3.2 and RFC 4862 sections 5.3 and 5.4.
    pub fn new(config: Config) -> Option<Self> {
        if !Self::fits(&config) {
            return None;
        }
        let mut entropy = Stream::new(config.seed);
        let mut draws = Keyed::draw(&mut entropy);
        let mut link = Self::initial(config, &mut draws);
        link.entropy = entropy;
        Some(link)
    }

    /// `initial` with supplied choices, after validating configuration and storage.
    /// RFC 4861 section 6.3.2 and RFC 4862 section 5.4.
    pub fn new_with(config: Config, c: &mut impl Draws) -> Option<Self> {
        if !Self::fits(&config) {
            return None;
        }
        Some(Self::initial(config, c))
    }

    /// `Config.Valid` plus storage for each action's transient rows.
    pub fn fits(c: &Config) -> bool {
        let work = u128::from(c.work_capacity);
        let growth = output_growth(L, N, Q, Y, A, P, Z);
        c.valid()
            && c.identifier_derived()
            && RouterCursor::<R>::fits()
            && A as u128 > work
            && P as u128 > work
            && H as u128 > work
            && N as u128 > work + Y as u128
            && D as u128 > work
            && L as u128 > work + ND_OPTIONS as u128
            && Y as u128 > work
            && Z as u128 > work
            && u128::from(c.queue_capacity) <= Q as u128
            && u128::from(c.router_capacity) <= R as u128
            && u128::from(c.prefix_capacity) <= X as u128
            && u128::from(c.output_capacity) + growth <= O as u128
    }

    /// `initial`: RFC 4861 sections 6.3.2, 6.3.3 and 6.3.7; RFC 4862 sections 5.3 and 5.4.
    fn initial(config: Config, c: &mut impl Draws) -> Self {
        let entropy = Stream::new(config.seed);
        let hop = config.default_hop_limit;
        let mtu = config.manual_mtu.unwrap_or(1500);
        let mut s = Self {
            config,
            now: 0,
            ipv6_enabled: true,
            arp: Rows::new(),
            arp_pending: Rows::new(),
            last_arp: Rows::new(),
            neighbors: Rows::new(),
            destinations: Rows::new(),
            prefixes: Rows::new(),
            routers: Rows::new(),
            router_cursor: RouterCursor::new(),
            router_tried: Rows::new(),
            addresses: Rows::new(),
            last_ns: Rows::new(),
            last_na: Rows::new(),
            link_mtu: mtu,
            cur_hop_limit: hop,
            base_reachable_time: 30000,
            reachable_time: reachable_sample(c, 30000),
            randomize_at: 7200000,
            retrans_timer: 1000,
            rs_sent: 0,
            rs_due: u128::from(c.sample(Draw::Fixed(1), 1000)),
            rs_stopped: false,
            saw_ra: false,
            reported_no_routers: false,
            delayed: Rows::new(),
            announcements: Rows::new(),
            out: Rows::new(),
            entropy,
        };
        s.emit(Output::Listen(all_nodes()), false);
        s.emit(Output::Join(all_nodes()), false);
        s.install_link_local(c);
        s
    }

    fn install_link_local(&mut self, c: &mut impl Draws) {
        let mut address = LocalAddress::new(self.own_link_local());
        address.autoconfigured = true;
        address.hardware_derived = self.config.hardware_derived_id;
        address.prefix_length = 64;
        self.install_address(address, c, false, false);
    }

    /// `linkLocalAddress`: RFC 4862 section 5.3 and RFC 2464 section 5.
    pub fn own_link_local(&self) -> Ip6 {
        crate::link_local_address(self.config.interface_id)
    }

    /// The host's current clock, in milliseconds.
    pub const fn now(&self) -> u64 {
        self.now
    }

    /// `currentLinkAddress`: RFC 2464 section 6 and RFC 4861 section 4.6.1.
    pub(crate) fn current_link_address(&self, mut p: Packet6<B>) -> Packet6<B> {
        if let Content::Nd(m) = &mut p.content {
            let mut i = 0;
            while i < m.options.len() {
                let option = m.options.get(i).expect("live option");
                match option {
                    NdOption::SourceLinkAddr(_) => {
                        m.options.set(i, NdOption::SourceLinkAddr(self.config.mac));
                    }
                    NdOption::TargetLinkAddr(_) => {
                        m.options.set(i, NdOption::TargetLinkAddr(self.config.mac));
                    }
                    _ => {}
                }
                i += 1;
            }
        }
        p
    }

    /// `emit`: RFC 826 and RFC 4861 sections 5.2 and 7.2.2 ordered effects.
    pub(crate) fn emit(&mut self, o: Output<B>, front: bool) {
        let output = match o {
            Output::Ipv6(mac, p) => Output::Ipv6(mac, self.current_link_address(p)),
            other => other,
        };
        let result = if front {
            self.out.prepend(output)
        } else {
            self.out.push(output)
        };
        assert!(
            result.is_ok(),
            "physical output storage covers the whole action"
        );
    }

    /// `arpReservations`: RFC 1122 section 2.3.2.1, ordered eraseDups.
    pub(crate) fn arp_reservations(&self) -> Rows<Ip4, H> {
        let mut result = Rows::new();
        let mut i = 0;
        while i < self.last_arp.len() {
            add_unique(&mut result, self.last_arp.get(i).expect("row").0);
            i += 1;
        }
        i = 0;
        while i < self.arp.len() {
            add_unique(&mut result, self.arp.get(i).expect("row").spa);
            i += 1;
        }
        i = 0;
        while i < self.arp_pending.len() {
            add_unique(
                &mut result,
                self.arp_pending.get(i).expect("row").destination,
            );
            i += 1;
        }
        result
    }

    /// `nsReservations`: RFC 4861 section 7.3.3 and RFC 4862 section 5.4.
    pub(crate) fn ns_reservations(&self) -> Rows<Ip6, L> {
        let mut result = Rows::new();
        let mut i = 0;
        while i < self.last_ns.len() {
            add_unique(&mut result, self.last_ns.get(i).expect("row").0);
            i += 1;
        }
        i = 0;
        while i < self.neighbors.len() {
            add_unique(&mut result, self.neighbors.get(i).expect("row").address);
            i += 1;
        }
        i = 0;
        while i < self.addresses.len() {
            add_unique(&mut result, self.addresses.get(i).expect("row").address);
            i += 1;
        }
        i = 0;
        while i < self.delayed.len() {
            add_unique(
                &mut result,
                self.delayed.get(i).expect("row").packet.destination,
            );
            i += 1;
        }
        result
    }

    /// `naReservations`: RFC 4861 section 7.2.6.
    pub(crate) fn na_reservations(&self) -> Rows<Ip6, L> {
        let mut result = Rows::new();
        let mut i = 0;
        while i < self.last_na.len() {
            add_unique(&mut result, self.last_na.get(i).expect("row").0);
            i += 1;
        }
        i = 0;
        while i < self.addresses.len() {
            add_unique(&mut result, self.addresses.get(i).expect("row").address);
            i += 1;
        }
        i = 0;
        while i < self.announcements.len() {
            add_unique(&mut result, self.announcements.get(i).expect("row").target);
            i += 1;
        }
        result
    }

    /// `workReserve`: RFC 4861 sections 5.3 and 7.2 and RFC 4862 section 5.4.
    pub fn work_reserve(&self) -> u128 {
        // Row counts are usize; fitting physical objects bound their sum below 2^128.
        self.arp.len() as u128
            + self.arp_pending.len() as u128
            + 4 * self.addresses.len() as u128
            + (self.neighbors.len() as u128 + self.delayed.len() as u128)
                * (u128::from(self.config.queue_capacity) + 1)
            + self.announcements.len() as u128
            + self.destinations.len() as u128
            + self.prefixes.len() as u128
            + self.routers.len() as u128
            + self.router_tried.len() as u128
            + self.arp_reservations().len() as u128
            + self.ns_reservations().len() as u128
            + self.na_reservations().len() as u128
            + 5
    }

    /// `expireHistory`: RFC 1122 section 2.3.2.1 and RFC 4861 section 7.3.3.
    pub(crate) fn expire_history(&mut self) {
        let horizon = self.retrans_timer.max(4294967295);
        expire_cooldown(
            &mut self.last_arp,
            u128::from(self.config.arp_request_interval),
            self.now,
        );
        expire_cooldown(&mut self.last_ns, horizon, self.now);
        // horizon <= u64::MAX; 1000 * horizon < 2^74.
        expire_cooldown(&mut self.last_na, 1000 * horizon, self.now);
    }

    /// `expireCaches`: RFC 4861 sections 5.3 and 6.3.5, RFC 1122 section 2.3.2.1.
    pub(crate) fn expire_caches(&mut self, ipv4: &[Ip4]) {
        let old = self.arp.clone();
        let mut i = 0;
        while i < old.len() {
            self.validate_arp_entry(old.get(i).expect("row").spa, ipv4);
            i += 1;
        }
        i = 0;
        while i < self.prefixes.len() {
            if alive(self.now, self.prefixes.get(i).expect("row").expires) {
                i += 1;
            } else {
                self.prefixes.remove(i);
            }
        }
        let routers = self.routers.clone();
        i = 0;
        while i < routers.len() {
            let row = routers.get(i).expect("row");
            if row.expires <= u128::from(self.now) {
                self.remove_router(row.address);
            }
            i += 1;
        }
    }

    /// `tick`: RFC 4861 sections 6.3, 7.2 and 7.3; RFC 4862 section 5.4.
    pub(crate) fn tick(&mut self, c: &mut impl Draws, ipv4: &[Ip4]) {
        // The machine calls tick only when now < a caller's u64 time.
        assert!(self.now < u64::MAX);
        self.now += 1;
        self.expire_history();
        self.expire_caches(ipv4);
        let pending = self.arp_pending.clone();
        let mut i = 0;
        while i < pending.len() {
            self.service_arp(pending.get(i).expect("row"));
            i += 1;
        }
        if !self.ipv6_enabled {
            return;
        }
        if self.randomize_at <= u128::from(self.now) {
            self.reachable_time = reachable_sample(c, self.base_reachable_time);
            // now + 7200000 < 2^65.
            self.randomize_at = u128::from(self.now) + 7200000;
        }
        self.tick_addresses();
        self.tick_neighbors();
        self.service_rs();
        self.tick_delayed();
        let announcements = self.announcements.clone();
        i = 0;
        while i < announcements.len() {
            self.service_announcement(announcements.get(i).expect("row").target);
            i += 1;
        }
    }

    fn tick_addresses(&mut self) {
        let addresses = self.addresses.clone();
        let mut i = 0;
        while i < addresses.len() {
            self.expire_address(addresses.get(i).expect("row").address);
            i += 1;
        }
        let addresses = self.addresses.clone();
        i = 0;
        while i < addresses.len() {
            self.service_dad(addresses.get(i).expect("row").address);
            i += 1;
        }
    }
    fn tick_neighbors(&mut self) {
        let neighbors = self.neighbors.clone();
        let mut i = 0;
        while i < neighbors.len() {
            self.service_neighbor(neighbors.get(i).expect("row").address);
            i += 1;
        }
    }
    fn tick_delayed(&mut self) {
        let delayed = self.delayed.clone();
        let mut i = 0;
        while i < self.delayed.len() {
            if self.delayed.get(i).expect("row").due <= u128::from(self.now) {
                self.delayed.remove(i);
            } else {
                i += 1;
            }
        }
        i = 0;
        while i < delayed.len() {
            let row = delayed.get(i).expect("row");
            if row.due <= u128::from(self.now) && self.assigned(row.packet.source) {
                self.send_to_hop(row.packet.clone(), row.packet.destination);
            }
            i += 1;
        }
    }

    /// `linkAddressChanged`: RFC 4861 section 7.2.6 independent announcement series.
    pub(crate) fn link_address_changed(&mut self, mac: Mac, c: &mut impl Draws) {
        if mac == self.config.mac || !mac[0].is_multiple_of(2) {
            return;
        }
        self.config.mac = mac;
        self.announcements.clear();
        let mut i = 0;
        while i < self.addresses.len() {
            let address = self.addresses.get(i).expect("row").address;
            self.announce_address(address, c);
            i += 1;
        }
        i = 0;
        while i < self.out.len() {
            let output = self.out.get(i).expect("row").clone();
            if let Output::Ipv6(dst, packet) = output {
                self.out
                    .set(i, Output::Ipv6(dst, self.current_link_address(packet)));
            }
            i += 1;
        }
    }

    fn announce_address(&mut self, address: Ip6, c: &mut impl Draws) {
        if !self.assigned(address) {
            return;
        }
        let override_ = c.sample(Draw::Address(address, 4), 1) == 1;
        let limit = c.sample(Draw::Address(address, 5), 3) as u8;
        // now + a draw at most 1000 < 2^65.
        let due = u128::from(self.now) + u128::from(c.sample(Draw::Address(address, 6), 1000));
        assert!(
            self.announcements
                .push(Announcement {
                    target: address,
                    override_,
                    sent: 0,
                    limit,
                    due
                })
                .is_ok()
        );
    }

    /// `reinitialize`: RFC 4861 sections 6.3.7 and 7.2.1; RFC 4862 sections 5.4 and 5.7.
    pub(crate) fn reinitialize(&mut self, c: &mut impl Draws) {
        let addresses = self.addresses.clone();
        let neighbors = self.neighbors.clone();
        let mut i = 0;
        while i < neighbors.len() {
            self.fail_neighbor(neighbors.get(i).expect("row").address);
            i += 1;
        }
        i = 0;
        while i < addresses.len() {
            self.emit(
                Output::Invalidated(addresses.get(i).expect("row").address),
                false,
            );
            i += 1;
        }
        self.reset_discovery(c);
        self.emit(Output::Listen(all_nodes()), false);
        self.emit(Output::Join(all_nodes()), false);
        i = 0;
        while i < addresses.len() {
            let address = *addresses.get(i).expect("row");
            self.reinstall_live_address(address, c);
            i += 1;
        }
        self.install_link_local(c);
    }

    fn reinstall_live_address(&mut self, address: LocalAddress, c: &mut impl Draws) {
        if !alive(self.now, address.valid_until) {
            return;
        }
        self.install_address(address, c, false, false);
    }

    fn reset_discovery(&mut self, c: &mut impl Draws) {
        self.ipv6_enabled = true;
        self.rs_sent = 0;
        self.rs_stopped = false;
        self.saw_ra = false;
        self.reported_no_routers = false;
        // now + a draw at most 1000 < 2^65.
        self.rs_due = u128::from(self.now) + u128::from(c.sample(Draw::Fixed(1), 1000));
        self.addresses.clear();
        self.neighbors.clear();
        self.destinations.clear();
        self.prefixes.clear();
        self.routers.clear();
        self.router_cursor = RouterCursor::new();
        self.router_tried.clear();
        self.arp.clear();
        self.arp_pending.clear();
        self.delayed.clear();
        self.announcements.clear();
        let mut i = 0;
        while i < self.out.len() {
            if self.out.get(i).expect("row").is_nd() {
                self.out.remove(i);
            } else {
                i += 1;
            }
        }
    }

    /// `rawEffects`: RFC 4861 sections 5 through 8 and RFC 4862 section 5.
    pub(crate) fn raw_effects(
        &mut self,
        a: &Action<B>,
        c: &mut impl Draws,
        ipv4: &[Ip4],
    ) -> Option<Output<B>> {
        match a {
            Action::Tick => self.tick(c, ipv4),
            Action::Send4(p) => self.send4(p.clone(), ipv4),
            Action::Arp(p) => self.receive_arp(p, ipv4),
            Action::Send6(p) => self.send6(p.clone()),
            Action::Nd(ip, m, auth) => self.receive_nd(ip, m, *auth, c),
            Action::Install(address) => {
                if self.ipv6_enabled {
                    let mut address = *address;
                    address.hardware_derived = false;
                    address.autoconfigured = false;
                    self.install_address(address, c, false, false);
                }
            }
            Action::Withdraw(address) => {
                if self.local_address(*address).is_some() {
                    self.remove_address(*address);
                    self.emit(Output::Invalidated(*address), false);
                }
            }
            Action::Progress(hop) => {
                if self.ipv6_enabled {
                    self.confirm(*hop);
                }
            }
            Action::LinkFailure(address) => self.fail_neighbor(*address),
            Action::CollectNeighbor(address) => self.collect_neighbor(*address),
            Action::CollectDestination(address) => self.collect_destination(*address),
            Action::ArpFailure(address) => self.fail_arp(*address),
            Action::Reinitialize => self.reinitialize(c),
            Action::LinkAddressChanged(mac) => self.link_address_changed(*mac, c),
            Action::Drain => return self.out.remove(0),
        }
        None
    }

    /// `collectFor`: RFC 4861 section 5.3 finite optional cache collection.
    pub(crate) fn collect_for(
        &mut self,
        mut fuel: usize,
        a: &Action<B>,
        c: &mut impl Draws,
        ipv4: &[Ip4],
    ) {
        while fuel > 0 {
            let mut next = self.snapshot();
            next.raw_effects(a, c, ipv4);
            if next.work_reserve() <= u128::from(next.config.work_capacity) {
                return;
            }
            self.collect_one();
            fuel -= 1;
        }
    }

    /// `effects`: RFC 4861 section 5.3 collection before complete mandatory effects.
    pub(crate) fn effects(
        &mut self,
        a: &Action<B>,
        c: &mut impl Draws,
        ipv4: &[Ip4],
    ) -> Option<Output<B>> {
        if matches!(
            a,
            Action::Arp(_) | Action::Nd(..) | Action::Send4(_) | Action::Send6(_)
        ) {
            let fuel = self.neighbors.len() + self.arp.len() + self.destinations.len();
            self.collect_for(fuel, a, c, ipv4);
        }
        self.raw_effects(a, c, ipv4)
    }

    /// `step`: atomic runtime and output admission (RFC 826; RFC 4861 sections 5 and 7).
    pub fn step_with(&mut self, a: Action<B>, c: &mut impl Draws) -> Option<Output<B>> {
        self.step_sampled(a, c)
    }

    fn step_sampled(&mut self, a: Action<B>, c: &mut impl Draws) -> Option<Output<B>> {
        match self.admit(&a, c) {
            Ok(output) => output,
            Err(refusal) => Some(refusal),
        }
    }

    /// `step` on a borrowed action: its result when admitted, and when
    /// refused the refusal, with the state as it was.
    fn admit(&mut self, a: &Action<B>, c: &mut impl Draws) -> Result<Option<Output<B>>, Output<B>> {
        let mut next = self.snapshot();
        let output = next.effects(a, c, &self.config.ipv4);
        let rows = next.work_reserve() <= u128::from(next.config.work_capacity);
        let out = next.out.len() as u128 <= u128::from(next.config.output_capacity);
        if matches!(a, Action::Drain) || rows && out {
            core::mem::swap(&mut next.config.ipv4, &mut self.config.ipv4);
            *self = next;
            Ok(output)
        } else {
            Err(if a.trusted() {
                Output::Busy
            } else if out {
                Output::Full
            } else {
                Output::Blocked
            })
        }
    }

    /// `step` for a received frame's action (`LinkMachine.Offer`): `None`
    /// when the action was admitted, and the action itself, unconsumed,
    /// when it was refused, so that its frame can wait and be offered again.
    pub(crate) fn offer(&mut self, a: Action<B>) -> Option<Action<B>> {
        let mut c = Keyed::draw(&mut self.entropy);
        match self.admit(&a, &mut c) {
            Ok(_) => None,
            Err(_) => Some(a),
        }
    }

    /// `step` with the next action's `ChaCha20` choices (`Keyed`).
    pub fn step(&mut self, a: Action<B>) -> Option<Output<B>> {
        let mut c = Keyed::draw(&mut self.entropy);
        self.step_sampled(a, &mut c)
    }
}

fn add_unique<T: PartialEq, const C: usize>(rows: &mut Rows<T, C>, item: T) {
    let mut i = 0;
    while i < rows.len() {
        if rows.get(i).expect("row") == &item {
            return;
        }
        i += 1;
    }
    assert!(
        rows.push(item).is_ok(),
        "reservation storage includes speculative keys"
    );
}

fn expire_cooldown<K, const C: usize>(rows: &mut Rows<(K, u128), C>, interval: u128, now: u64) {
    let mut i = 0;
    while i < rows.len() {
        // Stored times are <= u64::MAX; the largest interval is 1000*u64::MAX, sum < 2^75.
        if rows.get(i).expect("row").1 + interval <= u128::from(now) {
            rows.remove(i);
        } else {
            i += 1;
        }
    }
}
