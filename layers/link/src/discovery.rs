//! The link's Neighbor Discovery: messages received (RFC 4861 sections
//! 6.3.4, 7.2.3 and 7.2.5; RFC 4862 sections 5.4.3 and 5.4.4), messages
//! sent (sections 6.3.7, 7.2.2, 7.2.4 and 7.3.3; RFC 4862 section 5.4.2),
//! and the timers of the Neighbor Cache, the tests of tentative addresses,
//! the Default Router List and Router Solicitation.

use fictionet_proto_link::ndp;

use crate::nd::{
    self, ALL_NODES, ALL_ROUTERS, Actions, DELAY_FIRST_PROBE_TIME_MS, Entry, Event, IsRouter,
    MAX_ETHERNET_MTU, MAX_RTR_SOLICITATION_DELAY_MS, MAX_RTR_SOLICITATIONS, MIN_LINK_MTU,
    NO_NEIGHBOUR6, NO_OWN, NO_ROUTER6, Neighbour6, Own, OwnState, RTR_SOLICITATION_INTERVAL_MS,
    Reach, Routers, Solicit, Verdict,
};
use crate::ndwire::{self, Envelope, LinkOption, NdOut, Read};
use crate::{Link, Medium, Memory, Owed};
use fictionet_interface_packets::{AddressReport, AddressRequest, Confirm, LinkParameters};

/// Whether a step confirms the neighbour's reachability (RFC 4861 section
/// 7.3.1): a solicited advertisement or advice from above.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Confirmed {
    /// It does not.
    No,
    /// It does.
    Yes,
}

impl<M: Memory> Link<M> {
    /// An IPv6 packet `p` from the link: true when it holds a Neighbor
    /// Discovery message, which is taken here (acted on when valid and for
    /// this interface, else silently discarded) and not handed up.
    #[inline(never)]
    pub fn discovery(&mut self, now: u64, p: &[u8]) -> bool {
        let Some(envelope) = ndwire::envelope(p) else {
            return false;
        };
        // While the queue of frames owed or upward records is full, the
        // message is not read: the link owes an output and has no room for
        // an answer, and the message is lost as one lost on the wire.
        if (self.owed_len == self.owed.as_ref().len()) | (self.owed_up_len == crate::OWED_UP) {
            return true;
        }
        // A test that ended by `now` has its verdict before the message is
        // read (RFC 4862 section 5.4).
        if now >= self.due {
            self.timers(now);
            if (self.owed_len == self.owed.as_ref().len()) | (self.owed_up_len == crate::OWED_UP) {
                return true;
            }
        }
        if !self.nd.listens(envelope.destination) {
            return true;
        }
        let Some(read) = ndwire::read(p, &envelope, self.nd.owned(), &self.nd.dests) else {
            return true;
        };
        match read.header {
            ndp::Header::NeighborSolicitation { target } => {
                self.solicited(now, &envelope, target, read.slla);
            }
            ndp::Header::NeighborAdvertisement {
                router,
                solicited,
                overrides,
                target,
            } => {
                self.advertised(now, target, (router, solicited, overrides), read.tlla);
            }
            ndp::Header::RouterAdvertisement { .. } => {
                self.router_advertised(now, &envelope, &read);
            }
            ndp::Header::Redirect {
                target,
                destination,
            } => {
                self.redirected(now, target, destination, read.tlla);
            }
            ndp::Header::RouterSolicitation => {}
        }
        true
    }

    /// A valid Neighbor Solicitation for `target` (RFC 4861 sections 7.2.3
    /// and 7.2.4; RFC 4862 section 5.4.3): for a tentative address, the
    /// test's; for an assigned one, the source learned and the solicitation
    /// answered.
    fn solicited(&mut self, now: u64, envelope: &Envelope, target: u128, slla: Option<[u8; 6]>) {
        let source = envelope.source;
        let at = self.nd.own_place(target);
        if at == self.nd.own_len {
            return;
        }
        let own = self.nd.own.as_ref()[at];
        if matches!(own.state, OwnState::Tentative) {
            let (dad, verdict) = nd::dad_on_ns(self.nd.loopback, source, own.dad);
            self.nd.own.as_mut()[at].dad = dad;
            if matches!(verdict, Verdict::Duplicate) {
                self.found_duplicate(at);
            }
            return;
        }
        if !matches!(own.state, OwnState::Assigned) {
            return;
        }
        let before = self.nd.entry(source);
        let after = nd::ns_learn(source, slla, before);
        self.apply6(now, source, after, nd::NO_ACTIONS, Confirmed::No);
        let reply = nd::na_reply(
            false,
            self.address,
            source,
            envelope.destination,
            target,
            own.anycast,
            false,
            true,
        );
        let to = if reply.destination == ALL_NODES {
            Some(nd::group_link(ALL_NODES))
        } else {
            self.nd.resolved(reply.destination)
        };
        let Some(to) = to else {
            // A unicast solicitation without its source's address: the
            // answer needs address resolution first (section 7.2.4).
            self.resolve6(now, source);
            return;
        };
        let option = if reply.tlla.is_some() {
            LinkOption::Target
        } else {
            LinkOption::Nothing
        };
        let _ = self.owe_nd(NdOut {
            header: ndp::Header::NeighborAdvertisement {
                router: reply.router,
                solicited: reply.solicited,
                overrides: reply.overrides,
                target,
            },
            source: target,
            destination: reply.destination,
            to,
            option,
        });
    }

    /// A valid Neighbor Advertisement for `target` with flags (R, S, O)
    /// (RFC 4861 section 7.2.5; RFC 4862 section 5.4.4): for a tentative
    /// address, a duplicate; for an address of this interface, nothing; else
    /// the target's entry updated.
    fn advertised(
        &mut self,
        now: u64,
        target: u128,
        flags: (bool, bool, bool),
        tlla: Option<[u8; 6]>,
    ) {
        let at = self.nd.own_place(target);
        if at < self.nd.own_len {
            if matches!(self.nd.own.as_ref()[at].state, OwnState::Tentative) {
                self.found_duplicate(at);
            }
            return;
        }
        let (router, solicited, overrides) = flags;
        let before = self.nd.entry(target);
        let (after, actions) = nd::na_update(router, solicited, overrides, tlla, before);
        let confirmed = if solicited {
            Confirmed::Yes
        } else {
            Confirmed::No
        };
        self.apply6(now, target, after, actions, confirmed);
    }

    /// A valid Router Advertisement (RFC 4861 section 6.3.4): its source's
    /// entry, the host variables, and the Default Router List. One with a
    /// nonzero Router Lifetime ends the solicitations (section 6.3.7).
    fn router_advertised(&mut self, now: u64, envelope: &Envelope, read: &Read) {
        let ndp::Header::RouterAdvertisement {
            cur_hop_limit,
            router_lifetime,
            reachable_time,
            retrans_timer,
            ..
        } = read.header
        else {
            return;
        };
        let source = envelope.source;
        let before = self.nd.entry(source);
        let after = nd::ra_learn(read.slla, before);
        self.apply6(now, source, after, nd::NO_ACTIONS, Confirmed::No);
        let old_hop = self.nd.cur_hop_limit;
        let old_mtu = self.nd.link_mtu;
        if cur_hop_limit != 0 {
            self.nd.cur_hop_limit = cur_hop_limit;
        }
        let reachable = u64::from(reachable_time);
        if (reachable != 0) & (reachable != self.nd.base_reachable_ms) {
            self.nd.base_reachable_ms = reachable;
            self.nd.reachable_ms = self.nd.sample_reachable(reachable);
        }
        if retrans_timer != 0 {
            self.nd.retrans_ms = u64::from(retrans_timer);
        }
        if (read.mtu >= MIN_LINK_MTU) & (read.mtu <= MAX_ETHERNET_MTU) {
            self.nd.link_mtu = read.mtu;
        }
        if (self.nd.cur_hop_limit != old_hop) | (self.nd.link_mtu != old_mtu) {
            let _ = self.owe_up(crate::OwedUp::Parameters(self.parameters()));
        }
        self.router_lifetime(now, source, router_lifetime);
        if router_lifetime != 0 {
            self.nd.solicit_at = u64::MAX;
        }
    }

    /// The Default Router List after an advertisement from `router` with
    /// Router Lifetime `seconds` (RFC 4861 section 6.3.4): zero times the
    /// entry out at once; otherwise it is kept that long, a new router
    /// taking an empty place or the one whose lifetime ends first.
    fn router_lifetime(&mut self, now: u64, router: u128, seconds: u16) {
        let mut at = self.router_place(router);
        if seconds == 0 {
            if at < self.nd.routers_len() {
                self.nd.routers.as_mut()[at] = NO_ROUTER6;
                self.nd.drop_router(router);
                self.nd.generation += 1;
            }
            return;
        }
        #[allow(clippy::cast_lossless, reason = "From is not const")]
        let until = active_at(now.saturating_add(1000 * (seconds as u64)));
        if at == self.nd.routers_len() {
            at = self.router_victim();
            self.nd.generation += 1;
        }
        self.nd.routers.as_mut()[at] = nd::Router6 {
            address: router,
            until,
        };
        self.schedule(until);
    }

    /// The router place a new router takes.
    fn router_victim(&self) -> usize {
        let empty = self.router_place(0);
        if empty < self.nd.routers_len() {
            return empty;
        }
        let routers = self.nd.routers.as_ref();
        let mut best = 0;
        let mut best_until = routers[0].until;
        let mut r = 1;
        while r < routers.len() {
            let until = routers[r].until;
            if until < best_until {
                best = r;
                best_until = until;
            }
            r += 1;
        }
        best
    }

    /// Where `router` is on the Default Router List (zero: an empty
    /// place), or `self.nd.routers_len()`.
    fn router_place(&self, router: u128) -> usize {
        let routers = self.nd.routers.as_ref();
        let mut at = 0;
        while at < routers.len() {
            if routers[at].address == router {
                return at;
            }
            at += 1;
        }
        routers.len()
    }

    /// Takes `router` off the Default Router List (RFC 4861 section 7.2.5:
    /// a router that becomes a host).
    fn remove_router(&mut self, router: u128) {
        if router == 0 {
            return;
        }
        let routers = self.nd.routers.as_mut();
        let mut removed = 0;
        let mut at = 0;
        while at < routers.len() {
            if routers[at].address == router {
                routers[at] = NO_ROUTER6;
                removed += 1;
            }
            at += 1;
        }
        self.nd.drop_router(router);
        self.nd.generation += removed;
    }

    /// The tentative address at `at` is a duplicate: never assigned (RFC
    /// 4862 section 5.4.5).
    fn found_duplicate(&mut self, at: usize) {
        let address = self.nd.own.as_ref()[at].address;
        self.nd.own.as_mut()[at].state = OwnState::Duplicate;
        self.nd.own.as_mut()[at].deadline = u64::MAX;
        self.nd.generation += 1;
        let _ = self.owe_up(crate::OwedUp::Address(AddressReport::Duplicate {
            address,
            ipv6_disabled: false,
        }));
    }

    /// Puts `after`, the new entry of the neighbour `address`, into the
    /// cache with the timer its state runs (RFC 4861 section 7.3.3), and
    /// does `actions`.
    pub fn apply6(
        &mut self,
        now: u64,
        address: u128,
        after: Option<Entry>,
        actions: Actions,
        confirmed: Confirmed,
    ) {
        if matches!(actions.routers, Routers::Remove) {
            self.remove_router(address);
        }
        if matches!(actions.queued, nd::Queued::Unreachable) {
            let _ = self.owe_up(crate::OwedUp::Unreachable(address));
        }
        let mut at = self.nd.place(address);
        let Some(en) = after else {
            if at < self.nd.cache_len() {
                self.nd.cache.as_mut()[at] = NO_NEIGHBOUR6;
            }
            return;
        };
        let fresh = at == self.nd.cache_len();
        if fresh {
            at = self.nd.victim();
        }
        let before = self.nd.cache.as_ref()[at];
        let moved = fresh | !same_reach(before.entry.reach, en.reach);
        let mut place = Neighbour6 {
            address,
            entry: en,
            deadline: before.deadline,
            sent: before.sent,
        };
        let confirms = matches!(confirmed, Confirmed::Yes) & matches!(en.reach, Reach::Reachable);
        if moved | confirms {
            place.sent = 0;
            place.deadline = match en.reach {
                Reach::Reachable => active_at(now.saturating_add(self.nd.reachable_ms)),
                Reach::Delay => active_at(now.saturating_add(DELAY_FIRST_PROBE_TIME_MS)),
                Reach::Stale | Reach::Incomplete | Reach::Probe => u64::MAX,
            };
        }
        if !matches!(actions.solicit, Solicit::Nothing) {
            place.sent = place.sent.saturating_add(1);
            place.deadline = active_at(now.saturating_add(self.nd.retrans_ms));
        }
        self.nd.cache.as_mut()[at] = place;
        self.schedule(place.deadline);
        self.solicit(address, en, actions.solicit);
    }

    /// Sends the solicitation `solicit` for the neighbour `target` (RFC 4861
    /// sections 7.2.2 and 7.3.3): to its solicited-node group, or to its
    /// cached link-layer address, from an assigned address, with this
    /// interface's link-layer address.
    fn solicit(&mut self, target: u128, en: Entry, solicit: Solicit) {
        let source = self.nd.assigned_source();
        if source == 0 {
            return;
        }
        let (destination, to) = match solicit {
            Solicit::Nothing => return,
            Solicit::Multicast => {
                let group = nd::solicited_node(target);
                (group, nd::group_link(group))
            }
            Solicit::Unicast => (target, en.link),
        };
        let _ = self.owe_nd(NdOut {
            header: ndp::Header::NeighborSolicitation { target },
            source,
            destination,
            to,
            option: LinkOption::Source,
        });
    }

    /// Queues a Neighbor Discovery message, if the codec writes it; answers
    /// whether it was queued.
    pub fn owe_nd(&mut self, out: NdOut) -> bool {
        if !ndwire::writable(&out, self.address) {
            return false;
        }
        self.owe(Owed::Nd(out))
    }

    /// Resolves the IPv6 neighbour `address` (RFC 4861 section 7.2.2): a new
    /// INCOMPLETE entry and a solicitation to its solicited-node group,
    /// retransmitted by the entry's timer. Nothing while the interface has
    /// no assigned address to send it from. The unit that waits for it
    /// stays in the layer above.
    pub fn resolve6(&mut self, now: u64, address: u128) {
        if (address == 0) | nd::is_multicast(address) {
            return;
        }
        if self.nd.place(address) < self.nd.cache_len() {
            return;
        }
        if self.nd.assigned_source() == 0 {
            return;
        }
        let router = if self.nd.is_router(address) {
            IsRouter::Yes
        } else {
            IsRouter::No
        };
        let (after, actions) = nd::nud_step(None, Event::Send(router));
        self.apply6(now, address, after, actions, Confirmed::No);
    }

    /// A valid Redirect (RFC 4861 section 8.3): the target's entry
    /// (`redirect_learn`), and the destination's next hop in the
    /// Destination Cache.
    fn redirected(&mut self, now: u64, target: u128, destination: u128, tlla: Option<[u8; 6]>) {
        let before = self.nd.entry(target);
        let after = nd::redirect_learn(target, destination, tlla, before);
        self.apply6(now, target, after, nd::NO_ACTIONS, Confirmed::No);
        self.nd.set_dest(destination, target);
    }

    /// A packet to `destination` goes to the neighbour `address`: the
    /// Destination Cache keeps its next hop (RFC 4861 section 5.2), and a
    /// STALE entry turns DELAY (section 7.3.3).
    #[inline(never)]
    pub fn sending6(&mut self, now: u64, address: u128, destination: u128) {
        self.nd.set_dest(destination, address);
        let at = self.nd.place(address);
        if at == self.nd.cache_len() {
            return;
        }
        let en = self.nd.cache.as_ref()[at].entry;
        if !matches!(en.reach, Reach::Stale) {
            return;
        }
        let (after, actions) = nd::nud_step(Some(en), Event::Send(en.router));
        self.apply6(now, address, after, actions, Confirmed::No);
    }

    /// Advice from above that the path to a neighbour works (`Confirm`,
    /// RFC 4861 section 7.3.1).
    pub fn confirm6(&mut self, now: u64, confirm: Confirm) {
        let address = confirm.neighbor;
        let before = self.nd.entry(address);
        let (after, actions) = nd::nud_step(before, Event::UpperConfirm);
        self.apply6(now, address, after, actions, Confirmed::Yes);
    }

    /// IP installs or withdraws an IPv6 address (`AddressRequest`, RFC 4862
    /// section 5.4). A unicast address, new or installed again, is tested
    /// before it is assigned; an anycast address is not tested (RFC 4862 section 5.4:
    /// "Duplicate Address Detection MUST NOT be performed on anycast
    /// addresses"), nor any on a bare IP link, which has no Neighbor
    /// Discovery, or when `DupAddrDetectTransmits` is zero. The first
    /// address ever installed on Ethernet enables the interface and starts the
    /// Router Solicitations, the first after a random delay of up to a
    /// second (RFC 4861 section 6.3.7). A withdrawn address leaves the
    /// interface.
    pub fn request(&mut self, now: u64, request: AddressRequest) {
        match request {
            AddressRequest::Install {
                address, anycast, ..
            } => self.install(now, address, anycast),
            AddressRequest::Withdraw(address) => self.withdraw(address),
        }
    }

    /// Installs `address`.
    fn install(&mut self, now: u64, address: u128, anycast: bool) {
        // An address installed again replaces the one held, its test
        // started over (RFC 4862 section 5.4: an address is tested before
        // it is assigned).
        self.withdraw(address);
        if self.nd.own_len == self.nd.own_capacity() {
            return;
        }
        let ethernet = matches!(self.medium, Medium::Ethernet);
        if ethernet & matches!(self.nd.enabled, nd::Enabled::No) {
            self.nd.enabled = nd::Enabled::Yes;
            self.nd.enabled_at = now;
            let delay = self.nd.draw(MAX_RTR_SOLICITATION_DELAY_MS);
            self.nd.solicitations = 0;
            self.nd.solicit_at = active_at(now.saturating_add(delay));
            self.schedule(self.nd.solicit_at);
        }
        let own = self.new_own(now, address, anycast);
        let assigned_now = matches!(own.state, OwnState::Assigned);
        self.nd.own.as_mut()[self.nd.own_len] = own;
        self.nd.own_len += 1;
        self.nd.generation += 1;
        if assigned_now {
            let _ = self.owe_up(crate::OwedUp::Address(AddressReport::Assigned(address)));
        }
    }

    /// Withdraws `address`.
    fn withdraw(&mut self, address: u128) {
        let mut at = self.nd.own_place(address);
        if at == self.nd.own_len {
            return;
        }
        while at + 1 < self.nd.own_len {
            let next = self.nd.own.as_ref()[at + 1];
            self.nd.own.as_mut()[at] = next;
            at += 1;
        }
        self.nd.own_len -= 1;
        self.nd.own.as_mut()[self.nd.own_len] = NO_OWN;
        self.nd.generation += 1;
    }

    /// What became of the address `address` IP installed
    /// (`AddressReport`, RFC 4862 section 5.4): assigned once found unique,
    /// a duplicate never; `None` while it is tested or not held.
    #[must_use]
    pub fn report(&self, address: u128) -> Option<AddressReport> {
        let at = self.nd.own_place(address);
        if at == self.nd.own_len {
            return None;
        }
        match self.nd.own.as_ref()[at].state {
            OwnState::Tentative => None,
            OwnState::Assigned => Some(AddressReport::Assigned(address)),
            OwnState::Duplicate => Some(AddressReport::Duplicate {
                address,
                ipv6_disabled: false,
            }),
        }
    }

    /// The link's MTU and `CurHopLimit` (`LinkParameters`, RFC 4861 section
    /// 6.3.2), as Router Advertisements left them; a `CurHopLimit` of zero
    /// while none gave one.
    #[must_use]
    pub const fn parameters(&self) -> LinkParameters {
        LinkParameters {
            link_mtu: self.nd.link_mtu,
            cur_hop_limit: self.nd.cur_hop_limit,
        }
    }

    /// A new address: tentative, its first solicitation due now; assigned
    /// at once without a test.
    const fn new_own(&mut self, now: u64, address: u128, anycast: bool) -> Own {
        let tested =
            matches!(self.medium, Medium::Ethernet) & nd::needs_dad(self.nd.dad_transmits, anycast);
        let mut own = NO_OWN;
        own.address = address;
        own.anycast = anycast;
        if tested {
            let at = active_at(now);
            own.state = OwnState::Tentative;
            own.deadline = at;
            self.schedule(at);
        } else {
            own.state = OwnState::Assigned;
        }
        own
    }

    /// The timers that ran out by `now`: tests, neighbours, routers and
    /// Router Solicitations; then the next one. Out of line: `prepare`
    /// calls it only when one is due.
    #[inline(never)]
    pub fn timers(&mut self, now: u64) {
        let mut at = 0;
        while at < self.nd.own_len {
            let own = self.nd.own.as_ref()[at];
            if matches!(own.state, OwnState::Tentative) & (own.deadline <= now) {
                self.dad_timer(now, at);
            }
            at += 1;
        }
        let mut place = 0;
        while place < self.nd.cache_len() {
            let n = self.nd.cache.as_ref()[place];
            if (n.address != 0) & (n.deadline <= now) {
                self.neighbour_timer(now, n);
            }
            place += 1;
        }
        let mut r = 0;
        while r < self.nd.routers_len() {
            let router = self.nd.routers.as_ref()[r];
            if (router.address != 0) & (router.until <= now) {
                self.nd.routers.as_mut()[r] = NO_ROUTER6;
                self.nd.drop_router(router.address);
                self.nd.generation += 1;
            }
            r += 1;
        }
        if self.nd.solicit_at <= now {
            self.router_solicitation(now);
        }
        self.due = self.next_due();
    }

    /// The test of the tentative address at `at` acts (RFC 4862 section
    /// 5.4.2): another solicitation from the unspecified address to the
    /// address's solicited-node group, `RetransTimer` after the last, or,
    /// all sent and `RetransTimer` passed, the verdict.
    fn dad_timer(&mut self, now: u64, at: usize) {
        let own = self.nd.own.as_ref()[at];
        let transmits = u32::from(self.nd.dad_transmits);
        if own.dad.sent < transmits {
            let group = nd::solicited_node(own.address);
            let sent = self.owe_nd(NdOut {
                header: ndp::Header::NeighborSolicitation {
                    target: own.address,
                },
                source: 0,
                destination: group,
                to: nd::group_link(group),
                option: LinkOption::Nothing,
            });
            if sent {
                let deadline = active_at(now.saturating_add(self.nd.retrans_ms));
                let tested = &mut self.nd.own.as_mut()[at];
                tested.dad.sent += 1;
                tested.last = now;
                tested.deadline = deadline;
            }
            return;
        }
        let verdict = nd::dad_done(transmits, self.nd.retrans_ms, own.last, now, own.dad);
        if matches!(verdict, Verdict::Unique) & (self.owed_up_len < crate::OWED_UP) {
            self.nd.own.as_mut()[at].state = OwnState::Assigned;
            self.nd.own.as_mut()[at].deadline = u64::MAX;
            self.nd.generation += 1;
            let _ = self.owe_up(crate::OwedUp::Address(AddressReport::Assigned(own.address)));
        }
    }

    /// The timer of the neighbour `n` ran out (RFC 4861 section 7.3.3).
    fn neighbour_timer(&mut self, now: u64, n: Neighbour6) {
        let event = match n.entry.reach {
            Reach::Reachable => Event::ReachableTimeout,
            Reach::Delay => Event::DelayTimeout,
            Reach::Incomplete | Reach::Probe => Event::RetransTimeout(n.sent),
            Reach::Stale => return,
        };
        let (after, actions) = nd::nud_step(Some(n.entry), event);
        if matches!(actions.queued, nd::Queued::Unreachable) & (self.owed_up_len == crate::OWED_UP)
        {
            return;
        }
        if !matches!(actions.solicit, Solicit::Nothing)
            & (self.owed_len == self.owed.as_ref().len())
        {
            return;
        }
        self.apply6(now, n.address, after, actions, Confirmed::No);
    }

    /// A Router Solicitation to all-routers (RFC 4861 sections 4.1 and
    /// 6.3.7), from an assigned address with this interface's link-layer
    /// address, else from the unspecified address without it; the next
    /// `RTR_SOLICITATION_INTERVAL` later, `MAX_RTR_SOLICITATIONS` in all.
    fn router_solicitation(&mut self, now: u64) {
        if (self.nd.solicitations == 0)
            & (now
                > self
                    .nd
                    .enabled_at
                    .saturating_add(MAX_RTR_SOLICITATION_DELAY_MS))
        {
            self.nd.solicit_at = u64::MAX;
            return;
        }
        let source = self.nd.assigned_source();
        let option = if source == 0 {
            LinkOption::Nothing
        } else {
            LinkOption::Source
        };
        let sent = self.owe_nd(NdOut {
            header: ndp::Header::RouterSolicitation,
            source,
            destination: ALL_ROUTERS,
            to: nd::group_link(ALL_ROUTERS),
            option,
        });
        if !sent {
            return;
        }
        self.nd.solicitations += 1;
        self.nd.solicit_at = if self.nd.solicitations < MAX_RTR_SOLICITATIONS {
            active_at(now.saturating_add(RTR_SOLICITATION_INTERVAL_MS))
        } else {
            u64::MAX
        };
    }

    /// The earliest timer of Neighbor Discovery.
    #[must_use]
    pub fn next_due(&self) -> u64 {
        let mut due = self.nd.solicit_at;
        let owned = self.nd.owned();
        let mut at = 0;
        while at < owned.len() {
            let own = owned[at];
            if matches!(own.state, OwnState::Tentative) & (own.deadline < due) {
                due = own.deadline;
            }
            at += 1;
        }
        let cache = self.nd.cache.as_ref();
        let mut place = 0;
        while place < cache.len() {
            let n = cache[place];
            if (n.address != 0) & (n.deadline < due) {
                due = n.deadline;
            }
            place += 1;
        }
        let routers = self.nd.routers.as_ref();
        let mut r = 0;
        while r < routers.len() {
            let router = routers[r];
            if (router.address != 0) & (router.until < due) {
                due = router.until;
            }
            r += 1;
        }
        due
    }
}

/// An active deadline, never `u64::MAX` (which means no timer).
const fn active_at(at: u64) -> u64 {
    if at == u64::MAX { u64::MAX - 1 } else { at }
}

/// Whether two states are the same.
const fn same_reach(a: Reach, b: Reach) -> bool {
    matches!(
        (a, b),
        (Reach::Incomplete, Reach::Incomplete)
            | (Reach::Reachable, Reach::Reachable)
            | (Reach::Stale, Reach::Stale)
            | (Reach::Delay, Reach::Delay)
            | (Reach::Probe, Reach::Probe)
    )
}
