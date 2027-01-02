//! The link's Neighbor Discovery: messages received (RFC 4861 sections
//! 6.2.6, 6.3.4, 7.2.3 and 7.2.5; RFC 4862 sections 5.4.3 and 5.4.4), messages
//! sent (sections 6.3.7, 7.2.2, 7.2.4 and 7.3.3; RFC 4862 section 5.4.2),
//! and the timers of the Neighbor Cache, the tests of tentative addresses,
//! the Default Router List and Router Solicitation.

use fictionet_proto_link::ndp;

use crate::nd::{
    self, ALL_NODES, ALL_ROUTERS, Actions, DELAY_FIRST_PROBE_TIME_MS, Entry, Event, IsRouter,
    MAX_RTR_SOLICITATION_DELAY_MS, MAX_RTR_SOLICITATIONS, NO_NEIGHBOUR6, NO_OWN, NO_ROUTER6,
    Neighbour6, Own, OwnState, RTR_SOLICITATION_INTERVAL_MS, Reach, Routers, Solicit, Verdict,
};
use crate::ndwire::{self, Envelope, LinkOption, NdOut, Read};
use crate::{Link, Medium, Memory, Owed, When};
use fictionet_core::Address;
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

const fn dad_probe(own: &Own) -> NdOut {
    let target = own.address;
    let destination = nd::solicited_node(target);
    NdOut {
        header: ndp::Header::NeighborSolicitation { target },
        source: 0,
        destination,
        to: nd::group_link(destination),
        option: if own.nonce == 0 {
            LinkOption::Nothing
        } else {
            LinkOption::Nonce
        },
        anycast_at: When::Never,
    }
}

impl<M: Memory> Link<M> {
    /// An IPv6 packet `p` from the link: true when it holds a Neighbor
    /// Discovery message, which is taken here (acted on when valid and for
    /// this interface, else silently discarded) and not handed up.
    #[cold]
    #[inline(never)]
    pub fn discovery(&mut self, now: u64, _from: [u8; 6], p: &[u8]) -> bool {
        if self.ipv6_disabled() {
            return true;
        }
        let Some(envelope) = ndwire::envelope(p) else {
            return false;
        };
        // A test that ended by this time has its verdict before the message
        // is read. Advertisements must still be read with a full output
        // queue: resolving a neighbor makes queued frames ready to send.
        if now >= self.due {
            self.timers(now);
        }
        // Routers recognize ff02::2 (RFC 4291 section 2.8), including
        // neighbor messages during duplicate detection (RFC 4862 section 5.4).
        let to_routers = M::IS_ROUTER
            && envelope.destination == ALL_ROUTERS
            && matches!(
                p[envelope.start],
                ndp::kind::ROUTER_SOLICITATION
                    | ndp::kind::NEIGHBOR_SOLICITATION
                    | ndp::kind::NEIGHBOR_ADVERTISEMENT
            );
        if !(self.nd.listens(envelope.destination) | to_routers)
            | (envelope.source == 1)
            | nd::is_multicast(envelope.source)
        {
            return true;
        }
        let view = ndwire::View {
            role: if M::IS_ROUTER {
                ndp::Role::Router
            } else {
                ndp::Role::Host
            },
            own: self.nd.owned(),
            dests: self.nd.dests.as_ref(),
            cache: self.nd.cache.as_ref(),
            routers: self.nd.routers.as_ref(),
            max_mtu: self.device_mtu,
        };
        let Some(read) = ndwire::read_as(p, &envelope, view) else {
            return true;
        };
        if self.owed_len > 0 {
            self.expire_anycast_owed(now);
        }
        match read.header {
            ndp::Header::NeighborSolicitation { target } => {
                self.solicited(now, &envelope, target, &read);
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
            ndp::Header::RouterSolicitation => {
                self.router_solicited(now, envelope.source, read.slla);
            }
        }
        true
    }

    /// RFC 4861 section 6.2.6. The codec accepts this message only on a
    /// router. Learn the sender as for a Neighbor Solicitation, but clear
    /// its router flag even when it supplied no link address.
    fn router_solicited(&mut self, now: u64, source: u128, slla: Option<[u8; 6]>) {
        if !M::IS_ROUTER | (source == 0) {
            return;
        }
        if let Some(mut entry) = nd::ns_learn(source, slla, self.nd.entry(source)) {
            entry.router = IsRouter::No;
            self.apply6(now, source, Some(entry), nd::NO_ACTIONS, Confirmed::No);
        }
    }

    /// A valid Neighbor Solicitation for `target` (RFC 4861 sections 7.2.3
    /// and 7.2.4; RFC 4862 section 5.4.3): for a tentative address, the
    /// test's; for an assigned one, the source learned and the solicitation
    /// answered, at the link address its Source Link-Layer Address option
    /// or the Neighbor Cache gives. With neither the answer is dropped: a
    /// peer's solicitation never starts address resolution (Linux,
    /// `ndisc_recv_ns`, answers only through a neighbour entry it holds).
    fn solicited(&mut self, now: u64, envelope: &Envelope, target: u128, read: &Read) {
        let source = envelope.source;
        let slla = read.slla;
        let at = self.nd.own_place(target);
        if at == self.nd.own_len {
            return;
        }
        let own = self.nd.own.as_ref()[at];
        if matches!(own.state, OwnState::Tentative) {
            let verdict = nd::dad_on_ns(source, read.nonce, own.nonce, own.dad);
            if matches!(verdict, Verdict::Duplicate) {
                self.found_duplicate(at);
            }
            return;
        }
        if !matches!(own.state, OwnState::Assigned) {
            return;
        }
        if !self.admit_solicited(now) {
            return;
        }
        let after = nd::ns_learn(source, slla, self.nd.entry(source));
        self.apply6(now, source, after, nd::NO_ACTIONS, Confirmed::No);
        let reply = nd::na_reply(
            M::IS_ROUTER,
            self.address,
            source,
            envelope.destination,
            target,
            own.anycast,
            false,
            true,
        );
        let Some(to) = self.reply_link(reply.destination, slla) else {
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
            anycast_at: if own.anycast {
                When::At(now)
            } else {
                When::Never
            },
        });
    }

    /// The link address an advertisement to `destination` goes to, for a
    /// solicitation with the Source Link-Layer Address `slla`: the
    /// all-nodes group's, the option's, or the one the Neighbor Cache holds;
    /// `None` without any.
    fn reply_link(&self, destination: u128, slla: Option<[u8; 6]>) -> Option<[u8; 6]> {
        if destination == ALL_NODES {
            return Some(nd::group_link(ALL_NODES));
        }
        if let Some(link) = slla {
            return Some(link);
        }
        self.nd.resolved(destination)
    }

    /// Whether a solicited Neighbor Advertisement has room in the queue of
    /// frames owed; `false` when the queue is full: every frame in it is
    /// ready, so the link owes one to the layer below, and the solicitation
    /// is lost as one lost on the wire.
    fn admit_solicited(&mut self, now: u64) -> bool {
        if self.owed_len == self.owed.as_ref().len() {
            self.prune_owed(now);
        }
        self.owed_len < self.owed.as_ref().len()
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
            let state = self.nd.own.as_ref()[at].state;
            if matches!(state, OwnState::Tentative) {
                self.found_duplicate(at);
                return;
            }
            if matches!(state, OwnState::Assigned) {
                return;
            }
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
    /// nonzero Router Lifetime ends the solicitations once one was sent
    /// (section 6.3.7); before that "a host SHOULD send at least one", and as
    /// in Linux (`ndisc_router_discovery`) it ends none.
    fn router_advertised(&mut self, now: u64, envelope: &Envelope, read: &Read) {
        if M::IS_ROUTER {
            return;
        }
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
        // Both times are floored at 100 ms, as Linux floors them
        // (ndisc_router_discovery, HZ/10), and Reachable Time capped at
        // MAX_REACHABLE_TIME (RFC 4861 section 6.2.1).
        let reachable = clamp_ms(reachable_time, nd::MAX_REACHABLE_TIME_MS);
        let reachable_changed = (reachable != 0) & (reachable != self.nd.base_reachable_ms);
        if reachable_changed {
            self.nd.base_reachable_ms = reachable;
            self.nd.reachable_ms = self.nd.sample_reachable(reachable);
        }
        if retrans_timer != 0 {
            self.nd.retrans_ms = clamp_ms(retrans_timer, u64::from(u32::MAX));
        }
        let timing_changed = reachable_changed | (retrans_timer != 0);
        if read.mtu != 0 {
            self.nd.link_mtu = read.mtu;
        }
        // One record for the advertisement: a change of the default
        // router owes the parameters already, with the new values.
        let told = self.nd.router_told;
        self.router_lifetime(now, source, router_lifetime);
        let parameters_changed = (self.nd.cur_hop_limit != old_hop) | (self.nd.link_mtu != old_mtu);
        if parameters_changed & (self.nd.router_told == told) {
            self.owe_parameters();
        }
        if router_lifetime != 0 {
            if self.nd.solicitations == 0 {
                self.nd.last_rs = When::At(now);
            } else {
                self.nd.solicit_at = u64::MAX;
            }
        }
        if timing_changed {
            self.refresh_deadlines();
            self.due = self.next_due();
        }
    }

    /// Recomputes cached `deadline` values after `reachable_ms` or
    /// `retrans_ms` changes from a Router Advertisement.
    fn refresh_deadlines(&mut self) {
        let retrans_ms = self.nd.retrans_ms;
        let reachable_ms = self.nd.reachable_ms;
        let own_len = self.nd.own_len;
        let mut at = 0;
        while at < own_len {
            let own = self.nd.own.as_ref()[at];
            if matches!(own.state, OwnState::Tentative) {
                self.nd.own.as_mut()[at].deadline = dad_deadline(own, retrans_ms);
            }
            at += 1;
        }
        let cache_len = self.nd.cache_len();
        let mut place = 0;
        while place < cache_len {
            let n = self.nd.cache.as_ref()[place];
            if (n.address != 0) & !n.failed {
                let deadline = match n.entry.reach {
                    Reach::Reachable => active_at(n.since.saturating_add(reachable_ms)),
                    Reach::Delay => active_at(n.since.saturating_add(DELAY_FIRST_PROBE_TIME_MS)),
                    Reach::Incomplete | Reach::Probe => {
                        if matches!(n.want_ns, Solicit::Nothing) {
                            active_at(n.since.saturating_add(retrans_ms))
                        } else {
                            u64::MAX
                        }
                    }
                    Reach::Stale => u64::MAX,
                };
                self.nd.cache.as_mut()[place].deadline = deadline;
            }
            place += 1;
        }
    }

    /// The Default Router List after an advertisement from `router` with
    /// Router Lifetime `seconds` (RFC 4861 section 6.3.4): zero times the
    /// entry out at once; otherwise it is kept that long, a new router
    /// taking an empty place or one whose lifetime ran out. A router with
    /// lifetime left leaves only by its own advertisement of zero or by
    /// expiry: with every place live, a new router is not listed (Linux,
    /// `ndisc_router_discovery`, adds a new router beside the ones it has
    /// and never removes one for it).
    fn router_lifetime(&mut self, now: u64, router: u128, seconds: u16) {
        let mut at = self.router_place(router);
        if seconds == 0 {
            if at < self.nd.routers_len() {
                self.nd.routers.as_mut()[at] = NO_ROUTER6;
                self.nd.drop_router(router);
                self.routers_changed(1);
            }
            return;
        }
        #[allow(clippy::cast_lossless, reason = "From is not const")]
        let lifetime_ms = 1000 * (seconds as u64);
        let until = active_at(now.saturating_add(lifetime_ms));
        let added = at == self.nd.routers_len();
        if added {
            at = self.router_victim(now);
            if at == self.nd.routers_len() {
                return;
            }
            let evicted = self.nd.routers.as_ref()[at].address;
            if evicted != 0 {
                self.nd.drop_router(evicted);
            }
        }
        self.nd.routers.as_mut()[at] = nd::Router6 {
            address: router,
            since: now,
            lifetime_ms,
            until,
        };
        if added {
            self.routers_changed(1);
        }
        self.schedule(until);
    }

    /// The router place a new router takes at `now`: an empty one, else
    /// the first whose lifetime ran out; `routers_len()` when every place
    /// holds a router with lifetime left.
    fn router_victim(&self, now: u64) -> usize {
        let empty = self.router_place(0);
        if empty < self.nd.routers_len() {
            return empty;
        }
        let routers = self.nd.routers.as_ref();
        let mut r = 0;
        while r < routers.len() {
            let router = routers[r];
            if crate::elapsed(now, router.since, router.lifetime_ms) {
                return r;
            }
            r += 1;
        }
        routers.len()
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
        self.routers_changed(removed);
    }

    /// The Default Router List changed `by` times. When that changed the
    /// default router (RFC 4861 section 6.3.6), IP is told
    /// ([`LinkParameters`]).
    fn routers_changed(&mut self, by: u64) {
        self.nd.generation = self.nd.generation.wrapping_add(by);
        if self.nd.default_router() != self.nd.router_told {
            self.owe_parameters();
        }
    }

    /// Owes IP the link's parameters; once owed, the router in them is the
    /// one IP was told of. With no place for them that is
    /// [`nd::PARAMETERS_UNTOLD`], so `pull_owed` owes them again once a
    /// place is free.
    pub(super) fn owe_parameters(&mut self) {
        let parameters = self.parameters();
        self.nd.router_told = if self.owe_up(crate::OwedUp::Parameters(parameters)) {
            parameters.router
        } else {
            nd::PARAMETERS_UNTOLD
        };
    }

    /// The tentative address at `at` is a duplicate: never assigned (RFC
    /// 4862 section 5.4.5).
    fn found_duplicate(&mut self, at: usize) {
        let address = self.nd.own.as_ref()[at].address;
        self.nd.own.as_mut()[at].state = OwnState::Duplicate;
        self.nd.own.as_mut()[at].deadline = u64::MAX;
        self.nd.generation = self.nd.generation.wrapping_add(1);
        let _ = self.owe_up(crate::OwedUp::Address(AddressReport::Duplicate {
            address,
            ipv6_disabled: false,
        }));
        self.due = self.next_due();
    }

    /// Puts `after`, the new entry of the neighbour `address`, into the
    /// cache with the timer its state runs (RFC 4861 section 7.3.3), and
    /// does `actions`. With none, the place of a failed lookup stays: only
    /// its own timer frees it.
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
            self.fail_resolution6(now, address);
            return;
        }
        let mut at = self.nd.place(address);
        let Some(en) = after else {
            if at < self.nd.cache_len() && !self.nd.cache.as_ref()[at].failed {
                self.forget6(at);
            }
            return;
        };
        let fresh = at == self.nd.cache_len();
        if fresh {
            at = self.nd.victim(self.claim_of(address, actions.solicit));
            if at == self.nd.cache_len() {
                return;
            }
        }
        let before = self.nd.cache.as_ref()[at];
        let moved = fresh | before.failed | !same_reach(before.entry.reach, en.reach);
        if fresh & (before.address != 0) {
            if !self.give_up_place(before) {
                return;
            }
            self.note_ns_evicted(before);
        }
        let ns_spaced_from = if fresh {
            self.nd.ns_unheld.asked(address)
        } else {
            before.ns_spaced_from
        };
        let want_ns = if !matches!(actions.solicit, Solicit::Nothing) {
            actions.solicit
        } else if moved {
            Solicit::Nothing
        } else {
            before.want_ns
        };
        let mut place = Neighbour6 {
            address,
            entry: en,
            since: before.since,
            deadline: before.deadline,
            sent: if moved { 0 } else { before.sent },
            failed: false,
            want_ns,
            ns_spaced_from,
            confirmed: if fresh { When::Never } else { before.confirmed },
        };
        let confirms = matches!(confirmed, Confirmed::Yes) & matches!(en.reach, Reach::Reachable);
        let re_solicit = !moved & !matches!(actions.solicit, Solicit::Nothing);
        if moved | confirms | re_solicit {
            place.since = now;
            if matches!(en.reach, Reach::Reachable) {
                place.confirmed = When::At(now);
            }
            place.deadline = match en.reach {
                Reach::Reachable => active_at(now.saturating_add(self.nd.reachable_ms)),
                Reach::Delay => active_at(now.saturating_add(DELAY_FIRST_PROBE_TIME_MS)),
                Reach::Stale | Reach::Incomplete | Reach::Probe => u64::MAX,
            };
        }
        self.finish_apply6(now, at, place);
    }

    /// What a new entry for `address`, made by a step that sends
    /// `solicit`, may take the place of: a step that solicits is a packet
    /// of this host's to send, any other a peer's message.
    fn claim_of(&self, address: u128, solicit: Solicit) -> nd::Claim {
        if self.nd.is_router(address) {
            return nd::Claim::Router;
        }
        if matches!(solicit, Solicit::Nothing) {
            nd::Claim::Peer
        } else {
            nd::Claim::Send
        }
    }

    /// [`Link::takes_known`] of an IPv6 neighbour.
    pub(crate) fn takes_known6(&self, address: u128) -> bool {
        let count = self.nd.cache_len();
        if self.nd.place(address) < count {
            return false;
        }
        let at = self.nd.victim(self.claim_of(address, Solicit::Multicast));
        (at < count)
            && self
                .nd
                .resolved(self.nd.cache.as_ref()[at].address)
                .is_some()
    }

    /// Gives up the place of `evicted` for a new entry: an address still
    /// being resolved fails (RFC 4861 section 7.2.2), its waiting unit
    /// told, as Linux frees a destroyed neighbour's queue. False when the
    /// notice has no room.
    fn give_up_place(&mut self, evicted: Neighbour6) -> bool {
        let resolving = matches!(evicted.entry.reach, Reach::Incomplete) & !evicted.failed;
        if !resolving {
            return true;
        }
        self.queue_up(crate::OwedUp::GivenUp(evicted.address), self.up_capacity())
    }

    /// Ends the lookup of `evicted` when no usable IPv6 source exists on the
    /// interface. False when the notice has no room.
    fn no_source_place(&mut self, evicted: Neighbour6) -> bool {
        let resolving = matches!(evicted.entry.reach, Reach::Incomplete) & !evicted.failed;
        if !resolving {
            return true;
        }
        self.queue_up(crate::OwedUp::NoSource(evicted.address), self.up_capacity())
    }

    /// Ends the lookup of `address` without an answer. The place stays for
    /// this millisecond, so that the packets that waited are refused and
    /// count as lost; the entry is then gone (RFC 4861 section 7.3.3), as in
    /// Linux, where the next packet starts a lookup at once.
    fn fail_resolution6(&mut self, now: u64, address: u128) {
        let at = self.nd.place(address);
        if !self.queue_up(crate::OwedUp::Unreachable(address), self.up_capacity()) {
            return;
        }
        self.drop_owed_na_to(address);
        if at < self.nd.cache_len() {
            let deadline = active_at(now.saturating_add(1));
            let failed = &mut self.nd.cache.as_mut()[at];
            failed.failed = true;
            failed.deadline = deadline;
            self.schedule(deadline);
        }
        self.pass_router(address);
    }

    /// A router whose resolution failed is passed over: the choice among
    /// routers not known reachable starts after it, and IP is told the
    /// default router again if it changed (RFC 4861 section 6.3.6).
    fn pass_router(&mut self, router: u128) {
        let count = self.nd.routers_len();
        let place = self.router_place(router);
        if (router == 0) | (place >= count) {
            return;
        }
        self.nd.router_next = if place + 1 == count { 0 } else { place + 1 };
        self.routers_changed(1);
    }

    /// Commits `place` into `self.nd.cache[at]`, schedules its timers, and
    /// updates any queued unicast Neighbor Advertisements now resolved.
    fn finish_apply6(&mut self, now: u64, at: usize, place: Neighbour6) {
        self.nd.cache.as_mut()[at] = place;
        self.schedule(place.deadline);
        if !matches!(place.want_ns, Solicit::Nothing) {
            self.schedule(self.ns_due(place));
        }
        self.resolve_owed_na(now, place.address, place.entry);
    }

    /// Updates any queued unicast Neighbor Advertisement addressed to
    /// `destination` once `destination`'s link-layer address is known, dropping
    /// any expired anycast advertisement whose response window already passed,
    /// unless the layer below answered "later" at the time before: that moved
    /// its deadline to now.
    fn resolve_owed_na(&mut self, now: u64, destination: u128, en: Entry) {
        if matches!(en.reach, Reach::Incomplete) | (self.owed_len == 0) | (destination == ALL_NODES)
        {
            return;
        }
        let link = en.link;
        let size = self.owed.as_ref().len();
        let mut k = 0;
        while k < self.owed_len {
            let idx = crate::ring_at(self.owed_start, k, size);
            let item = self.owed.as_ref()[idx];
            match item {
                Owed::Arp(_) => {
                    k += 1;
                }
                Owed::Nd(mut out) => {
                    if out.destination == destination {
                        let expired = match out.anycast_at {
                            When::At(t) => {
                                crate::elapsed(now, t, MAX_RTR_SOLICITATION_DELAY_MS + 1)
                                    && !self.deferred_before(now)
                            }
                            When::Never => false,
                        };
                        if expired {
                            let _ = self.pop_owed(k);
                        } else {
                            out.to = link;
                            self.owed.as_mut()[idx] = Owed::Nd(out);
                            k += 1;
                        }
                    } else {
                        k += 1;
                    }
                }
            }
        }
    }

    /// Keeps the time the next solicitation of a neighbour that loses its
    /// entry is spaced from.
    fn forget6(&mut self, at: usize) {
        self.note_ns_evicted(self.nd.cache.as_ref()[at]);
        self.nd.cache.as_mut()[at] = NO_NEIGHBOUR6;
    }

    const fn note_ns_evicted(&mut self, evicted: Neighbour6) {
        self.nd
            .ns_unheld
            .note(evicted.address, evicted.ns_spaced_from);
    }

    /// Earliest time a solicitation for a neighbour whose solicitations are
    /// spaced from `ns_spaced_from` may be emitted (RFC 4861 section 7.3.3).
    /// Each neighbour waits only on its own spacing base.
    #[must_use]
    pub const fn ns_ready_at(&self, ns_spaced_from: When) -> u64 {
        crate::when_ready_at(ns_spaced_from, self.nd.retrans_ms)
    }

    /// Earliest time a waiting solicitation ends while no unicast address is
    /// assigned and an address is under Duplicate Address Detection: three
    /// `RetransTimer`s after the last solicitation sent (or state entry), and
    /// never earlier than the per-neighbour solicitation spacing.
    const fn unsendable_tentative_at(&self, n: Neighbour6) -> u64 {
        let wait = unsendable_wait(self.nd.retrans_ms);
        let at = unsendable_base(n).saturating_add(wait);
        let ready = self.ns_ready_at(n.ns_spaced_from);
        if at > ready { at } else { ready }
    }

    /// When the solicitation `n` wants is due. While the address to send it
    /// from is tested it waits up to three `RetransTimer`s for the test to
    /// finish (RFC 4862 section 5.4).
    fn ns_due(&self, n: Neighbour6) -> u64 {
        if (self.nd.assigned_source() == 0) & self.nd.has_tentative() {
            active_at(self.unsendable_tentative_at(n))
        } else {
            active_at(self.ns_ready_at(n.ns_spaced_from))
        }
    }

    /// Whether a solicitation for a neighbour whose solicitations are spaced
    /// from `ns_spaced_from` meets `NsSpacing` at `now` (RFC 4861 section
    /// 7.3.3).
    #[must_use]
    pub const fn ns_ready(&self, ns_spaced_from: When, now: u64) -> bool {
        crate::when_elapsed(ns_spaced_from, now, self.nd.retrans_ms)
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
    #[cold]
    #[inline(never)]
    pub fn resolve6(&mut self, now: u64, address: u128) {
        if self.ipv6_disabled() | (address == 0) | (address == 1) | nd::is_multicast(address) {
            return;
        }
        if now >= self.due {
            self.timers(now);
        }
        self.resolve6_now(now, address);
    }

    /// Resolves `address` at `now` assuming due timers have already run.
    fn resolve6_now(&mut self, now: u64, address: u128) {
        if (address == 0) | (address == 1) | nd::is_multicast(address) {
            return;
        }
        if (self.nd.place(address) < self.nd.cache_len())
            || self.owes_failure(Address::V6(address.to_be_bytes()))
            || self.nd.assigned_source() == 0
            || !self.has_resolution_credit(true)
        {
            return;
        }
        let claim = self.claim_of(address, Solicit::Multicast);
        if self.nd.victim(claim) == self.nd.cache_len() {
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
        if M::IS_ROUTER {
            return;
        }
        let before = self.nd.entry(target);
        let after = nd::redirect_learn(target, destination, tlla, before);
        self.apply6(now, target, after, nd::NO_ACTIONS, Confirmed::No);
        self.nd.set_dest(destination, target);
    }

    /// A packet to `destination` goes to the neighbour `address`: the
    /// Destination Cache keeps its next hop (RFC 4861 section 5.2), and a
    /// STALE entry turns DELAY (section 7.3.3).
    #[cold]
    #[inline(never)]
    pub fn sending6(&mut self, now: u64, address: u128, destination: u128) {
        if self.ipv6_disabled() {
            return;
        }
        if !nd::is_multicast(address) & !nd::is_multicast(destination) & (destination != 0) {
            self.nd.set_dest(destination, address);
        }
        let at = self.nd.place(address);
        if at == self.nd.cache_len() {
            return;
        }
        let n = self.nd.cache.as_ref()[at];
        // RFC 4861 section 7.3.3: "When ReachableTime milliseconds have
        // passed since receipt of the last reachability confirmation for a
        // neighbor, the Neighbor Cache entry's state changes from REACHABLE
        // to STALE." A send later than the prepare that would have run the
        // entry's timer runs it first, so the send finds the entry STALE.
        if matches!(n.entry.reach, Reach::Reachable) & matches!(n.want_ns, Solicit::Nothing) {
            self.neighbour_timer(now, n);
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
        if self.ipv6_disabled() {
            return;
        }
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
                address,
                anycast,
                preferred_lifetime,
                valid_lifetime,
            } => {
                if preferred_lifetime.is_some() | valid_lifetime.is_some() {
                    return;
                }
                self.install(now, address, anycast);
            }
            AddressRequest::Withdraw(address) => self.withdraw(address),
        }
    }

    /// Installs `address`.
    fn install(&mut self, now: u64, address: u128, anycast: bool) {
        if self.ipv6_disabled() | (address == 0) | (address == 1) | nd::is_multicast(address) {
            return;
        }
        // An address installed again replaces the one held, its test
        // started over (RFC 4862 section 5.4: an address is tested before
        // it is assigned). An idempotent anycast re-install keeps queued NAs.
        let prev = self.nd.own_place(address);
        let keep_na = if prev < self.nd.own_len {
            let old = self.nd.own.as_ref()[prev];
            matches!(old.state, OwnState::Assigned) & old.anycast & anycast
        } else {
            false
        };
        if !keep_na {
            self.drop_owed_na(address);
        }
        self.withdraw_own(address);
        if self.nd.own_len == self.nd.own_capacity() {
            return;
        }
        let ethernet = matches!(self.medium, Medium::Ethernet);
        if ethernet & matches!(self.nd.enabled, nd::Enabled::No) {
            self.nd.enabled = nd::Enabled::Yes;
            self.nd.enabled_at = now;
            let delay = 1 + self.nd.draw(MAX_RTR_SOLICITATION_DELAY_MS - 1);
            self.nd.rs_delay = delay;
            self.nd.last_rs = When::Never;
            self.nd.solicitations = 0;
            self.nd.solicit_at = active_at(now.saturating_add(delay));
            self.schedule(self.nd.solicit_at);
        }
        let own = self.new_own(now, address, anycast);
        let assigned_now = matches!(own.state, OwnState::Assigned);
        self.nd.own.as_mut()[self.nd.own_len] = own;
        self.nd.own_len += 1;
        self.nd.generation = self.nd.generation.wrapping_add(1);
        if assigned_now {
            // What waits for an address may go: the timers run next. On bare
            // IP nothing waits.
            if ethernet {
                self.due = 0;
            }
            let _ = self.owe_up(crate::OwedUp::Address(AddressReport::Assigned(address)));
        }
    }

    /// Withdraws `address` and drops any queued Neighbor Advertisements
    /// targeting it (RFC 4861 section 7.2.4, RFC 4862 section 2).
    fn withdraw(&mut self, address: u128) {
        self.drop_owed_na(address);
        self.withdraw_own(address);
    }

    /// Removes `address` from the interface's address table.
    fn withdraw_own(&mut self, address: u128) {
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
        self.nd.generation = self.nd.generation.wrapping_add(1);
        self.due = self.next_due();
    }

    /// Drops any queued Neighbor Advertisement targeting `address`.
    fn drop_owed_na(&mut self, address: u128) {
        let size = self.owed.as_ref().len();
        let mut k = 0;
        while k < self.owed_len {
            let idx = crate::ring_at(self.owed_start, k, size);
            let item = self.owed.as_ref()[idx];
            let drop_it = match item {
                Owed::Nd(out) => match out.header {
                    ndp::Header::NeighborAdvertisement { target, .. } => target == address,
                    _ => false,
                },
                Owed::Arp(_) => false,
            };
            if drop_it {
                let _ = self.pop_owed(k);
            } else {
                k += 1;
            }
        }
    }

    /// Drops any queued unicast Neighbor Advertisement addressed to
    /// `destination` when Neighbor Discovery resolution of `destination` fails
    /// (RFC 4861 sections 7.2.2 and 7.2.4).
    fn drop_owed_na_to(&mut self, destination: u128) {
        let size = self.owed.as_ref().len();
        let mut k = 0;
        while k < self.owed_len {
            let idx = crate::ring_at(self.owed_start, k, size);
            let item = self.owed.as_ref()[idx];
            let drop_it = match item {
                Owed::Nd(out) => (out.destination == destination) & (out.destination != ALL_NODES),
                Owed::Arp(_) => false,
            };
            if drop_it {
                let _ = self.pop_owed(k);
            } else {
                k += 1;
            }
        }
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
    pub fn parameters(&self) -> LinkParameters {
        LinkParameters {
            router: self.nd.default_router(),
            link_mtu: self.nd.link_mtu,
            cur_hop_limit: self.nd.cur_hop_limit,
        }
    }

    /// A new address: tentative, its first solicitation due now, with a new
    /// nonce for its test (RFC 7527 section 4.1); assigned at once without
    /// a test.
    fn new_own(&mut self, now: u64, address: u128, anycast: bool) -> Own {
        let tested =
            matches!(self.medium, Medium::Ethernet) & nd::needs_dad(self.nd.dad_transmits, anycast);
        let mut own = NO_OWN;
        own.address = address;
        own.anycast = anycast;
        if tested {
            let at = active_at(now);
            own.state = OwnState::Tentative;
            own.deadline = at;
            own.nonce = self.nd.draw_nonce();
            self.schedule(at);
        } else {
            own.state = OwnState::Assigned;
        }
        own
    }

    /// The timers that ran out by `now`: tests, neighbours, routers and
    /// Router Solicitations; then the next one. Out of line: `prepare`
    /// calls it only when one is due.
    #[cold]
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
            if n.address != 0 {
                if matches!(n.want_ns, Solicit::Nothing) & (n.deadline <= now) {
                    self.neighbour_timer(now, n);
                }
                self.unsendable6(now, place);
            }
            place += 1;
        }
        let mut r = 0;
        while r < self.nd.routers_len() {
            let router = self.nd.routers.as_ref()[r];
            if (router.address != 0) & crate::elapsed(now, router.since, router.lifetime_ms) {
                self.nd.routers.as_mut()[r] = NO_ROUTER6;
                self.nd.drop_router(router.address);
                self.routers_changed(1);
            }
            r += 1;
        }
        self.due = self.next_due();
    }

    /// The test of the tentative address at `at` finishes once all
    /// solicitations went and `RetransTimer` passed (RFC 4862 section 5.4).
    fn dad_timer(&mut self, now: u64, at: usize) {
        let own = self.nd.own.as_ref()[at];
        let transmits = u32::from(self.nd.dad_transmits);
        let verdict = nd::dad_done(transmits, self.nd.retrans_ms, own.last, now, own.dad);
        if matches!(verdict, Verdict::Unique) {
            self.nd.own.as_mut()[at].state = OwnState::Assigned;
            self.nd.own.as_mut()[at].deadline = u64::MAX;
            self.nd.generation = self.nd.generation.wrapping_add(1);
            // What waits for an address may go: the timers run next.
            self.due = 0;
            let _ = self.owe_up(crate::OwedUp::Address(AddressReport::Assigned(own.address)));
        }
    }

    /// The solicitation the neighbour at `place` wants cannot go because no
    /// unicast address is assigned to send it from. With none tested it ends
    /// once its next solicitation is due; while an address is tested it ends
    /// once three `RetransTimer`s pass since the last solicitation sent (or
    /// state entry). The entry goes and IP is told if it was looked up. It is
    /// not counted as sent (RFC 4861 section 7.2.2), and no failure is
    /// remembered: a later packet starts a new lookup.
    fn unsendable6(&mut self, now: u64, place: usize) {
        let n = self.nd.cache.as_ref()[place];
        let wait = unsendable_wait(self.nd.retrans_ms);
        let due = if self.nd.has_tentative() {
            crate::elapsed(now, unsendable_base(n), wait) & self.ns_ready(n.ns_spaced_from, now)
        } else {
            self.ns_ready(n.ns_spaced_from, now)
        };
        if !matches!(n.want_ns, Solicit::Nothing) & (self.nd.assigned_source() == 0) & due
            && self.no_source_place(n)
        {
            self.forget6(place);
        }
    }

    /// The timer of the neighbour `n` ran out (RFC 4861 section 7.3.3).
    fn neighbour_timer(&mut self, now: u64, n: Neighbour6) {
        if n.failed {
            let at = self.nd.place(n.address);
            if at < self.nd.cache_len() {
                self.forget6(at);
            }
            return;
        }
        let (event, duration) = match n.entry.reach {
            Reach::Reachable => (Event::ReachableTimeout, self.nd.reachable_ms),
            Reach::Delay => (Event::DelayTimeout, DELAY_FIRST_PROBE_TIME_MS),
            Reach::Incomplete | Reach::Probe => (Event::RetransTimeout(n.sent), self.nd.retrans_ms),
            Reach::Stale => return,
        };
        if !crate::elapsed(now, n.since, duration) {
            return;
        }
        let (after, actions) = nd::nud_step(Some(n.entry), event);
        self.apply6(now, n.address, after, actions, Confirmed::No);
    }

    /// Removes any queued anycast Neighbor Advertisement whose RFC 4861
    /// section 7.2.4 response window has passed, unless the layer below
    /// answered "later" at the time before: that moved its deadline to now.
    fn expire_anycast_owed(&mut self, now: u64) {
        let size = self.owed.as_ref().len();
        let mut k = 0;
        while k < self.owed_len {
            let idx = crate::ring_at(self.owed_start, k, size);
            let item = self.owed.as_ref()[idx];
            let expired = match item {
                Owed::Arp(_) => false,
                Owed::Nd(out) => match out.anycast_at {
                    When::At(t) => {
                        crate::elapsed(now, t, MAX_RTR_SOLICITATION_DELAY_MS + 1)
                            && !self.deferred_before(now)
                    }
                    When::Never => false,
                },
            };
            if expired {
                let _ = self.pop_owed(k);
            } else {
                k += 1;
            }
        }
    }

    /// Runs due discovery timers and removes expired anycast advertisements.
    pub fn prune_owed(&mut self, now: u64) {
        if now >= self.due {
            self.timers(now);
        }
        self.expire_anycast_owed(now);
    }

    /// The first tentative address whose DAD solicitation is ready at `now`,
    /// or `own_len`: one with a solicitation left to send, at once when
    /// installed, else `RetransTimer` after the last one sent, and
    /// `RetransTimer` after the last one the layer below refused.
    pub(crate) fn ready_dad(&self, now: u64) -> usize {
        let transmits = u32::from(self.nd.dad_transmits);
        let retrans_ms = self.nd.retrans_ms;
        let owned = self.nd.owned();
        let mut at = 0;
        while at < owned.len() {
            let own = owned[at];
            let spaced = (own.dad.sent == 0) | crate::elapsed(now, own.last, retrans_ms);
            let ready = spaced & crate::when_elapsed(own.refused, now, retrans_ms);
            if matches!(own.state, OwnState::Tentative) & (own.dad.sent < transmits) & ready {
                return at;
            }
            at += 1;
        }
        owned.len()
    }

    /// The neighbour whose solicitation goes at `now`: of those with one
    /// ready, the one solicited longest ago, so that each has its turn;
    /// `cache_len()` for none.
    fn ready_ns(&self, now: u64) -> usize {
        let count = self.nd.cache_len();
        if self.nd.assigned_source() == 0 {
            return count;
        }
        let cache = self.nd.cache.as_ref();
        let mut next = count;
        let mut next_at = 0;
        let mut place = 0;
        while place < count {
            let n = cache[place];
            let ready = (n.address != 0)
                & !matches!(n.want_ns, Solicit::Nothing)
                & self.ns_ready(n.ns_spaced_from, now);
            let at = self.ns_ready_at(n.ns_spaced_from);
            if ready && ((next == count) || (at < next_at)) {
                next = place;
                next_at = at;
            }
            place += 1;
        }
        next
    }

    /// Whether a Router Solicitation is ready to emit at `now`.
    const fn ready_rs(&self, now: u64) -> bool {
        if (self.nd.solicit_at == u64::MAX) | (self.nd.solicitations >= MAX_RTR_SOLICITATIONS) {
            return false;
        }
        if self.nd.solicitations == 0 {
            crate::elapsed(now, self.nd.enabled_at, self.nd.rs_delay)
        } else {
            crate::when_elapsed(self.nd.last_rs, now, RTR_SOLICITATION_INTERVAL_MS)
        }
    }

    /// The length of the next on-demand Neighbor Discovery frame ready at
    /// `now` (DAD NS, NUD NS, or RS), or zero for none.
    #[must_use]
    pub fn nd_ready_len(&self, now: u64) -> usize {
        let dad = self.ready_dad(now);
        if dad < self.nd.own_len {
            return crate::HEADER + ndwire::packet_len(&dad_probe(&self.nd.own.as_ref()[dad]));
        }
        if self.ready_ns(now) < self.nd.cache_len() {
            return crate::HEADER + ndwire::IPV6_HEADER + 24 + 8;
        }
        if self.ready_rs(now) {
            let opt = if self.nd.assigned_source() == 0 { 0 } else { 8 };
            return crate::HEADER + ndwire::IPV6_HEADER + 8 + opt;
        }
        0
    }

    /// Writes the next on-demand Neighbor Discovery frame ready at `now`
    /// into `out` and advances its state; answers whether one was written.
    pub fn write_nd_ready(&mut self, now: u64, out: &mut [u8]) -> bool {
        let dad = self.ready_dad(now);
        if dad < self.nd.own_len {
            self.emit_dad(now, dad, out);
            return true;
        }
        let ns = self.ready_ns(now);
        if ns < self.nd.cache_len() {
            self.emit_ns(now, ns, out);
            return true;
        }
        if self.ready_rs(now) {
            self.emit_rs(now, out);
            return true;
        }
        false
    }

    /// Emits the DAD solicitation for `self.nd.own[at]`, carrying its test's
    /// nonce when present (RFC 7527 section 4.1).
    fn emit_dad(&mut self, now: u64, at: usize, out: &mut [u8]) {
        let own = self.nd.own.as_ref()[at];
        let msg = dad_probe(&own);
        crate::write_header(out, msg.to, self.address, crate::IPV6);
        ndwire::write(
            &msg,
            ndwire::nonce_octets(own.nonce),
            &mut out[crate::HEADER..],
        );
        let deadline = active_at(now.saturating_add(self.nd.retrans_ms));
        let tested = &mut self.nd.own.as_mut()[at];
        tested.dad.sent += 1;
        tested.last = now;
        tested.refused = When::Never;
        tested.deadline = deadline;
        self.due = self.next_due();
    }

    /// The layer below refused the DAD solicitation for `self.nd.own[at]`:
    /// none went, so none is counted (RFC 4862 section 5.4.2: the test
    /// sends `DupAddrDetectTransmits` solicitations), and the next try is
    /// `RetransTimer` later.
    pub(crate) fn dad_refused(&mut self, now: u64, at: usize) {
        let deadline = active_at(now.saturating_add(self.nd.retrans_ms));
        let tested = &mut self.nd.own.as_mut()[at];
        tested.refused = When::At(now);
        tested.deadline = deadline;
        self.due = self.next_due();
    }

    /// Emits the NUD solicitation for `self.nd.cache[place]`.
    fn emit_ns(&mut self, now: u64, place: usize, out: &mut [u8]) {
        let n = self.nd.cache.as_ref()[place];
        let source = self.nd.assigned_source();
        let (destination, to) = match n.want_ns {
            Solicit::Multicast => {
                let group = nd::solicited_node(n.address);
                (group, nd::group_link(group))
            }
            Solicit::Unicast | Solicit::Nothing => (n.address, n.entry.link),
        };
        let msg = NdOut {
            header: ndp::Header::NeighborSolicitation { target: n.address },
            source,
            destination,
            to,
            option: LinkOption::Source,
            anycast_at: When::Never,
        };
        crate::write_header(out, msg.to, self.address, crate::IPV6);
        ndwire::write(&msg, self.address, &mut out[crate::HEADER..]);
        let deadline = match n.entry.reach {
            Reach::Incomplete | Reach::Probe => active_at(now.saturating_add(self.nd.retrans_ms)),
            Reach::Reachable => active_at(now.saturating_add(self.nd.reachable_ms)),
            Reach::Delay => active_at(now.saturating_add(DELAY_FIRST_PROBE_TIME_MS)),
            Reach::Stale => u64::MAX,
        };
        let entry = &mut self.nd.cache.as_mut()[place];
        entry.want_ns = Solicit::Nothing;
        entry.sent = entry.sent.saturating_add(1);
        entry.since = now;
        entry.ns_spaced_from = When::At(now);
        entry.deadline = deadline;
        self.due = self.next_due();
    }

    /// Emits a Router Solicitation at `now`. No other follows when an
    /// advertisement came in the same millisecond: by the times it may be the
    /// answer.
    fn emit_rs(&mut self, now: u64, out: &mut [u8]) {
        let source = self.nd.assigned_source();
        let option = if source == 0 {
            LinkOption::Nothing
        } else {
            LinkOption::Source
        };
        let msg = NdOut {
            header: ndp::Header::RouterSolicitation,
            source,
            destination: ALL_ROUTERS,
            to: nd::group_link(ALL_ROUTERS),
            option,
            anycast_at: When::Never,
        };
        crate::write_header(out, msg.to, self.address, crate::IPV6);
        ndwire::write(&msg, self.address, &mut out[crate::HEADER..]);
        let answered = crate::when_is(self.nd.last_rs, now);
        self.nd.solicitations += 1;
        self.nd.last_rs = When::At(now);
        self.nd.solicit_at = if !answered & (self.nd.solicitations < MAX_RTR_SOLICITATIONS) {
            active_at(now.saturating_add(RTR_SOLICITATION_INTERVAL_MS))
        } else {
            u64::MAX
        };
        self.due = self.next_due();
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
            if n.address != 0 {
                if n.deadline < due {
                    due = n.deadline;
                }
                if !matches!(n.want_ns, Solicit::Nothing) {
                    let ready = self.ns_due(n);
                    if ready < due {
                        due = ready;
                    }
                }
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

/// When the test of the tentative address `own` next acts with
/// `RetransTimer` `retrans_ms`: `RetransTimer` after a solicitation refused
/// since the last one sent, else `RetransTimer` after the last one sent;
/// before any, its deadline as installed.
const fn dad_deadline(own: Own, retrans_ms: u64) -> u64 {
    match own.refused {
        When::At(t) => active_at(t.saturating_add(retrans_ms)),
        When::Never => {
            if own.dad.sent == 0 {
                own.deadline
            } else {
                active_at(own.last.saturating_add(retrans_ms))
            }
        }
    }
}

/// Three `RetransTimer`s (`MAX_MULTICAST_SOLICIT * RetransTimer`), saturated.
const fn unsendable_wait(retrans_ms: u64) -> u64 {
    retrans_ms
        .saturating_add(retrans_ms)
        .saturating_add(retrans_ms)
}

/// The timestamp from which a waiting solicitation's three-`RetransTimer`
/// limit without a usable source is measured: the last solicitation sent
/// in the current state, or else the time the entry entered its state.
pub const fn unsendable_base(n: Neighbour6) -> u64 {
    if n.sent > 0 {
        match n.ns_spaced_from {
            When::At(t) => t,
            When::Never => n.since,
        }
    } else {
        n.since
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

/// An advertised time of `value` ms kept within [`nd::MIN_ADVERTISED_MS`]
/// and `most`; 0 (unspecified) stays 0.
const fn clamp_ms(value: u32, most: u64) -> u64 {
    let value = value as u64;
    if value == 0 {
        0
    } else if value < nd::MIN_ADVERTISED_MS {
        nd::MIN_ADVERTISED_MS
    } else if value > most {
        most
    } else {
        value
    }
}
