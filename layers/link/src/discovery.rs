//! The link's Neighbor Discovery: messages received (RFC 4861 sections
//! 6.3.4, 7.2.3 and 7.2.5; RFC 4862 sections 5.4.3 and 5.4.4), messages
//! sent (sections 6.3.7, 7.2.2, 7.2.4 and 7.3.3; RFC 4862 section 5.4.2),
//! and the timers of the Neighbor Cache, the tests of tentative addresses,
//! the Default Router List and Router Solicitation.

use fictionet_proto_link::ndp;

use crate::nd::{
    self, ALL_NODES, ALL_ROUTERS, Actions, DELAY_FIRST_PROBE_TIME_MS, Entry, Event, IsRouter,
    MAX_RTR_SOLICITATION_DELAY_MS, MAX_RTR_SOLICITATIONS, NO_NEIGHBOUR6, NO_OWN, NO_ROUTER6,
    Neighbour6, Own, OwnState, RTR_SOLICITATION_INTERVAL_MS, Reach, Routers, Solicit, Verdict,
};
use crate::ndwire::{self, Envelope, LinkOption, NdOut, Read, TargetLink};
use crate::{Link, Medium, Memory, Owed, When};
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
    #[cold]
    #[inline(never)]
    pub fn discovery(&mut self, now: u64, _from: [u8; 6], p: &[u8]) -> bool {
        let Some(envelope) = ndwire::envelope(p) else {
            return false;
        };
        // A test that ended by this time has its verdict before the message
        // is read. Advertisements must still be read with a full output
        // queue: resolving a neighbor makes queued frames ready to send.
        if now >= self.due {
            self.timers(now);
        }
        if !self.nd.listens(envelope.destination)
            | (envelope.source == 1)
            | nd::is_multicast(envelope.source)
        {
            return true;
        }
        // Keep accepting standard Ethernet advertisements on smaller devices.
        // The advertised value is clamped to the device below.
        let Some(read) = ndwire::read_with_mtu(
            p,
            &envelope,
            self.nd.owned(),
            self.nd.dests.as_ref(),
            self.nd.cache.as_ref(),
            self.nd.routers.as_ref(),
            self.device_mtu.max(crate::MTU),
        ) else {
            return true;
        };
        if self.owed_len > 0 {
            self.expire_anycast_owed(now);
        }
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
        let Some((full, after)) = self.admit_solicited(now, source, slla) else {
            return;
        };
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
        let mut to = [0u8; 6];
        let mut target_link = TargetLink::Known;
        if reply.destination == ALL_NODES {
            to = nd::group_link(ALL_NODES);
        } else if let Some(link) = self.nd.resolved(reply.destination) {
            to = link;
        } else {
            if !full {
                self.drop_oldest_unresolved(reply.destination);
            }
            self.resolve6(now, reply.destination);
            target_link = TargetLink::Resolve;
        }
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
            target_link,
        });
    }

    /// A full queue can admit a solicitation only by replacing an
    /// advertisement to the same source whose address still needs resolution.
    fn replace_pending_reply(&mut self, source: u128, learned: Option<Entry>) -> bool {
        if source == 0 {
            return false;
        }
        if let Some(entry) = learned {
            let len = self.nd.cache_len();
            if !matches!(entry.reach, Reach::Incomplete)
                && (self.nd.place(source) < len || self.nd.victim() < len)
            {
                return false;
            }
        }
        self.drop_oldest_unresolved(source);
        self.owed_len < self.owed.as_ref().len()
    }

    /// Prepares `owed` for a solicited Neighbor Advertisement reply, returning
    /// `(was_full, learned_entry)` when admitted or `None` when the link
    /// already owes a downward frame on a full reply queue.
    fn admit_solicited(
        &mut self,
        now: u64,
        source: u128,
        slla: Option<[u8; 6]>,
    ) -> Option<(bool, Option<Entry>)> {
        if self.owed_len == self.owed.as_ref().len() {
            self.prune_owed(now);
        }
        let before = self.nd.entry(source);
        let after = nd::ns_learn(source, slla, before);
        let full = self.owed_len == self.owed.as_ref().len();
        if full && !self.replace_pending_reply(source, after) && !self.reclaim_unready_owed(now) {
            return None;
        }
        Some((full, after))
    }

    /// Reclaims the oldest unresolved Neighbor Advertisement when the lower
    /// reply ring is full and `prepare` would owe neither a ready reply nor a
    /// due Neighbor Discovery solicitation. Returns `true` when room is
    /// available (or was reclaimed) and `false` when the link already owes a
    /// downward frame.
    pub(crate) fn reclaim_unready_owed(&mut self, now: u64) -> bool {
        if self.owed_len < self.owed.as_ref().len() {
            return true;
        }
        if self.ready_owed_offset() < self.owed_len
            || (now >= self.due && self.nd_ready_len(now) > 0)
        {
            return false;
        }
        let _ = self.pop_owed(0);
        true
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
            self.nd.link_mtu = read.mtu.min(self.device_mtu);
        }
        if (self.nd.cur_hop_limit != old_hop) | (self.nd.link_mtu != old_mtu) {
            let _ = self.owe_up(crate::OwedUp::Parameters(self.parameters()));
        }
        self.router_lifetime(now, source, router_lifetime);
        if router_lifetime != 0 {
            self.nd.solicit_at = u64::MAX;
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
                self.nd.generation = self.nd.generation.wrapping_add(1);
            }
            return;
        }
        #[allow(clippy::cast_lossless, reason = "From is not const")]
        let lifetime_ms = 1000 * (seconds as u64);
        let until = active_at(now.saturating_add(lifetime_ms));
        if at == self.nd.routers_len() {
            at = self.router_victim(now);
            if at == self.nd.routers_len() {
                return;
            }
            let evicted = self.nd.routers.as_ref()[at].address;
            if evicted != 0 {
                self.nd.drop_router(evicted);
            }
            self.nd.generation = self.nd.generation.wrapping_add(1);
        }
        self.nd.routers.as_mut()[at] = nd::Router6 {
            address: router,
            since: now,
            lifetime_ms,
            until,
        };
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
        self.nd.generation = self.nd.generation.wrapping_add(removed);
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
            self.fail_resolution6(now, address);
            return;
        }
        let mut at = self.nd.place(address);
        let Some(en) = after else {
            if at < self.nd.cache_len() {
                let evicted = self.nd.cache.as_ref()[at];
                self.note_ns_evicted(evicted.ns_spaced_from);
                self.nd.cache.as_mut()[at] = NO_NEIGHBOUR6;
            }
            return;
        };
        let fresh = at == self.nd.cache_len();
        if fresh {
            at = self.nd.victim();
            if at == self.nd.cache_len() {
                return;
            }
        }
        let before = self.nd.cache.as_ref()[at];
        if fresh & (before.address != 0) {
            self.note_ns_evicted(before.ns_spaced_from);
        }
        let moved = fresh | before.failed | !same_reach(before.entry.reach, en.reach);
        let unheld = self.nd.ns_unheld;
        let ns_spaced_from = if fresh { unheld } else { before.ns_spaced_from };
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
            sent: before.sent,
            failed: false,
            want_ns,
            ns_spaced_from,
        };
        let confirms = matches!(confirmed, Confirmed::Yes) & matches!(en.reach, Reach::Reachable);
        let re_solicit = !moved & !matches!(actions.solicit, Solicit::Nothing);
        if moved | confirms | re_solicit {
            place.since = now;
            if moved {
                place.sent = 0;
            }
            place.deadline = match en.reach {
                Reach::Reachable => active_at(now.saturating_add(self.nd.reachable_ms)),
                Reach::Delay => active_at(now.saturating_add(DELAY_FIRST_PROBE_TIME_MS)),
                Reach::Stale | Reach::Incomplete | Reach::Probe => u64::MAX,
            };
        }
        self.finish_apply6(now, at, place);
    }

    fn fail_resolution6(&mut self, now: u64, address: u128) {
        if !self.queue_up(crate::OwedUp::Unreachable(address), self.up_capacity()) {
            return;
        }
        self.drop_owed_na_to(address);
        let at = self.nd.place(address);
        if at < self.nd.cache_len() {
            let deadline = active_at(now.saturating_add(self.unreachable_ms));
            let failed = &mut self.nd.cache.as_mut()[at];
            failed.failed = true;
            failed.deadline = deadline;
            self.schedule(deadline);
        }
    }

    /// Commits `place` into `self.nd.cache[at]`, schedules its timers, and
    /// updates any queued unicast Neighbor Advertisements now resolved.
    fn finish_apply6(&mut self, now: u64, at: usize, mut place: Neighbour6) {
        if !matches!(place.want_ns, Solicit::Nothing) & (self.nd.assigned_source() == 0) {
            place.want_ns = Solicit::Nothing;
            place.sent = place.sent.saturating_add(1);
            place.since = now;
            if matches!(place.entry.reach, Reach::Incomplete | Reach::Probe) {
                place.deadline = active_at(now.saturating_add(self.nd.retrans_ms));
            }
        }
        self.nd.cache.as_mut()[at] = place;
        self.schedule(place.deadline);
        if !matches!(place.want_ns, Solicit::Nothing) {
            self.schedule(active_at(self.ns_ready_at(place.ns_spaced_from)));
        }
        self.resolve_owed_na(now, place.address, place.entry);
    }

    /// Updates any queued unicast Neighbor Advertisement addressed to
    /// `destination` once `destination`'s link-layer address is known, dropping
    /// any expired anycast advertisement whose response window already passed.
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
                            }
                            When::Never => false,
                        };
                        if expired {
                            let _ = self.pop_owed(k);
                        } else {
                            out.to = link;
                            out.target_link = TargetLink::Known;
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

    /// Records the spacing base of a deleted or evicted neighbour, a time no
    /// earlier than its last solicitation.
    const fn note_ns_evicted(&mut self, ns_spaced_from: When) {
        self.nd.ns_unheld = crate::when_latest(self.nd.ns_unheld, ns_spaced_from);
    }

    /// Earliest time a solicitation for a neighbour whose solicitations are
    /// spaced from `ns_spaced_from` may be emitted (RFC 4861 section 7.3.3).
    /// Each neighbour waits only on its own spacing base.
    #[must_use]
    pub const fn ns_ready_at(&self, ns_spaced_from: When) -> u64 {
        crate::when_ready_at(ns_spaced_from, self.nd.retrans_ms)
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
        if (address == 0) | (address == 1) | nd::is_multicast(address) {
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
        let place = self.nd.place(address);
        if place < self.nd.cache_len() {
            let entry = self.nd.cache.as_ref()[place];
            let stale_idle = matches!(entry.entry.reach, Reach::Stale)
                & (self.due == u64::MAX)
                & (self.owed_up_len == 0)
                & (self.nd.active_count() + 1 < self.nd.cache_len());
            if !stale_idle || !self.has_resolution_credit(true) {
                return;
            }
            self.note_ns_evicted(entry.ns_spaced_from);
            self.nd.cache.as_mut()[place] = NO_NEIGHBOUR6;
        } else if self.nd.assigned_source() == 0 || !self.has_resolution_credit(true) {
            return;
        }
        if self.nd.active_count() + 1 >= self.nd.cache_len() {
            return;
        }
        if self.nd.victim() == self.nd.cache_len() {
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
    #[cold]
    #[inline(never)]
    pub fn sending6(&mut self, now: u64, address: u128, destination: u128) {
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
        if (address == 0) | (address == 1) | nd::is_multicast(address) {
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

    /// Keeps one pending advertisement per resolving neighbor. A new
    /// advertisement for that neighbor replaces its oldest pending one.
    fn drop_oldest_unresolved(&mut self, destination: u128) {
        let size = self.owed.as_ref().len();
        let mut k = 0;
        while k < self.owed_len {
            let idx = crate::ring_at(self.owed_start, k, size);
            let item = self.owed.as_ref()[idx];
            let pending = match item {
                Owed::Nd(out) => {
                    let target_link = out.target_link;
                    (out.destination == destination) & matches!(target_link, TargetLink::Resolve)
                }
                Owed::Arp(_) => false,
            };
            if pending {
                let _ = self.pop_owed(k);
                return;
            }
            k += 1;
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
                if !matches!(n.want_ns, Solicit::Nothing) & (self.nd.assigned_source() == 0) {
                    let entry = &mut self.nd.cache.as_mut()[place];
                    entry.want_ns = Solicit::Nothing;
                    entry.sent = entry.sent.saturating_add(1);
                    entry.since = now;
                    if matches!(n.entry.reach, Reach::Incomplete | Reach::Probe) {
                        entry.deadline = active_at(now.saturating_add(self.nd.retrans_ms));
                    }
                } else if matches!(n.want_ns, Solicit::Nothing) & (n.deadline <= now) {
                    self.neighbour_timer(now, n);
                }
            }
            place += 1;
        }
        let mut r = 0;
        while r < self.nd.routers_len() {
            let router = self.nd.routers.as_ref()[r];
            if (router.address != 0) & crate::elapsed(now, router.since, router.lifetime_ms) {
                self.nd.routers.as_mut()[r] = NO_ROUTER6;
                self.nd.drop_router(router.address);
                self.nd.generation = self.nd.generation.wrapping_add(1);
            }
            r += 1;
        }
        if (self.nd.solicit_at <= now)
            & (self.nd.solicitations == 0)
            & crate::elapsed(now, self.nd.enabled_at, MAX_RTR_SOLICITATION_DELAY_MS + 1)
        {
            self.nd.solicit_at = u64::MAX;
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
            let _ = self.owe_up(crate::OwedUp::Address(AddressReport::Assigned(own.address)));
        }
    }

    /// The timer of the neighbour `n` ran out (RFC 4861 section 7.3.3).
    fn neighbour_timer(&mut self, now: u64, n: Neighbour6) {
        if n.failed {
            self.apply6(now, n.address, None, nd::NO_ACTIONS, Confirmed::No);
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
    /// section 7.2.4 response window has passed.
    fn expire_anycast_owed(&mut self, now: u64) {
        let size = self.owed.as_ref().len();
        let mut k = 0;
        while k < self.owed_len {
            let idx = crate::ring_at(self.owed_start, k, size);
            let item = self.owed.as_ref()[idx];
            let expired = match item {
                Owed::Arp(_) => false,
                Owed::Nd(out) => match out.anycast_at {
                    When::At(t) => crate::elapsed(now, t, MAX_RTR_SOLICITATION_DELAY_MS + 1),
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

    /// Removes any queued anycast NA whose RFC 4861 section 7.2.4 response
    /// window passed, starts resolution for uncached unicast NA destinations,
    /// then updates each queued unicast NA's link-layer status against the
    /// resulting Neighbor Cache without further cache evictions.
    pub fn prune_owed(&mut self, now: u64) {
        if now >= self.due {
            self.timers(now);
        }
        self.expire_anycast_owed(now);
        let size = self.owed.as_ref().len();
        let mut k = 0;
        while k < self.owed_len {
            let idx = crate::ring_at(self.owed_start, k, size);
            let item = self.owed.as_ref()[idx];
            match item {
                Owed::Arp(_) => {}
                Owed::Nd(out) => {
                    if (out.destination != ALL_NODES) & self.nd.entry(out.destination).is_none() {
                        self.resolve6_now(now, out.destination);
                    }
                }
            }
            k += 1;
        }
        let mut j = 0;
        while j < self.owed_len {
            let idx = crate::ring_at(self.owed_start, j, size);
            let item = self.owed.as_ref()[idx];
            if let Owed::Nd(mut out) = item {
                let destination = out.destination;
                if destination != ALL_NODES {
                    if let Some(link) = self.nd.resolved(destination) {
                        out.to = link;
                        out.target_link = TargetLink::Known;
                    } else {
                        out.target_link = TargetLink::Resolve;
                    }
                    self.owed.as_mut()[idx] = Owed::Nd(out);
                }
            }
            j += 1;
        }
    }

    /// Offset in `0..self.owed_len` of the first queued frame ready to emit
    /// (ARP, multicast NA, or resolved unicast NA), or `self.owed_len` when
    /// every queued frame is awaiting Neighbor Cache resolution.
    #[must_use]
    pub fn ready_owed_offset(&self) -> usize {
        let places = self.owed.as_ref();
        let size = places.len();
        let mut k = 0;
        while k < self.owed_len {
            let idx = crate::ring_at(self.owed_start, k, size);
            let item = places[idx];
            match item {
                Owed::Arp(_) => return k,
                Owed::Nd(out) => {
                    let tl = out.target_link;
                    if matches!(tl, TargetLink::Known) {
                        return k;
                    }
                }
            }
            k += 1;
        }
        self.owed_len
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

    /// The first neighbour whose solicitation is ready at `now`, or
    /// `cache_len()`.
    fn ready_ns(&self, now: u64) -> usize {
        let count = self.nd.cache_len();
        if self.nd.assigned_source() == 0 {
            return count;
        }
        let cache = self.nd.cache.as_ref();
        let mut place = 0;
        while place < count {
            let n = cache[place];
            if (n.address != 0)
                & !matches!(n.want_ns, Solicit::Nothing)
                & self.ns_ready(n.ns_spaced_from, now)
            {
                return place;
            }
            place += 1;
        }
        count
    }

    /// Whether a Router Solicitation is ready to emit at `now`.
    const fn ready_rs(&self, now: u64) -> bool {
        if (self.nd.solicit_at == u64::MAX) | (self.nd.solicitations >= MAX_RTR_SOLICITATIONS) {
            return false;
        }
        if self.nd.solicitations == 0 {
            crate::elapsed(now, self.nd.enabled_at, self.nd.rs_delay)
                & !crate::elapsed(now, self.nd.enabled_at, MAX_RTR_SOLICITATION_DELAY_MS + 1)
        } else {
            crate::when_elapsed(self.nd.last_rs, now, RTR_SOLICITATION_INTERVAL_MS)
        }
    }

    /// The length of the next on-demand Neighbor Discovery frame ready at
    /// `now` (DAD NS, NUD NS, or RS), or zero for none.
    #[must_use]
    pub fn nd_ready_len(&self, now: u64) -> usize {
        if self.ready_dad(now) < self.nd.own_len {
            return crate::HEADER + ndwire::IPV6_HEADER + 24;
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

    /// Emits the DAD solicitation for `self.nd.own[at]`.
    fn emit_dad(&mut self, now: u64, at: usize, out: &mut [u8]) {
        let target = self.nd.own.as_ref()[at].address;
        let group = nd::solicited_node(target);
        let msg = NdOut {
            header: ndp::Header::NeighborSolicitation { target },
            source: 0,
            destination: group,
            to: nd::group_link(group),
            option: LinkOption::Nothing,
            anycast_at: When::Never,
            target_link: TargetLink::Known,
        };
        crate::write_header(out, msg.to, self.address, crate::IPV6);
        ndwire::write(&msg, self.address, &mut out[crate::HEADER..]);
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
            target_link: TargetLink::Known,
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

    /// Emits a Router Solicitation at `now`.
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
            target_link: TargetLink::Known,
        };
        crate::write_header(out, msg.to, self.address, crate::IPV6);
        ndwire::write(&msg, self.address, &mut out[crate::HEADER..]);
        self.nd.solicitations += 1;
        self.nd.last_rs = When::At(now);
        self.nd.solicit_at = if self.nd.solicitations < MAX_RTR_SOLICITATIONS {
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
                    let ready = active_at(self.ns_ready_at(n.ns_spaced_from));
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
