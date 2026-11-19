//! The decisions of a received message, one function per spec function of
//! `ServerReceive` in `engines/dhcp/verification/DhcpEngineSpec.lean`:
//! the client key test, `registered`, `receivePool`, `available`,
//! `bindingFor`, `policyDuration`, `offerAddresses` (its head),
//! `remaining`, `offerDuration`, `serverTimers`, `requestKind`,
//! `AckDuration`, `mayAcknowledge` and `shouldNak`.
//! `Server::receive` (the next step) calls them; until it exists they are
//! used only by the tests and the proofs.
#![allow(dead_code)]

use fictionet_proto_dhcp::dhcp;

use super::{
    Activity, Binding, ClientKey, HeldOffer, Hold, LeaseRequests, PendingOffer, Pool, Server,
    ServerConfig,
};
use crate::Duration;

/// `ClientKey` equality: the same kind of identity with the same octets.
pub(super) fn same_key(a: &ClientKey, b: &ClientKey) -> bool {
    match a {
        ClientKey::ClientId(x) => match b {
            ClientKey::ClientId(y) => crate::same(x, y),
            ClientKey::Hw(_, _) => false,
        },
        ClientKey::Hw(h, x) => match b {
            ClientKey::ClientId(_) => false,
            ClientKey::Hw(g, y) => (*h == *g) & crate::same(x, y),
        },
    }
}

/// `clients.contains key`, stopping at the first match.
pub(super) fn listed_key(clients: &[ClientKey], key: &ClientKey) -> bool {
    let mut i = 0;
    while i < clients.len() {
        if same_key(&clients[i], key) {
            return true;
        }
        i += 1;
    }
    false
}

/// `registered`: RFC 2131 section 4.2 administrative filtering, every
/// client when no list is configured.
pub(super) fn registered(config: &ServerConfig, key: &ClientKey) -> bool {
    match &config.registered_clients {
        None => true,
        Some(clients) => listed_key(clients, key),
    }
}

/// `onSubnet`: RFC 2131 section 4.3.1, compared under the pool's mask.
pub(super) fn on_subnet(pool: &Pool, address: u32) -> bool {
    (address & pool.mask) == (pool.network & pool.mask)
}

/// The first pool whose subnet holds `address`.
pub(super) fn subnet_pool(pools: &[Pool], address: u32) -> Option<usize> {
    let mut i = 0;
    while i < pools.len() {
        if on_subnet(&pools[i], address) {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// The pool of the first row of `table` naming `address`.
pub(super) fn pool_of(table: &[(u32, usize)], address: u32) -> Option<usize> {
    let mut i = 0;
    while i < table.len() {
        if table[i].0 == address {
            return Some(table[i].1);
        }
        i += 1;
    }
    None
}

/// `receivePool` for an allocation message: the receiving interface's
/// pool, or the relay's when 'giaddr' is set (RFC 2131 section 4.3.1).
pub(super) fn allocation_pool(
    config: &ServerConfig,
    giaddr: u32,
    interface_address: u32,
) -> Option<usize> {
    if giaddr == 0 {
        pool_of(&config.interface_pools, interface_address)
    } else {
        pool_of(&config.relay_pools, giaddr)
    }
}

/// `receivePool`: an INFORM with 'ciaddr' set is located by its own
/// address (RFC 2131 sections 3.4 and 4.3.5); every other message by the
/// interface or relay it came through.
pub(super) fn receive_pool(
    config: &ServerConfig,
    kind: dhcp::MessageType,
    ciaddr: u32,
    giaddr: u32,
    interface_address: u32,
) -> Option<usize> {
    match kind {
        dhcp::MessageType::Inform => {
            if ciaddr != 0 {
                return subnet_pool(&config.pools, ciaddr);
            }
        }
        _ => {}
    }
    allocation_pool(config, giaddr, interface_address)
}

/// A live lease of `address` to a client other than `key`.
pub(super) fn bound_to_other(b: &Binding, key: &ClientKey, address: u32) -> bool {
    let activity = b.activity;
    match activity {
        Activity::Inactive => return false,
        Activity::Active => {}
    }
    if b.address != address {
        return false;
    }
    !same_key(&b.key, key)
}

/// `available`'s binding test, stopping at the first match.
pub(super) fn bound_elsewhere(bindings: &[Binding], key: &ClientKey, address: u32) -> bool {
    let mut i = 0;
    while i < bindings.len() {
        if bound_to_other(&bindings[i], key, address) {
            return true;
        }
        i += 1;
    }
    false
}

/// A reserving offer of `address`, still held at `now`, to a client other
/// than `key`.
pub(super) fn offered_to_other(o: &HeldOffer, now: u64, key: &ClientKey, address: u32) -> bool {
    let hold = o.hold;
    match hold {
        Hold::Shares => return false,
        Hold::Reserves => {}
    }
    if now >= o.held_until {
        return false;
    }
    if o.address != address {
        return false;
    }
    !same_key(&o.key, key)
}

/// `available`'s offer test, stopping at the first match.
pub(super) fn offered_elsewhere(
    offers: &[HeldOffer],
    now: u64,
    key: &ClientKey,
    address: u32,
) -> bool {
    let mut i = 0;
    while i < offers.len() {
        if offered_to_other(&offers[i], now, key, address) {
            return true;
        }
        i += 1;
    }
    false
}

/// A check of `address` for a client other than `key`.
pub(super) fn checked_for_other<B>(p: &PendingOffer<B>, key: &ClientKey, address: u32) -> bool {
    if p.address != address {
        return false;
    }
    !same_key(&p.key, key)
}

/// `available`'s check test, stopping at the first match.
pub(super) fn checked_elsewhere<B>(
    checks: &[PendingOffer<B>],
    key: &ClientKey,
    address: u32,
) -> bool {
    let mut i = 0;
    while i < checks.len() {
        if checked_for_other(&checks[i], key, address) {
            return true;
        }
        i += 1;
    }
    false
}

/// `bindingFor`: the row of the first binding of `key` (RFC 2131 section
/// 4.2, exact key).
pub(super) fn binding_for(bindings: &[Binding], key: &ClientKey) -> Option<usize> {
    let mut i = 0;
    while i < bindings.len() {
        if same_key(&bindings[i].key, key) {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// `RequestKind`: RFC 2131 section 4.3.2, the client state a DHCPREQUEST
/// comes from, told apart by 'server identifier', 'requested IP address'
/// and 'ciaddr'.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum RequestKind {
    /// SELECTING: the chosen server and the offered address.
    Selecting(u32, u32),
    /// INIT-REBOOT: the remembered address.
    Rebooting(u32),
    /// RENEWING or REBINDING: the client's address.
    Extending(u32),
}

/// `requestKind`: the kind of a DHCPREQUEST, none for an invalid
/// combination of the three fields or another message type.
pub(super) fn request_kind(
    kind: dhcp::MessageType,
    server_id: Option<u32>,
    requested: Option<u32>,
    ciaddr: u32,
) -> Option<RequestKind> {
    match kind {
        dhcp::MessageType::Request => {}
        _ => return None,
    }
    match server_id {
        Some(chosen) => selecting(chosen, requested, ciaddr),
        None => match requested {
            Some(a) => rebooting(a, ciaddr),
            None => extending(ciaddr),
        },
    }
}

/// A DHCPREQUEST naming a server: SELECTING, with an address and no
/// 'ciaddr'.
fn selecting(chosen: u32, requested: Option<u32>, ciaddr: u32) -> Option<RequestKind> {
    match requested {
        Some(a) => {
            if ciaddr == 0 {
                Some(RequestKind::Selecting(chosen, a))
            } else {
                None
            }
        }
        None => None,
    }
}

/// A DHCPREQUEST with only a requested address: INIT-REBOOT, no 'ciaddr'.
fn rebooting(a: u32, ciaddr: u32) -> Option<RequestKind> {
    if ciaddr == 0 {
        Some(RequestKind::Rebooting(a))
    } else {
        None
    }
}

/// A DHCPREQUEST with neither: RENEWING or REBINDING, 'ciaddr' set.
fn extending(ciaddr: u32) -> Option<RequestKind> {
    if ciaddr != 0 {
        Some(RequestKind::Extending(ciaddr))
    } else {
        None
    }
}

/// Whether the server may extend leases of pool `index` on its own
/// authority (`renewalAuthority`, RFC 2131 section 4.3.2).
pub(super) fn authorized(config: &ServerConfig, index: usize) -> bool {
    let mut i = 0;
    while i < config.renewal_authority.len() {
        if config.renewal_authority[i] == index {
            return true;
        }
        i += 1;
    }
    false
}

/// Whether the server may lease `a`, an address of `pool` (row `index`),
/// on its own authority (RFC 2131 section 4.3.2).
fn authority_covers(config: &ServerConfig, index: usize, pool: &Pool, a: u32) -> bool {
    if !authorized(config, index) {
        return false;
    }
    crate::contains(&pool.addresses, a)
}

/// Whether a request extends a lease the server has no authority to
/// renew: then the ACK keeps the existing binding's expiry
/// (`AckDuration`'s middle conjunct, RFC 2131 sections 3.3 and 4.3.2).
fn keeps_expiry(config: &ServerConfig, index: usize, kind: Option<RequestKind>) -> bool {
    match kind {
        Some(RequestKind::Extending(_)) => !authorized(config, index),
        _ => false,
    }
}

/// The lease duration configured for `key`, from the first row naming it.
pub(super) fn configured_duration(
    table: &[(ClientKey, Duration)],
    key: &ClientKey,
) -> Option<Duration> {
    let mut i = 0;
    while i < table.len() {
        if same_key(&table[i].0, key) {
            return Some(table[i].1);
        }
        i += 1;
    }
    None
}

/// Whether `d` is zero seconds.
fn zero_seconds(d: Duration) -> bool {
    match d {
        Duration::Seconds(n) => n == 0,
        Duration::Infinity => false,
    }
}

/// `policyDuration`: RFC 2131 sections 4.2 and 4.3.1, the client's
/// configured duration; else the pool default when no lease is asked for,
/// requests are ignored or zero is asked for; else the asked lease within
/// the pool maximum.
pub(super) fn policy_duration(
    config: &ServerConfig,
    key: &ClientKey,
    lease_time: Option<Duration>,
    pool: &Pool,
) -> Duration {
    match configured_duration(&config.client_lease_durations, key) {
        Some(d) => return d,
        None => {}
    }
    let wanted = match lease_time {
        Some(w) => w,
        None => return pool.default_lease,
    };
    let requests = config.lease_requests;
    match requests {
        LeaseRequests::Ignored => return pool.default_lease,
        LeaseRequests::Honored => {}
    }
    if zero_seconds(wanted) {
        return pool.default_lease;
    }
    if crate::dur_le(wanted, pool.maximum_lease) {
        wanted
    } else {
        pool.maximum_lease
    }
}

/// Whether `overrides` assigns any address to `key`.
pub(super) fn overridden(overrides: &[(ClientKey, u32)], key: &ClientKey) -> bool {
    let mut found = false;
    let mut i = 0;
    while i < overrides.len() {
        found |= same_key(&overrides[i].0, key);
        i += 1;
    }
    found
}

/// `remaining`: RFC 2131 section 3.3, the whole seconds left of a live
/// lease that expires at `expires`, or an infinite lease. The seconds fit
/// 32 bits: `Server::new` refuses a binding that expires 2^32 seconds or
/// more ahead, and every binding the server commits expires sooner.
pub(super) fn remaining(now: u64, expires: Option<u64>) -> Duration {
    match expires {
        None => Duration::Infinity,
        Some(t) => {
            let left = if t > now { t - now } else { 0 };
            Duration::Seconds((left / 1000) as u32)
        }
    }
}

/// `serverTimers`: RFC 2131 section 4.4.5, the renewal and rebinding
/// times a reply advertising `duration` carries. For an infinite lease the
/// configured ones when a client accepts them (`infinite_timers`), else
/// none; for a finite lease under three seconds none. Otherwise
/// the configured ones when they come in order before the lease ends, else
/// one half and seven eighths of the lease; each default is moved later by
/// the same fuzz, the entropy `word` modulo a sixteenth of the lease.
pub(super) fn server_timers(
    duration: Duration,
    t1: Option<Duration>,
    t2: Option<Duration>,
    word: u32,
) -> (Option<Duration>, Option<Duration>) {
    let n = match duration {
        Duration::Infinity => return infinite_timers(t1, t2),
        Duration::Seconds(n) => n,
    };
    if n < 3 {
        return (None, None);
    }
    let fuzz = if n < 16 { 0 } else { word % (n / 16) };
    // Each sum is below `n`: the fuzz is below a sixteenth of it.
    let half = Duration::Seconds(n / 2 + fuzz);
    let later = Duration::Seconds(seven_eighths(n) + fuzz);
    let first = match t1 {
        Some(d) => d,
        None => half,
    };
    let second = match t2 {
        Some(d) => d,
        None => later,
    };
    if timers_ordered(duration, first, second) {
        (Some(first), Some(second))
    } else {
        (Some(half), Some(later))
    }
}

/// The timers of an infinite lease: the configured ones when the client's
/// test of a lease (`leaseFrom`) accepts them, both absent or T1 before a
/// finite T2; else none, so the reply still carries a coherent lease
/// (RFC 2131 section 4.4.5).
fn infinite_timers(
    t1: Option<Duration>,
    t2: Option<Duration>,
) -> (Option<Duration>, Option<Duration>) {
    let a = crate::relative_timer(Duration::Infinity, t1, 1, 2);
    let b = crate::relative_timer(Duration::Infinity, t2, 7, 8);
    if infinite_coherent(a, b) {
        (t1, t2)
    } else {
        (None, None)
    }
}

/// `(a.isNone && b.isNone) || (ltT a b && ltT b none)`.
fn infinite_coherent(a: Option<u64>, b: Option<u64>) -> bool {
    match a {
        None => match b {
            None => true,
            Some(_) => false,
        },
        Some(x) => match b {
            None => false,
            Some(y) => x < y,
        },
    }
}

/// `7 * n / 8`, computed without overflow.
fn seven_eighths(n: u32) -> u32 {
    ((7 * u64::from(n)) / 8) as u32
}

/// Whether the timers `first` and then `second` come in order before a
/// lease of `duration` ends (`serverTimers`' test, through `ltT`).
fn timers_ordered(duration: Duration, first: Duration, second: Duration) -> bool {
    let a = crate::relative_timer(duration, Some(first), 1, 2);
    let b = crate::relative_timer(duration, Some(second), 7, 8);
    crate::lt_t(a, b) && crate::lt_t(b, crate::deadline(0, duration))
}

impl<B, const OUT: usize> Server<B, OUT> {
    /// `available`: RFC 2131 sections 3.1 and 4.3.1, `address` is not
    /// marked in use, leased to another client, held for another client's
    /// offer, or being checked for another client.
    pub(super) fn available(&self, key: &ClientKey, address: u32) -> bool {
        if crate::contains(&self.unavailable, address) {
            return false;
        }
        if bound_elsewhere(&self.bindings, key, address) {
            return false;
        }
        if offered_elsewhere(&self.offers, self.now, key, address) {
            return false;
        }
        !checked_elsewhere(&self.checks, key, address)
    }

    /// `offerAddresses`' `usable`: `address` is in `pool` and available
    /// to `key`.
    pub(super) fn usable(&self, pool: &Pool, key: &ClientKey, address: u32) -> bool {
        if !crate::contains(&pool.addresses, address) {
            return false;
        }
        self.available(key, address)
    }

    /// The first address the configuration assigns to `key` that is
    /// usable from `pool`.
    pub(super) fn override_address(&self, pool: &Pool, key: &ClientKey) -> Option<u32> {
        let mut i = 0;
        while i < self.config.address_overrides.len() {
            let (named, address) = self.override_at(i, key);
            if named && self.usable(pool, key, address) {
                return Some(address);
            }
            i += 1;
        }
        None
    }

    /// Whether override row `i` names `key`, and its address.
    fn override_at(&self, i: usize, key: &ClientKey) -> (bool, u32) {
        let row = &self.config.address_overrides[i];
        (same_key(&row.0, key), row.1)
    }

    /// The address of `key`'s binding, when it is in pool `index` and
    /// usable from `pool` (RFC 2131 section 4.3.1, the current or
    /// previous address).
    pub(super) fn remembered_address(
        &self,
        index: usize,
        pool: &Pool,
        key: &ClientKey,
    ) -> Option<u32> {
        let row = match binding_for(&self.bindings, key) {
            Some(j) => j,
            None => return None,
        };
        let (in_pool, address) = self.binding_at(row, index);
        if !in_pool {
            return None;
        }
        if self.usable(pool, key, address) {
            Some(address)
        } else {
            None
        }
    }

    /// Whether binding row `j` is in pool `index`, and its address.
    fn binding_at(&self, j: usize, index: usize) -> (bool, u32) {
        let b = &self.bindings[j];
        (b.pool == index, b.address)
    }

    /// Whether binding row `j` is live, and its expiry.
    fn binding_life(&self, j: usize) -> (Activity, Option<u64>) {
        let b = &self.bindings[j];
        (b.activity, b.expires)
    }

    /// `AckDuration`: the lease an ACK advertises and commits, one
    /// duration for both (RFC 2131 sections 3.3, 4.3.1 and 4.3.2). A
    /// renewal the server has no authority for keeps what is left of the
    /// client's binding; every other ACK takes the lease policy of pool
    /// `index`. `None` without such a binding or pool, which
    /// `mayAcknowledge` rules out.
    pub(super) fn ack_duration(
        &self,
        index: usize,
        key: &ClientKey,
        lease_time: Option<Duration>,
        kind: Option<RequestKind>,
    ) -> Option<Duration> {
        if keeps_expiry(&self.config, index, kind) {
            return self.kept_duration(key);
        }
        if index >= self.config.pools.len() {
            return None;
        }
        Some(policy_duration(
            &self.config,
            key,
            lease_time,
            &self.config.pools[index],
        ))
    }

    /// `mayAcknowledge`: RFC 2131 sections 3.1, 3.2 and 4.3.2, whether a
    /// DHCPREQUEST of kind `kind` from `key` received for pool `index` may
    /// have an ACK. SELECTING names this server and an available pool
    /// address; INIT-REBOOT names an available address on the subnet that
    /// the client's binding in this pool holds; RENEWING or REBINDING names
    /// an available address on the subnet that the server may lease on its
    /// own authority, or that the client's live binding in this pool holds.
    pub(super) fn may_acknowledge(
        &self,
        key: &ClientKey,
        kind: Option<RequestKind>,
        index: usize,
    ) -> bool {
        if index >= self.config.pools.len() {
            return false;
        }
        let pool = &self.config.pools[index];
        match kind {
            None => false,
            Some(RequestKind::Selecting(chosen, a)) => self.may_select(pool, key, chosen, a),
            Some(RequestKind::Rebooting(a)) => self.may_reboot(index, pool, key, a),
            Some(RequestKind::Extending(a)) => self.may_extend(index, pool, key, a),
        }
    }

    /// `mayAcknowledge` of a SELECTING request for `server` and `a`.
    fn may_select(&self, pool: &Pool, key: &ClientKey, chosen: u32, a: u32) -> bool {
        if !crate::contains(&self.config.addresses, chosen) {
            return false;
        }
        if !crate::contains(&pool.addresses, a) {
            return false;
        }
        self.available(key, a)
    }

    /// `mayAcknowledge` of an INIT-REBOOT request for `a`.
    fn may_reboot(&self, index: usize, pool: &Pool, key: &ClientKey, a: u32) -> bool {
        if !on_subnet(pool, a) {
            return false;
        }
        let row = match binding_for(&self.bindings, key) {
            Some(j) => j,
            None => return false,
        };
        let (in_pool, address) = self.binding_at(row, index);
        if !in_pool {
            return false;
        }
        if address != a {
            return false;
        }
        self.available(key, a)
    }

    /// `mayAcknowledge` of a RENEWING or REBINDING request for `a`.
    fn may_extend(&self, index: usize, pool: &Pool, key: &ClientKey, a: u32) -> bool {
        if !on_subnet(pool, a) {
            return false;
        }
        if !self.extendable(index, pool, key, a) {
            return false;
        }
        self.available(key, a)
    }

    /// The last test of `mayAcknowledge` for an extension of `a`: the
    /// server may lease `a` from pool `index` on its own authority, or
    /// `key`'s binding is a live lease of `a` in that pool.
    fn extendable(&self, index: usize, pool: &Pool, key: &ClientKey, a: u32) -> bool {
        if authority_covers(&self.config, index, pool, a) {
            return true;
        }
        let row = match binding_for(&self.bindings, key) {
            Some(j) => j,
            None => return false,
        };
        let (in_pool, address) = self.binding_at(row, index);
        let (activity, _) = self.binding_life(row);
        matches!(activity, Activity::Active) & in_pool & (address == a)
    }

    /// `shouldNak`: RFC 2131 sections 3.2 and 4.3.2, whether a
    /// DHCPREQUEST that `may_acknowledge` refuses has a NAK. SELECTING this
    /// server: always. INIT-REBOOT: off the subnet, or when the client's
    /// binding is live or under this server's renewal authority. RENEWING
    /// or REBINDING, only with renewal authority for the pool: off the
    /// subnet, or when the client's binding holds another address. A
    /// client unknown on its correct subnet gets no reply.
    pub(super) fn should_nak(
        &self,
        key: &ClientKey,
        kind: Option<RequestKind>,
        index: usize,
    ) -> bool {
        if index >= self.config.pools.len() {
            return false;
        }
        match kind {
            None => false,
            Some(RequestKind::Selecting(chosen, _)) => {
                if !crate::contains(&self.config.addresses, chosen) {
                    return false;
                }
                !self.may_acknowledge(key, kind, index)
            }
            Some(RequestKind::Rebooting(a)) => self.reboot_nak(key, kind, index, a),
            Some(RequestKind::Extending(a)) => self.extend_nak(key, index, a),
        }
    }

    /// `shouldNak` of an INIT-REBOOT request for `a`.
    fn reboot_nak(&self, key: &ClientKey, kind: Option<RequestKind>, index: usize, a: u32) -> bool {
        if !on_subnet(&self.config.pools[index], a) {
            return true;
        }
        let row = match binding_for(&self.bindings, key) {
            Some(j) => j,
            None => return false,
        };
        let (activity, _) = self.binding_life(row);
        if !matches!(activity, Activity::Active) {
            let (pool, _) = self.binding_place(row);
            if !authorized(&self.config, pool) {
                return false;
            }
        }
        !self.may_acknowledge(key, kind, index)
    }

    /// `shouldNak` of a RENEWING or REBINDING request for `a`.
    fn extend_nak(&self, key: &ClientKey, index: usize, a: u32) -> bool {
        if !authorized(&self.config, index) {
            return false;
        }
        if !on_subnet(&self.config.pools[index], a) {
            return true;
        }
        let row = match binding_for(&self.bindings, key) {
            Some(j) => j,
            None => return false,
        };
        let (_, address) = self.binding_place(row);
        address != a
    }

    /// The pool and address of binding row `j`.
    fn binding_place(&self, j: usize) -> (usize, u32) {
        let b = &self.bindings[j];
        (b.pool, b.address)
    }

    /// `ackExpiry`: the absolute expiry an ACK commits (RFC 2131 sections
    /// 3.3 and 4.3.2). A renewal the server has no authority for keeps the
    /// client's binding's own expiry to the millisecond, not the seconds
    /// the ACK advertises rounded down; every other ACK commits
    /// `committed` from now. `None` is an infinite lease.
    pub(super) fn ack_expiry(
        &self,
        index: usize,
        key: &ClientKey,
        kind: Option<RequestKind>,
        committed: Duration,
    ) -> Option<u64> {
        if keeps_expiry(&self.config, index, kind) {
            if let Some(j) = binding_for(&self.bindings, key) {
                let (_, expires) = self.binding_life(j);
                return expires;
            }
        }
        crate::deadline(self.now, committed)
    }

    /// What is left of `key`'s binding, `None` without one.
    fn kept_duration(&self, key: &ClientKey) -> Option<Duration> {
        let row = match binding_for(&self.bindings, key) {
            Some(j) => j,
            None => return None,
        };
        let (_, expires) = self.binding_life(row);
        Some(remaining(self.now, expires))
    }

    /// `offerDuration`: RFC 2131 section 4.3.1, the lease policy when the
    /// client asks for a lease time or has no live binding, else what is
    /// left of its live lease (section 3.3). Zero seconds when there is no
    /// such pool.
    pub(super) fn offer_duration(
        &self,
        index: usize,
        key: &ClientKey,
        lease_time: Option<Duration>,
    ) -> Duration {
        if index >= self.config.pools.len() {
            return Duration::Seconds(0);
        }
        let pool = &self.config.pools[index];
        match lease_time {
            Some(_) => return policy_duration(&self.config, key, lease_time, pool),
            None => {}
        }
        match binding_for(&self.bindings, key) {
            Some(j) => {
                let (activity, expires) = self.binding_life(j);
                match activity {
                    Activity::Active => return remaining(self.now, expires),
                    Activity::Inactive => {}
                }
            }
            None => {}
        }
        policy_duration(&self.config, key, lease_time, pool)
    }

    /// The first address of `pool` usable by `key`. Each address is in
    /// the pool, so only its availability is tested.
    pub(super) fn pool_address(&self, pool: &Pool, key: &ClientKey) -> Option<u32> {
        let mut i = 0;
        while i < pool.addresses.len() {
            let address = pool.addresses[i];
            if self.available(key, address) {
                return Some(address);
            }
            i += 1;
        }
        None
    }

    /// The head of `offerAddresses` (RFC 2131 section 4.3.1): an address
    /// the configuration assigns to the client, else its current or
    /// previous address, else the address it asks for, else the first
    /// free address of the pool. `None` when there is no such pool or
    /// none of these is usable.
    pub(super) fn offer_address(
        &self,
        index: usize,
        key: &ClientKey,
        requested: Option<u32>,
    ) -> Option<u32> {
        if index >= self.config.pools.len() {
            return None;
        }
        let pool = &self.config.pools[index];
        if overridden(&self.config.address_overrides, key) {
            return self.override_address(pool, key);
        }
        match self.remembered_address(index, pool, key) {
            Some(a) => return Some(a),
            None => {}
        }
        match self.requested_address(pool, key, requested) {
            Some(a) => return Some(a),
            None => {}
        }
        self.pool_address(pool, key)
    }

    /// The address the client asks for, when it is usable from `pool`.
    pub(super) fn requested_address(
        &self,
        pool: &Pool,
        key: &ClientKey,
        requested: Option<u32>,
    ) -> Option<u32> {
        let a = match requested {
            Some(a) => a,
            None => return None,
        };
        if self.usable(pool, key, a) {
            Some(a)
        } else {
            None
        }
    }
}
