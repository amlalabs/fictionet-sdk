//! The server's answer to each client message (RFC 2131 section 4.3,
//! `ServerStep`): DHCPDISCOVER (4.3.1), DHCPREQUEST in its SELECTING,
//! INIT-REBOOT, RENEWING and REBINDING forms (4.3.2), DHCPDECLINE (4.3.3),
//! DHCPRELEASE (4.3.4) and DHCPINFORM (4.3.5).
//!
//! Before it offers or acknowledges an address the server tests what the
//! rules need of it: the address is on the client's subnet, in the pool or
//! the client's own live lease, not marked not available and not leased to
//! another client (`mayGive`, RFC 2131 section 1.6), and usable under the
//! subnet mask the reply carries (RFC 1122 section 3.2.1.3). It stays
//! silent otherwise (section 4.2: servers "are not required to respond to
//! every DHCPDISCOVER and DHCPREQUEST message they receive").

use fictionet_proto_dhcp::dhcp;

use super::config::{Authority, Config, LeaseRequests, Pool, on_pool, pool_of};
use super::reply::{self, Answer, duration_octets};
use super::request::{Address, Request};
use super::select::{self, Context, Draft, Timer, config_param};
use super::table::{self, active, binding_for, bound_elsewhere, declined_row, offered_elsewhere};
use super::{
    Binding, Key, Memory, Offer, Outcome, PARAM_BYTES_MAX, PARAMS_MAX, Params, Server, Stored,
};
use crate::Duration;

/// `netOf`: where the client is. A DHCPINFORM's own address (RFC 2131
/// sections 3.4 and 4.3.5); else the relay's (section 4.3.1); else the
/// client's address; else the receiving interface's.
pub(super) const fn net_of(request: &Request, interface: u32) -> u32 {
    let ciaddr = request.header.ciaddr;
    if matches!(request.kind, dhcp::MessageType::Inform) & (ciaddr != 0) {
        return ciaddr;
    }
    if request.header.giaddr != 0 {
        return request.header.giaddr;
    }
    if ciaddr != 0 {
        return ciaddr;
    }
    interface
}

/// The form of a DHCPREQUEST (RFC 2131 section 4.3.2, Table 4), told apart
/// by 'server identifier', 'requested IP address' and 'ciaddr'.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum RequestKind {
    /// SELECTING: the chosen server and the offered address.
    Selecting(u32, u32),
    /// INIT-REBOOT: the remembered address.
    Rebooting(u32),
    /// RENEWING or REBINDING: the client's address.
    Extending(u32),
}

/// The form of `request`, none for a combination of the three fields no
/// client state sends.
pub(super) const fn request_kind(request: &Request) -> Option<RequestKind> {
    let ciaddr = request.header.ciaddr;
    match request.server_id {
        Address::Valid(chosen) => match request.requested {
            Address::Valid(a) => {
                if ciaddr == 0 {
                    Some(RequestKind::Selecting(chosen, a))
                } else {
                    None
                }
            }
            _ => None,
        },
        Address::Invalid => None,
        Address::Absent => match request.requested {
            Address::Valid(a) => {
                if ciaddr == 0 {
                    Some(RequestKind::Rebooting(a))
                } else {
                    None
                }
            }
            Address::Invalid => None,
            Address::Absent => {
                if ciaddr != 0 {
                    Some(RequestKind::Extending(ciaddr))
                } else {
                    None
                }
            }
        },
    }
}

/// Whether `d` is zero seconds.
const fn zero_seconds(d: Duration) -> bool {
    match d {
        Duration::Seconds(n) => n == 0,
        Duration::Infinity => false,
    }
}

/// The lease the policy gives a client asking for `wanted` (RFC 2131
/// section 4.3.1): the default lease when none is asked for, requests are
/// ignored or zero is asked for; else the asked lease within the maximum.
pub(super) fn policy_duration(config: Config<'_>, wanted: Option<Duration>) -> Duration {
    let w = match wanted {
        Some(w) => w,
        None => return config.default_lease,
    };
    let requests = config.lease_requests;
    match requests {
        LeaseRequests::Ignored => return config.default_lease,
        LeaseRequests::Honored => {}
    }
    if zero_seconds(w) {
        return config.default_lease;
    }
    if crate::dur_le(w, config.maximum_lease) {
        w
    } else {
        config.maximum_lease
    }
}

/// `relTo`: the whole seconds from `now_s` to `expires_s`, infinity for an
/// infinite lease. [`Server::new`] refuses a binding that ends 2^32 - 1
/// seconds or more ahead, and every binding the server writes ends sooner,
/// so the seconds fit the lease time field.
pub(super) const fn remaining(now_s: u64, expires_s: Option<u64>) -> Duration {
    match expires_s {
        None => Duration::Infinity,
        Some(t) => {
            let left = if t > now_s { t - now_s } else { 0 };
            Duration::Seconds(left as u32)
        }
    }
}

/// The moment a lease of `d` from `now_s` ends; `None` for an infinite
/// lease.
pub(super) const fn deadline_s(now_s: u64, d: Duration) -> Option<u64> {
    match d {
        Duration::Seconds(n) => Some(now_s + n as u64),
        Duration::Infinity => None,
    }
}

/// `serverTimers`: RFC 2131 section 4.4.5, the renewal and rebinding times
/// a reply advertising `duration` carries. For an infinite lease the
/// configured ones when a client accepts them, else none; for a finite
/// lease under three seconds none. Otherwise the configured ones when they
/// come in order before the lease ends, else one half and seven eighths
/// of the lease; each default moved later by the same fuzz, `word` modulo
/// a sixteenth of the lease ("Times T1 and T2 SHOULD be chosen with some
/// random 'fuzz' around a fixed value").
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
/// finite T2; else none (RFC 2131 section 4.4.5).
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
const fn infinite_coherent(a: Option<u64>, b: Option<u64>) -> bool {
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
const fn seven_eighths(n: u32) -> u32 {
    ((7 * n as u64) / 8) as u32
}

/// Whether the timers `first` and then `second` come in order before a
/// lease of `duration` ends (`serverTimers`' test, through `ltT`).
fn timers_ordered(duration: Duration, first: Duration, second: Duration) -> bool {
    let a = crate::relative_timer(duration, Some(first), 1, 2);
    let b = crate::relative_timer(duration, Some(second), 7, 8);
    if !crate::lt_t(a, b) {
        return false;
    }
    crate::lt_t(b, crate::deadline(0, duration))
}

/// A word that spreads clients' timers apart: the client's identity,
/// folded. The same client gets the same fuzz on every reply, so the
/// timers it was given are the ones the server gives again.
fn key_word(key: &Key) -> u32 {
    let mut h: u64 = 0;
    let mut i = 0;
    while i < key.length {
        h = (h * 31 + key.octets[i] as u64) % 4_294_967_291;
        i += 1;
    }
    h as u32
}

/// Whether `a` is one of the addresses pool `p` leases.
pub(super) const fn in_range(p: &Pool, a: u32) -> bool {
    (p.first <= a) & (a <= p.last)
}

/// `authority a`: the server may extend leases of `a` on its own
/// authority (RFC 2131 section 4.3.2).
pub(super) fn authority(config: Config<'_>, a: u32) -> bool {
    match pool_of(config.pools, a) {
        Some(p) => {
            let auth = config.pools[p].authority;
            matches!(auth, Authority::Extends)
        }
        None => false,
    }
}

/// The value of the subnet mask (option 1) a draft carries.
fn draft_mask(draft: &Draft) -> Option<u32> {
    match draft.find(1) {
        Some((start, length)) => {
            if length == 4 {
                Some(crate::values::be32(&draft.values[start..start + 4], 0))
            } else {
                None
            }
        }
        None => None,
    }
}

/// The configuration parameters a reply carries, to record in the
/// binding (RFC 2131 section 3.1: the server commits them with the
/// binding); `None` when they do not fit a binding.
fn recorded(draft: &Draft) -> Option<Params> {
    let mut params = Params::EMPTY;
    let mut used = 0;
    let mut i = 0;
    while i < draft.count {
        let e = draft.entries[i];
        if config_param(e.code) {
            if params.count >= PARAMS_MAX {
                return None;
            }
            if e.len > PARAM_BYTES_MAX - used {
                return None;
            }
            params.octets[used..used + e.len]
                .copy_from_slice(&draft.values[e.start..e.start + e.len]);
            params.entries[params.count] = Stored {
                code: e.code,
                start: used as u16,
                length: e.len as u8,
            };
            params.count += 1;
            used += e.len;
        }
        i += 1;
    }
    Some(params)
}

/// A duration in eighths of a second, `None` for infinity
/// (`Duration.scale 8`).
const fn eighths(d: Duration) -> Option<u64> {
    match d {
        Duration::Seconds(n) => Some(8 * n as u64),
        Duration::Infinity => None,
    }
}

/// `durBefore` on eighths, `None` being infinity.
const fn before(a: Option<u64>, b: Option<u64>) -> bool {
    match a {
        None => false,
        Some(x) => match b {
            None => true,
            Some(y) => x < y,
        },
    }
}

/// `ServerTimesMust` of a reply carrying lease `lease` and the timers `t1`
/// and `t2` (RFC 2131 section 4.4.5): T1, by default half the lease,
/// before T2, by default seven eighths of it, before the lease ends; or an
/// infinite lease whose timers are infinite.
pub(super) const fn times_ok(lease: Duration, t1: Option<Duration>, t2: Option<Duration>) -> bool {
    let l = eighths(lease);
    let e1 = match t1 {
        Some(d) => eighths(d),
        None => match l {
            Some(x) => Some(x / 2),
            None => None,
        },
    };
    let e2 = match t2 {
        Some(d) => eighths(d),
        None => match l {
            Some(x) => Some(x / 8 * 7),
            None => None,
        },
    };
    if before(e1, e2) & before(e2, l) {
        return true;
    }
    match l {
        Some(_) => false,
        None => matches!(e1, None) & matches!(e2, None),
    }
}

/// The rank of carrying the timers `carry1` and `carry2` of `a` and `b`
/// (`ServerParamsMust`): selected values the client requested first, then
/// all selected values, then (for the RFC's SHOULD) the timers carried.
fn rank(a: Timer, b: Timer, carry1: bool, carry2: bool) -> u32 {
    let mut r = 0;
    if carry1 & a.selected {
        r += if a.requested { 100 } else { 10 };
    }
    if carry2 & b.selected {
        r += if b.requested { 100 } else { 10 };
    }
    if carry1 {
        r += 1;
    }
    if carry2 {
        r += 1;
    }
    r
}

/// Whether carrying `carry1` of `a` and `carry2` of `b` is possible and
/// meets `ServerTimesMust` with `lease`.
fn timers_fit(lease: Duration, a: Timer, b: Timer, carry1: bool, carry2: bool) -> bool {
    if carry1 & matches!(a.value, None) {
        return false;
    }
    if carry2 & matches!(b.value, None) {
        return false;
    }
    let t1 = if carry1 { a.value } else { None };
    let t2 = if carry2 { b.value } else { None };
    times_ok(lease, t1, t2)
}

/// Which of the two timers to carry: the best-ranked choice among the four
/// that meets `ServerTimesMust` (carrying neither always does, for a lease
/// of at least a second), earlier ones winning ties.
pub(super) fn choose_timers(lease: Duration, a: Timer, b: Timer) -> (bool, bool) {
    let mut best = (false, false);
    let mut score = 0;
    if timers_fit(lease, a, b, false, true) {
        let r = rank(a, b, false, true);
        if r > score {
            best = (false, true);
            score = r;
        }
    }
    if timers_fit(lease, a, b, true, false) {
        let r = rank(a, b, true, false);
        if r > score {
            best = (true, false);
            score = r;
        }
    }
    if timers_fit(lease, a, b, true, true) {
        let r = rank(a, b, true, true);
        if r > score {
            best = (true, true);
        }
    }
    best
}

/// The lease time (51), T1 (58) and T2 (59) of an offer or acknowledgement
/// of a lease of `d` from pool `pool`.
fn lease_options(draft: &mut Draft, ctx: Context<'_>, d: Duration, pool: &Pool) -> bool {
    if !draft.push(51, &duration_octets(d)) {
        return false;
    }
    let word = key_word(ctx.key);
    let (t1, t2) = server_timers(d, pool.renewal_time, pool.rebinding_time, word);
    let a = select::timer(ctx, 58, t1);
    let b = select::timer(ctx, 59, t2);
    let (carry1, carry2) = choose_timers(d, a, b);
    if carry1 {
        if let Some(v) = a.value {
            if !draft.push(58, &duration_octets(v)) {
                return false;
            }
        }
    }
    if carry2 {
        if let Some(v) = b.value {
            return draft.push(59, &duration_octets(v));
        }
    }
    true
}

/// What an offer or acknowledgement gives: its address and lease.
#[derive(Clone, Copy)]
struct Grant {
    address: u32,
    lease: Duration,
}

/// The options of an offer or acknowledgement in `draft`; `false` when they
/// do not fit, or the address is not usable under the subnet mask the
/// reply carries (`ServerAddressMust`, RFC 1122 section 3.2.1.3).
fn grant_options(draft: &mut Draft, ctx: Context<'_>, answer: Answer, grant: Grant) -> bool {
    let pool = ctx.config.pools[ctx.pool];
    if !reply::controls(draft, answer, pool.server_address) {
        return false;
    }
    if !lease_options(draft, ctx, grant.lease, &pool) {
        return false;
    }
    if !reply::closing(draft, ctx.request, ctx.joined, answer) {
        return false;
    }
    if !select::parameters(draft, ctx) {
        return false;
    }
    crate::usable(grant.address, draft_mask(draft))
}

/// The reply of `answer` (an offer or an acknowledgement) granting `a` for
/// `lease`, encoded into `out`: its length, its destination, and the
/// configuration parameters it carries; `None` when it cannot be built.
pub(super) fn grant(
    ctx: Context<'_>,
    answer: Answer,
    address: u32,
    lease: Duration,
    out: &mut [u8],
) -> Option<(usize, super::Dest, Params)> {
    let mut draft = Draft::new();
    if !grant_options(&mut draft, ctx, answer, Grant { address, lease }) {
        return None;
    }
    let params = match recorded(&draft) {
        Some(p) => p,
        None => return None,
    };
    let fixed = reply::fixed(ctx.config, ctx.request, answer, address);
    let length = match reply::encode(
        ctx.config,
        ctx.request,
        ctx.joined,
        answer,
        &fixed,
        &mut draft,
        out,
    ) {
        Some(n) => n,
        None => return None,
    };
    let own = ctx.config.pools[ctx.pool].server_address;
    let dest = reply::destination(ctx.config, ctx.request, answer, address, own);
    Some((length, dest, params))
}

/// A DHCPACK to a DHCPINFORM (RFC 2131 sections 3.4 and 4.3.5): the
/// parameters the rules select for the client on pool `pool`, with
/// `binding` none, encoded into `out`; its length and destination.
pub(super) fn parameters_only(
    config: Config<'_>,
    request: &Request,
    joined: &[u8],
    pool: usize,
    key: &Key,
    binding: &Params,
    out: &mut [u8],
) -> Option<(usize, super::Dest)> {
    let ctx = Context {
        config,
        pool,
        key,
        request,
        joined,
        binding,
    };
    let own = config.pools[pool].server_address;
    let mut draft = Draft::new();
    if !reply::controls(&mut draft, Answer::Inform, own) {
        return None;
    }
    if !reply::closing(&mut draft, request, joined, Answer::Inform) {
        return None;
    }
    if !select::parameters(&mut draft, ctx) {
        return None;
    }
    let fixed = reply::fixed(config, request, Answer::Inform, 0);
    let length = match reply::encode(
        config,
        request,
        joined,
        Answer::Inform,
        &fixed,
        &mut draft,
        out,
    ) {
        Some(n) => n,
        None => return None,
    };
    Some((
        length,
        reply::destination(config, request, Answer::Inform, 0, own),
    ))
}

/// The tables at one moment: the bindings, held offers and declined
/// addresses in use, and the clock.
#[derive(Clone, Copy)]
pub(super) struct Tables<'a> {
    pub bindings: &'a [Binding],
    pub offers: &'a [Offer],
    pub declined: &'a [super::Declined],
    pub now_ms: u64,
}

/// `mayGive`: `a` is not marked not available and not leased to a client
/// other than `key` on `pool` (RFC 2131 sections 1.6 and 4.3.3).
pub(super) fn may_give(t: Tables<'_>, pool: usize, key: &Key, a: u32) -> bool {
    if let Some(_) = declined_row(t.declined, t.declined.len(), a) {
        return false;
    }
    !bound_elsewhere(t.bindings, t.bindings.len(), pool, key, a, t.now_ms / 1000)
}

/// `mayGive`, and `a` is not held for another client's offer.
pub(super) fn available(t: Tables<'_>, pool: usize, key: &Key, a: u32) -> bool {
    if !may_give(t, pool, key, a) {
        return false;
    }
    !offered_elsewhere(t.offers, t.offers.len(), t.now_ms, pool, key, a)
}

/// The first address of pool `p` (row `pool`) available to `key`.
fn free_address(t: Tables<'_>, p: Pool, pool: usize, key: &Key) -> Option<u32> {
    let mut a = p.first;
    while a < p.last {
        if available(t, pool, key, a) {
            return Some(a);
        }
        a += 1;
    }
    if available(t, pool, key, p.last) {
        Some(p.last)
    } else {
        None
    }
}

impl<M: Memory> Server<'_, M> {
    /// The clock in whole seconds.
    pub(super) const fn now_s(&self) -> u64 {
        self.now_ms / 1000
    }

    /// The binding row of `key` on `pool`.
    pub(super) fn binding_of(&self, pool: usize, key: &Key) -> Option<usize> {
        binding_for(self.arenas.bindings.as_ref(), self.bindings_len, pool, key)
    }

    /// Binding row `row`.
    pub(super) fn row(&self, row: usize) -> Binding {
        self.arenas.bindings.as_ref()[row]
    }

    /// `mayGive`: `a` is not marked not available and not leased to a
    /// client other than `key` on `pool` (RFC 2131 sections 1.6 and 4.3.3).
    pub(super) fn may_give(&self, pool: usize, key: &Key, a: u32) -> bool {
        may_give(self.tables(), pool, key, a)
    }

    /// `mayGive`, and `a` is not held for another client's offer (RFC 2131
    /// sections 4.3.1 and 4.3.2: "servers SHOULD NOT reuse offered
    /// addresses").
    pub(super) fn available(&self, pool: usize, key: &Key, a: u32) -> bool {
        available(self.tables(), pool, key, a)
    }

    /// The tables as they are now.
    pub(super) fn tables(&self) -> Tables<'_> {
        Tables {
            bindings: &self.arenas.bindings.as_ref()[..self.bindings_len],
            offers: &self.arenas.offers.as_ref()[..self.offers_len],
            declined: &self.arenas.declined.as_ref()[..self.declined_len],
            now_ms: self.now_ms,
        }
    }

    /// What the server needs of an address it offers or acknowledges
    /// (`ServerStep`'s offer test and `AckCommits`): on the client's subnet
    /// (pool `pool`), in the pool or the client's live lease (binding row
    /// `row`), and one the server may give (`mayGive`).
    pub(super) fn grantable(&self, pool: usize, key: &Key, row: Option<usize>, a: u32) -> bool {
        let p = self.config.pools[pool];
        if !on_pool(&p, a) {
            return false;
        }
        let held = match row {
            Some(j) => {
                let b = self.row(j);
                active(&b, self.now_s()) & (b.address == a)
            }
            None => false,
        };
        if !(in_range(&p, a) | held) {
            return false;
        }
        self.may_give(pool, key, a)
    }

    /// The parameters of binding row `row`, none without one.
    pub(super) fn params_of(&self, row: Option<usize>) -> Params {
        match row {
            Some(j) => self.row(j).params,
            None => Params::EMPTY,
        }
    }

    /// The address to offer `key` on pool `pool` (RFC 2131 section 4.3.1,
    /// `OfferAddrShould`): the client's current address, else its previous
    /// address, else the address it asks for, else the first free address
    /// of the pool.
    fn offer_address(
        &self,
        pool: usize,
        key: &Key,
        row: Option<usize>,
        asked: Option<u32>,
    ) -> Option<u32> {
        let p = self.config.pools[pool];
        if let Some(j) = row {
            let b = self.row(j);
            if active(&b, self.now_s()) {
                if on_pool(&p, b.address) & self.may_give(pool, key, b.address) {
                    return Some(b.address);
                }
            } else if in_range(&p, b.address) & self.available(pool, key, b.address) {
                return Some(b.address);
            }
        }
        if let Some(a) = asked {
            if in_range(&p, a) & self.available(pool, key, a) {
                return Some(a);
            }
        }
        self.free_address(pool, key)
    }

    /// The first address of pool `pool` available to `key`.
    fn free_address(&self, pool: usize, key: &Key) -> Option<u32> {
        free_address(self.tables(), self.config.pools[pool], pool, key)
    }

    /// `OfferLeaseMust` (RFC 2131 section 4.3.1): the lease the client asks
    /// for under the policy; with none asked for, what is left of its live
    /// lease, else the default lease.
    fn offer_duration(&self, request: &Request, row: Option<usize>) -> Duration {
        if let Some(_) = request.lease {
            return policy_duration(self.config, request.lease);
        }
        if let Some(j) = row {
            let b = self.row(j);
            if active(&b, self.now_s()) {
                return remaining(self.now_s(), b.expires_s);
            }
        }
        self.config.default_lease
    }

    /// RFC 2131 section 4.3.1: a DHCPOFFER of an address on the client's
    /// subnet, held for the client. Silent for a client identifier longer
    /// than `client_id_bytes_max`, which no binding keeps (section 4.3.1:
    /// the server "may refuse to allocate an address to a particular
    /// client even though free addresses are available").
    pub(super) fn discover(
        &mut self,
        request: &Request,
        interface: u32,
        out: &mut [u8],
    ) -> Outcome {
        let pool = match pool_of(self.config.pools, net_of(request, interface)) {
            Some(p) => p,
            None => return Outcome::Silent,
        };
        if request.client_id.length > self.config.client_id_bytes_max {
            return Outcome::Silent;
        }
        let key = request.key(self.arenas.joined.as_ref());
        let row = self.binding_of(pool, &key);
        let address = match self.offer_address(pool, &key, row, request.requested.valid()) {
            Some(a) => a,
            None => return Outcome::Silent,
        };
        if !self.grantable(pool, &key, row, address) {
            return Outcome::Silent;
        }
        let lease = self.offer_duration(request, row);
        let params = self.params_of(row);
        let ctx = Context {
            config: self.config,
            pool,
            key: &key,
            request,
            joined: self.arenas.joined.as_ref(),
            binding: &params,
        };
        let (length, dest, _) = match grant(ctx, Answer::Offer, address, lease, out) {
            Some(r) => r,
            None => return Outcome::Silent,
        };
        self.hold(pool, &key, address);
        Outcome::Reply { length, dest }
    }

    /// Holds `address` for `key`'s offer.
    fn hold(&mut self, pool: usize, key: &Key, address: u32) {
        let offer = Offer {
            pool,
            key: *key,
            address,
            held_until_ms: self.now_ms + self.config.offer_hold_ms,
        };
        let len = self.offers_len;
        self.offers_len = table::hold(self.arenas.offers.as_mut(), len, offer);
    }
}
