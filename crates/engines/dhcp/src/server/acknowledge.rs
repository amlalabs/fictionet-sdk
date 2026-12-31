//! The answer to a DHCPREQUEST (RFC 2131 sections 3.1, 3.2 and 4.3.2): a
//! DHCPACK that commits the binding, a DHCPNAK, or silence.
//!
//! A DHCPACK is sent when the request's form allows it (`may_acknowledge`)
//! and what `AckCommits` needs holds: the requested address is on the
//! client's subnet, in the pool or the client's own live lease, and may be
//! given to the client; a renewal the server has no authority for keeps
//! the client's live lease of that address; the binding has a row. A
//! DHCPNAK is sent when the rules of section 4.3.2 say the client's notion
//! is wrong (`should_nak`). A client unknown to the server on its correct
//! subnet gets no reply: "If the DHCP server has no record of this client,
//! then it MUST remain silent".

use core::net::Ipv4Addr;

use super::config::{Authority, Config, on_pool, own_address, pool_of};
use super::receive::{
    RequestKind, authority, deadline_s, in_range, lease_of, net_of, policy_duration, remaining,
    request_kind,
};
use super::reply::{self, Answer};
use super::request::{Address, Request};
use super::select::{Context, Draft};
use super::table::{self, active, inactive_row};
use super::{Binding, Key, LeaseState, Memory, Offer, Outcome, Params, State};
use crate::{Duration, dur_le};

impl<M: Memory> State<M> {
    /// RFC 2131 section 4.3.2. Silent for a client identifier longer than
    /// `client_id_bytes`, which no binding keeps (section 4.2: "DHCP
    /// servers are not required to respond to every DHCPDISCOVER and
    /// DHCPREQUEST message they receive").
    pub(super) fn request(
        &mut self,
        config: Config<'_>,
        request: &Request,
        interface: u32,
        out: &mut [u8],
    ) -> Outcome {
        if request.client_id.length > config.rules.client_id_bytes {
            return Outcome::Silent;
        }
        let key = request.key(self.joined.as_ref());
        match request.server_id {
            Address::Valid(chosen) => {
                if !own_address(config.pools, chosen) {
                    // Section 3.1 step 4: a server not selected takes the
                    // request as notice that its offer was declined.
                    self.forget_offer(config, &key);
                    return Outcome::Silent;
                }
            }
            Address::Invalid => return Outcome::Silent,
            Address::Absent => {}
        }
        let pool = match pool_of(config.pools, net_of(request, interface)) {
            Some(p) => p,
            None => return Outcome::Silent,
        };
        let kind = match request_kind(request) {
            Some(k) => k,
            None => return Outcome::Silent,
        };
        if !request.identified() {
            return Outcome::Silent;
        }
        if self.may_acknowledge(config, pool, &key, kind) {
            if let Some(outcome) = self.acknowledge(config, request, pool, &key, kind, out) {
                return outcome;
            }
        }
        // Section 3.1 step 4: "If the selected server is unable to satisfy
        // the DHCPREQUEST message (e.g., the requested network address has
        // been allocated), the server SHOULD respond with a DHCPNAK".
        if self.should_nak(config, pool, &key, kind) {
            return self.nak(config, request, pool, out);
        }
        Outcome::Silent
    }

    /// Lets go of `key`'s held offers on every pool.
    pub(super) fn forget_offer(&mut self, config: Config<'_>, key: &Key) {
        self.unmark_key_offers(config, key);
        let len = self.offers_len;
        self.offers_len = table::drop_key_offers(self.offers.as_mut(), len, key);
    }

    /// The form's test (RFC 2131 sections 3.1, 3.2 and 4.3.2). SELECTING:
    /// the address must be available to the client. The grant checks
    /// the pool and the reply checks the offer or live binding.
    /// INIT-REBOOT: the client's binding on this subnet holds the address,
    /// and it is available. RENEWING or REBINDING: an available address on
    /// the subnet that the server may lease on its own authority, or that
    /// the client's live lease holds.
    fn may_acknowledge(
        &self,
        config: Config<'_>,
        pool: usize,
        key: &Key,
        kind: RequestKind,
    ) -> bool {
        let p = config.pools[pool];
        match kind {
            RequestKind::Selecting(_, a) => self.available(pool, key, a),
            RequestKind::Rebooting(a) => {
                if !on_pool(&p, a) {
                    return false;
                }
                match self.binding_of(pool, key) {
                    Some(j) => (self.row(j).address.to_bits() == a) & self.available(pool, key, a),
                    None => false,
                }
            }
            RequestKind::Extending(a) => {
                if !on_pool(&p, a) {
                    return false;
                }
                if !self.extendable(config, pool, key, a) {
                    return false;
                }
                self.available(pool, key, a)
            }
        }
    }

    /// The server may lease `a` of pool `pool` on its own authority, or
    /// `key`'s live lease holds it.
    fn extendable(&self, config: Config<'_>, pool: usize, key: &Key, a: u32) -> bool {
        let p = config.pools[pool];
        if authority(config, a) & in_range(&p, a) {
            return true;
        }
        match self.binding_of(pool, key) {
            Some(j) => {
                let b = self.row(j);
                active(&b, self.now_s()) & (b.address.to_bits() == a)
            }
            None => false,
        }
    }

    /// Whether the client's notion is wrong (RFC 2131 sections 3.2 and
    /// 4.3.2). SELECTING this server: an address it cannot give. INIT-REBOOT:
    /// off the subnet, or a binding the server knows says the address is
    /// not the client's ([`Self::notion_wrong`]). RENEWING or REBINDING,
    /// only with authority for the pool: off the subnet, or the client's
    /// binding holds another address.
    fn should_nak(&self, config: Config<'_>, pool: usize, key: &Key, kind: RequestKind) -> bool {
        let p = config.pools[pool];
        match kind {
            RequestKind::Selecting(_, _) => true,
            RequestKind::Rebooting(a) => {
                if !on_pool(&p, a) {
                    return true;
                }
                match self.binding_of(pool, key) {
                    Some(j) => self.notion_wrong(config, pool, key, j, a),
                    None => false,
                }
            }
            RequestKind::Extending(a) => {
                let auth = p.authority;
                if !matches!(auth, Authority::Extends) {
                    return false;
                }
                if !on_pool(&p, a) {
                    return true;
                }
                match self.binding_of(pool, key) {
                    Some(j) => self.row(j).address.to_bits() != a,
                    None => false,
                }
            }
        }
    }

    /// INIT-REBOOT for `a` on pool `pool` from `key`, whose binding is row
    /// `row`: whether "the client's notion of its IP address" is wrong (RFC
    /// 2131 section 4.3.2): the binding holds another address, or `a` is no
    /// longer the client's to have (another client's lease, marked not
    /// available, held offered to another client, or outside the pool
    /// with the client's lease over). Never for an expired binding of a
    /// pool whose leases another mechanism owns: section 3.2, "a server
    /// that identifies a request for an expired binding that is owned by
    /// another server SHOULD NOT respond with a DHCPNAK".
    fn notion_wrong(&self, config: Config<'_>, pool: usize, key: &Key, row: usize, a: u32) -> bool {
        let b = self.row(row);
        if owned_elsewhere(config, &b, self.now_s()) {
            return false;
        }
        if b.address.to_bits() != a {
            return true;
        }
        let p = config.pools[pool];
        let held = active(&b, self.now_s());
        !((in_range(&p, a) | held) & self.available(pool, key, a))
    }

    /// Binding row `row` when it is a live lease of `a`.
    pub(super) fn live_binding(&self, row: Option<usize>, a: u32) -> Option<Binding> {
        match row {
            Some(j) => {
                let b = self.row(j);
                if active(&b, self.now_s()) & (b.address.to_bits() == a) {
                    Some(b)
                } else {
                    None
                }
            }
            None => None,
        }
    }

    /// The offer a SELECTING request answers (RFC 2131 section 3.1 step
    /// 4): the one the server holds of the requested address for `key` on
    /// `pool`. A retry can have a new identifier (section 4.1).
    fn answered(&self, pool: usize, key: &Key, kind: RequestKind) -> Option<Offer> {
        match kind {
            RequestKind::Selecting(_, a) => {
                let rows = self.offers.as_ref();
                match table::offer_row(rows, self.offers_len, pool, key, a) {
                    Some(j) => Some(rows[j]),
                    None => None,
                }
            }
            _ => None,
        }
    }

    /// Without a held offer, a selecting request can repeat a grant
    /// whose ACK was lost. Keep the binding's configuration. T1 and T2
    /// follow the remaining lease. Other request forms need no offer.
    fn retry_ok(
        &self,
        kind: RequestKind,
        row: Option<usize>,
        ctx: Context<'_>,
        recorded: &Params,
    ) -> bool {
        match kind {
            RequestKind::Selecting(_, a) => match self.live_binding(row, a) {
                Some(b) => {
                    !table::conflicts(&b.params, recorded, false)
                        && super::select::retry_parameters(ctx, recorded)
                }
                None => false,
            },
            _ => true,
        }
    }

    /// The lease an acknowledgement of `a` gives, and its end (RFC 2131
    /// sections 3.3 and 4.3.2: "A DHCP server MAY extend a client's lease
    /// only if it has local administrative authority to do so"). The
    /// client's live lease of `a` is kept to the second without authority
    /// for `a`, and for a SELECTING request that asks for no lease (section
    /// 4.3.1: "the client must explicitly request a specific lease to
    /// extend the expiration time on a previously assigned address"); else
    /// a SELECTING request takes the lease of the offer it answers, from
    /// now; else, without authority, `None`: the server leases nothing new
    /// of `a` on its own. Every other acknowledgement takes the policy's
    /// lease from now.
    fn ack_lease(
        &self,
        config: Config<'_>,
        request: &Request,
        row: Option<usize>,
        offer: Option<Offer>,
        a: u32,
    ) -> Option<(Duration, Option<u64>)> {
        let auth = authority(config, a);
        let kept = if !auth | keeps_expiry(request) {
            self.live_binding(row, a)
        } else {
            None
        };
        match kept {
            Some(b) => Some((remaining(self.now_s(), b.expires_s), b.expires_s)),
            None => self.new_lease(config, request, offer, auth),
        }
    }

    /// A lease from now: the lease of the offer a SELECTING request
    /// answers, else, with authority (`auth`), the policy's lease; `None`
    /// without either.
    fn new_lease(
        &self,
        config: Config<'_>,
        request: &Request,
        offer: Option<Offer>,
        auth: bool,
    ) -> Option<(Duration, Option<u64>)> {
        if let Some(o) = offer {
            let lease = lease_of(o.lease_s);
            return Some((lease, deadline_s(self.now_s(), lease)));
        }
        if !auth {
            return None;
        }
        let d = policy_duration(config, request.lease);
        Some((d, deadline_s(self.now_s(), d)))
    }

    /// The row a new binding of a client takes: its own, an unused one, or
    /// one whose lease is not live.
    pub(super) fn slot(&self, row: Option<usize>) -> Option<usize> {
        if let Some(j) = row {
            return Some(j);
        }
        if self.bindings_len < self.bindings.as_ref().len() {
            return Some(self.bindings_len);
        }
        inactive_row(self.bindings.as_ref(), self.bindings_len, self.now_s())
    }

    /// A DHCPACK of the requested address, its binding committed (RFC 2131
    /// section 3.1 step 4); `None` when `AckCommits` cannot be met. To a
    /// SELECTING request, a DHCPNAK when a configuration parameter of the
    /// DHCPACK would conflict with the offer the client answers (section
    /// 3.1 step 4: they "SHOULD NOT conflict").
    fn acknowledge(
        &mut self,
        config: Config<'_>,
        request: &Request,
        pool: usize,
        key: &Key,
        kind: RequestKind,
        out: &mut [u8],
    ) -> Option<Outcome> {
        let a = match request.request_address() {
            Some(a) => a,
            None => return None,
        };
        let row = self.binding_of(pool, key);
        if !self.grantable(config, pool, key, row, a) {
            return None;
        }
        let hardware = request.hardware();
        if !self.lease_within_quota(config, pool, key, row, &hardware) {
            return None;
        }
        let offer = self.answered(pool, key, kind);
        let (lease, expires_s) = match self.ack_lease(config, request, row, offer, a) {
            Some(l) => l,
            None => return None,
        };
        let slot = match self.slot(row) {
            Some(s) => s,
            None => return None,
        };
        let params = self.params_of(row);
        let ctx = Context {
            config,
            pool,
            key,
            request,
            joined: self.joined.as_ref(),
            binding: &params,
        };
        let (length, dest, recorded) = match acked(ctx, a, lease, out) {
            Some(r) => r,
            None => return None,
        };
        if let Some(o) = offer {
            let offered = lease_of(o.lease_s);
            let same_lease = dur_le(offered, lease) & dur_le(lease, offered);
            if table::conflicts(&o.params, &recorded, same_lease) {
                return Some(self.nak(config, request, pool, out));
            }
        } else if !self.retry_ok(kind, row, ctx, &recorded) {
            return None;
        }
        let binding = Binding {
            pool,
            key: *key,
            hardware,
            address: Ipv4Addr::from_bits(a),
            expires_s,
            state: LeaseState::Live,
            params: recorded,
        };
        self.commit(config, slot, binding);
        // The offer a SELECTING request answers stays held, so that a
        // retransmitted request gets the same DHCPACK.
        if let None = offer {
            self.forget_offer(config, key);
        }
        Some(Outcome::Commit {
            row: slot,
            length,
            dest,
        })
    }

    /// Writes `binding` into row `slot`.
    fn commit(&mut self, config: Config<'_>, slot: usize, binding: Binding) {
        if slot < self.bindings_len {
            self.unmark_live(config, slot);
            self.unmark_recorded(config, slot);
        }
        self.bindings.as_mut()[slot] = binding;
        if slot == self.bindings_len {
            self.bindings_len += 1;
        }
        self.mark_binding(config, &binding);
    }

    /// Whether a lease of `key` on `pool`, whose binding is row `row`,
    /// passes the quota of hardware address `hw`: always when the client
    /// holds a live lease already, else while other clients of `hw` hold
    /// fewer than the quota.
    fn lease_within_quota(
        &self,
        config: Config<'_>,
        pool: usize,
        key: &Key,
        row: Option<usize>,
        hw: &super::Hardware,
    ) -> bool {
        if let Some(j) = row {
            if active(&self.row(j), self.now_s()) {
                return true;
            }
        }
        self.leases_room(config, pool, key, hw)
    }

    /// A DHCPNAK (RFC 2131 Table 3): no address, no parameters, the message
    /// "NAK".
    fn nak(&self, config: Config<'_>, request: &Request, pool: usize, out: &mut [u8]) -> Outcome {
        let own = config.pools[pool].server_address;
        let mut draft = Draft::new();
        if !reply::controls(&mut draft, Answer::Nak, own) {
            return Outcome::Silent;
        }
        let joined = self.joined.as_ref();
        if !reply::closing(&mut draft, request, joined, Answer::Nak) {
            return Outcome::Silent;
        }
        let fixed = reply::fixed(config, request, Answer::Nak, 0);
        match reply::encode(
            config,
            request,
            joined,
            Answer::Nak,
            &fixed,
            &mut draft,
            out,
        ) {
            Some(length) => {
                let dest = reply::destination(config, request, Answer::Nak, 0, own);
                Outcome::Reply { length, dest }
            }
            None => Outcome::Silent,
        }
    }
}

/// The DHCPACK granting `a` for `lease`, encoded into `out`: its length,
/// destination, and the parameters it carries for the binding.
fn acked(
    ctx: Context<'_>,
    a: u32,
    lease: Duration,
    out: &mut [u8],
) -> Option<(usize, super::Dest, Params)> {
    super::receive::grant(ctx, Answer::Ack, a, lease, out)
}

/// Section 3.2's "expired binding that is owned by another server": a
/// lease the client did not give back, past its expiry, of an address
/// whose leases another mechanism owns (no authority, section 4.3.2).
fn owned_elsewhere(config: Config<'_>, b: &Binding, now_s: u64) -> bool {
    let state = b.state;
    let kept = matches!(state, LeaseState::Live);
    kept & !active(b, now_s) & !authority(config, b.address.to_bits())
}

/// Whether `request` is a SELECTING request that asks for no lease time
/// (option 51).
const fn keeps_expiry(request: &Request) -> bool {
    let chosen = request.server_id;
    if !matches!(chosen, Address::Valid(_)) {
        return false;
    }
    match request.lease {
        Some(_) => false,
        None => true,
    }
}
