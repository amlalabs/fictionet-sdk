//! The quota of one normalized client hardware address ('chaddr', RFC 2131
//! section 2): held offers for at most
//! [`Builder::clients_per_hardware`](super::Builder::clients_per_hardware)
//! clients, and live leases for at most as many.
//!
//! Hardware addresses are compared by their 16-octet normalized 'chaddr'
//! value (octets at or past 'hlen' treated as zero, ignoring 'htype' and
//! 'hlen'), so varying 'htype' or padding 'hlen' on the same 'chaddr' cannot
//! escape the quota, and requests with 'hlen' 0 share the all-zero bucket
//! rather than being unlimited. On links where every client sends 'hlen' 0
//! (such as RFC 4390 InfiniBand), raise
//! [`Builder::clients_per_hardware`](super::Builder::clients_per_hardware) to
//! suit the pool. Because [`Server::receive`](super::Server::receive) reads
//! UDP payloads without a link-layer source address, arbitrary forged
//! 'chaddr' floods remain the link layer's or caller's responsibility (such
//! as switch DHCP snooping), while total server memory and work stay bounded
//! by the caller's [`Limits`](super::Limits).

use super::config::Config;
use super::table::{active, same_key};
use super::{Binding, Hardware, Key, Memory, Offer, State};

/// Whether two hardware addresses share a quota bucket: identical 16-octet
/// normalized 'chaddr' octets, treating indices at or past `length` as zero
/// and ignoring `htype` and `length`.
fn same_hardware(a: &Hardware, b: &Hardware) -> bool {
    let mut i = 0;
    while i < 16 {
        let ao = if i < a.length as usize {
            a.octets[i]
        } else {
            0
        };
        let bo = if i < b.length as usize {
            b.octets[i]
        } else {
            0
        };
        if ao != bo {
            return false;
        }
        i += 1;
    }
    true
}

/// Whether offer `o` is held at `now_ms` for a client other than `key`
/// on `pool` with hardware address `hw`.
fn other_offer(o: &Offer, now_ms: u64, pool: usize, key: &Key, hw: &Hardware) -> bool {
    if now_ms >= o.held_until_ms {
        return false;
    }
    if !same_hardware(&o.hardware, hw) {
        return false;
    }
    if o.pool != pool {
        return true;
    }
    !same_key(&o.key, key)
}

/// Whether binding `b` is a live lease at `now_s` of a client other than
/// `key` on `pool` with hardware address `hw`.
fn other_lease(b: &Binding, now_s: u64, pool: usize, key: &Key, hw: &Hardware) -> bool {
    if !active(b, now_s) {
        return false;
    }
    if !same_hardware(&b.hardware, hw) {
        return false;
    }
    if b.pool != pool {
        return true;
    }
    !same_key(&b.key, key)
}

/// How many of the first `len` offers are held at `now_ms` for clients
/// other than `key` on `pool` with hardware address `hw`.
fn other_offers(
    rows: &[Offer],
    len: usize,
    now_ms: u64,
    pool: usize,
    key: &Key,
    hw: &Hardware,
) -> usize {
    let mut count = 0;
    let mut i = 0;
    while i < len {
        if other_offer(&rows[i], now_ms, pool, key, hw) {
            count += 1;
        }
        i += 1;
    }
    count
}

/// How many of the first `len` bindings are live leases at `now_s` of
/// clients other than `key` on `pool` with hardware address `hw`.
fn other_leases(
    rows: &[Binding],
    len: usize,
    now_s: u64,
    pool: usize,
    key: &Key,
    hw: &Hardware,
) -> usize {
    let mut count = 0;
    let mut i = 0;
    while i < len {
        if other_lease(&rows[i], now_s, pool, key, hw) {
            count += 1;
        }
        i += 1;
    }
    count
}

impl<M: Memory> State<M> {
    /// Whether a new offer to `key` on `pool` would pass the quota of
    /// `hw`: other clients in `hw`'s normalized hardware bucket hold fewer
    /// offers than it allows.
    pub(super) fn offers_room(
        &self,
        config: Config<'_>,
        pool: usize,
        key: &Key,
        hw: &Hardware,
    ) -> bool {
        let rows = self.offers.as_ref();
        let count = other_offers(rows, self.offers_len, self.now_ms, pool, key, hw);
        count < config.rules.clients_per_hardware
    }

    /// Whether a new lease of `key` on `pool` would pass the quota of
    /// `hw`: other clients in `hw`'s normalized hardware bucket hold fewer
    /// live leases than it allows.
    pub(super) fn leases_room(
        &self,
        config: Config<'_>,
        pool: usize,
        key: &Key,
        hw: &Hardware,
    ) -> bool {
        let rows = self.bindings.as_ref();
        let count = other_leases(rows, self.bindings_len, self.now_s(), pool, key, hw);
        count < config.rules.clients_per_hardware
    }
}
