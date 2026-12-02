//! The quota of one client hardware address ('htype' and 'chaddr', RFC
//! 2131 section 2): held offers for at most
//! [`Config::hardware_clients_max`](super::Config::hardware_clients_max)
//! clients, and live leases for at most as many. A message with no
//! hardware address ('hlen' 0, as on links whose clients are told apart
//! by their client identifier alone) is never held back.

use super::table::{active, same_key};
use super::{Binding, Hardware, Key, Memory, Offer, Server};

/// Whether two hardware addresses are one: the same 'htype' and octets.
fn same_hardware(a: &Hardware, b: &Hardware) -> bool {
    if a.htype != b.htype {
        return false;
    }
    if a.length != b.length {
        return false;
    }
    let mut i = 0;
    while i < a.length as usize {
        if a.octets[i] != b.octets[i] {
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

impl<M: Memory> Server<'_, M> {
    /// Whether a new offer to `key` on `pool` would pass the quota of
    /// `hw`: other clients of `hw` hold fewer offers than it allows.
    pub(super) fn offers_room(&self, pool: usize, key: &Key, hw: &Hardware) -> bool {
        if hw.length == 0 {
            return true;
        }
        let rows = self.arenas.offers.as_ref();
        let count = other_offers(rows, self.offers_len, self.now_ms, pool, key, hw);
        count < self.config.hardware_clients_max
    }

    /// Whether a new lease of `key` on `pool` would pass the quota of
    /// `hw`: other clients of `hw` hold fewer live leases than it allows.
    pub(super) fn leases_room(&self, pool: usize, key: &Key, hw: &Hardware) -> bool {
        if hw.length == 0 {
            return true;
        }
        let rows = self.arenas.bindings.as_ref();
        let count = other_leases(rows, self.bindings_len, self.now_s(), pool, key, hw);
        count < self.config.hardware_clients_max
    }
}
