//! The server's tables: the bindings (`ServerDb.binding`), the held offers
//! (`ServerDb.offered`) and the declined addresses (`ServerDb.unavailable`
//! and `declinedAt`). Each is the first `len` rows of its arena. A client
//! (a pool and a key) has at most one binding and at most one held offer,
//! and an address at most one held offer and one declined row.

use core::net::Ipv4Addr;

use super::builder::{BindingError, BuildError, DeclinedError};
use super::config::{
    Config, KeyKind, KeySpan, PoolRow, leased, octets, on_pool, vendor_value_sound,
};
use super::select::timer_code;
use super::{
    Binding, Declined, KEY_BYTES_MAX, Key, LeaseState, Offer, PARAM_BYTES_MAX, PARAMS_MAX, Params,
    Stored,
};
use fictionet_proto_dhcp::dhcp;

/// Whether `a` and `b` hold the same octets.
pub(super) fn same_octets(a: &[u8], b: &[u8]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut i = 0;
    while i < a.len() {
        if a[i] != b[i] {
            return false;
        }
        i += 1;
    }
    true
}

/// Whether two identities are of one kind.
const fn same_kind(a: KeyKind, b: KeyKind) -> bool {
    match a {
        KeyKind::ClientId => matches!(b, KeyKind::ClientId),
        KeyKind::Hardware => matches!(b, KeyKind::Hardware),
    }
}

/// `ClientKey` equality: the same kind of identity with the same octets,
/// and for a hardware key the same 'htype'.
pub(super) fn same_key(a: &Key, b: &Key) -> bool {
    let ka = a.kind;
    if !same_kind(ka, b.kind) {
        return false;
    }
    if matches!(ka, KeyKind::Hardware) & (a.htype != b.htype) {
        return false;
    }
    if a.length != b.length {
        return false;
    }
    same_octets(&a.octets[..a.length], &b.octets[..b.length])
}

/// Whether the configured identity `span` is `key`.
pub(super) fn span_is_key(arena: &[u8], span: &KeySpan, key: &Key) -> bool {
    let ks = span.kind;
    if !same_kind(ks, key.kind) {
        return false;
    }
    if matches!(ks, KeyKind::Hardware) & (span.htype != key.htype) {
        return false;
    }
    same_octets(octets(arena, span.octets), &key.octets[..key.length])
}

/// Whether row `b` is the binding of `key` on pool `pool`.
fn is_client(b: &Binding, pool: usize, key: &Key) -> bool {
    if b.pool != pool {
        return false;
    }
    same_key(&b.key, key)
}

/// `ServerDb.binding`: the row of the binding of `key` on `pool`.
pub(super) fn binding_for(rows: &[Binding], len: usize, pool: usize, key: &Key) -> Option<usize> {
    let mut i = 0;
    while i < len {
        if is_client(&rows[i], pool, key) {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// `ServerDb.active`: the lease is live and its expiry has not come.
pub(super) const fn active(b: &Binding, now_s: u64) -> bool {
    let state = b.state;
    match state {
        LeaseState::Released => false,
        LeaseState::Live => match b.expires_s {
            None => true,
            Some(t) => now_s < t,
        },
    }
}

/// Whether row `b` is a live lease of `address` to a client other than
/// `key` on `pool`.
fn bound_to_other(b: &Binding, pool: usize, key: &Key, address: u32, now_s: u64) -> bool {
    if !active(b, now_s) {
        return false;
    }
    if b.address.to_bits() != address {
        return false;
    }
    !is_client(b, pool, key)
}

/// The negation of `mayGive`'s binding test: some other client holds a
/// live lease of `address`.
pub(super) fn bound_elsewhere(
    rows: &[Binding],
    len: usize,
    pool: usize,
    key: &Key,
    address: u32,
    now_s: u64,
) -> bool {
    let mut i = 0;
    while i < len {
        if bound_to_other(&rows[i], pool, key, address, now_s) {
            return true;
        }
        i += 1;
    }
    false
}

/// The first row whose lease is not live: one a new binding may take
/// (RFC 2131 section 4.3.4 lets the server drop a closed record).
pub(super) fn inactive_row(rows: &[Binding], len: usize, now_s: u64) -> Option<usize> {
    let mut i = 0;
    while i < len {
        if !active(&rows[i], now_s) {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// `ServerDb.unavailable`: the row of declined `address`.
pub(super) fn declined_row(rows: &[Declined], len: usize, address: u32) -> Option<usize> {
    let mut i = 0;
    while i < len {
        if rows[i].address.to_bits() == address {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// Whether row `o` holds `address` for a client other than `key` on
/// `pool` at `now_ms`.
fn held_for_other(o: &Offer, now_ms: u64, pool: usize, key: &Key, address: u32) -> bool {
    if now_ms >= o.held_until_ms {
        return false;
    }
    if o.address.to_bits() != address {
        return false;
    }
    if o.pool != pool {
        return true;
    }
    !same_key(&o.key, key)
}

/// Whether `address` is held for another client's offer.
pub(super) fn offered_elsewhere(
    rows: &[Offer],
    len: usize,
    now_ms: u64,
    pool: usize,
    key: &Key,
    address: u32,
) -> bool {
    let mut i = 0;
    while i < len {
        if held_for_other(&rows[i], now_ms, pool, key, address) {
            return true;
        }
        i += 1;
    }
    false
}

/// `ServerDb.offered`: the row of the first offer of `address`.
pub(super) fn offer_of(rows: &[Offer], len: usize, address: u32) -> Option<usize> {
    let mut i = 0;
    while i < len {
        if rows[i].address.to_bits() == address {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// Whether offer row `o` is for `key` on `pool`, or of `address`.
pub(super) fn replaced(o: &Offer, pool: usize, key: &Key, address: u32) -> bool {
    if o.address.to_bits() == address {
        return true;
    }
    if o.pool != pool {
        return false;
    }
    same_key(&o.key, key)
}

/// Removes the offers of `key` on `pool` and of `address`, keeping the
/// order of the others; the new count.
pub(super) fn drop_client_offers(
    rows: &mut [Offer],
    len: usize,
    pool: usize,
    key: &Key,
    address: u32,
) -> usize {
    let mut kept = 0;
    let mut i = 0;
    while i < len {
        let o = rows[i];
        if !replaced(&o, pool, key, address) {
            rows[kept] = o;
            kept += 1;
        }
        i += 1;
    }
    kept
}

/// Removes the offers of `key` on every pool, keeping the order of the
/// others; the new count.
pub(super) fn drop_key_offers(rows: &mut [Offer], len: usize, key: &Key) -> usize {
    let mut kept = 0;
    let mut i = 0;
    while i < len {
        let o = rows[i];
        if !same_key(&o.key, key) {
            rows[kept] = o;
            kept += 1;
        }
        i += 1;
    }
    kept
}

/// Holds `offer`: the client's earlier offer and any other offer of the
/// address go, and the new one is kept. The new count; `None` when there
/// is no room, which happens only when no row went, so nothing changed.
pub(super) fn hold(rows: &mut [Offer], len: usize, offer: Offer) -> Option<usize> {
    let kept = drop_client_offers(rows, len, offer.pool, &offer.key, offer.address.to_bits());
    if kept < rows.len() {
        rows[kept] = offer;
        Some(kept + 1)
    } else {
        None
    }
}

/// Whether row `o` is the offer of `address` to `key` on `pool`.
fn is_offer(o: &Offer, pool: usize, key: &Key, address: u32) -> bool {
    if o.pool != pool {
        return false;
    }
    if o.address.to_bits() != address {
        return false;
    }
    same_key(&o.key, key)
}

/// The row of the offer of `address` to `key` on `pool`.
pub(super) fn offer_row(
    rows: &[Offer],
    len: usize,
    pool: usize,
    key: &Key,
    address: u32,
) -> Option<usize> {
    let mut i = 0;
    while i < len {
        if is_offer(&rows[i], pool, key, address) {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// Whether the entry `e` of `a` gives its code a value other than the one
/// `b` gives it. T1 and T2 count from the moment of a reply (RFC 2131
/// section 4.4.5), so those of two leases (not `same_lease`) do not conflict.
fn entry_conflicts(a: &Params, e: Stored, b: &Params, same_lease: bool) -> bool {
    if timer_code(e.code) & !same_lease {
        return false;
    }
    match param_of(b, e.code) {
        Some((start, length)) => {
            let from = e.start as usize;
            let mine = &a.octets[from..from + e.length as usize];
            !same_octets(mine, &b.octets[start..start + length])
        }
        None => false,
    }
}

/// Whether `a` and `b` give some code two values (RFC 2131 section 3.1
/// step 4: the parameters of a DHCPACK "SHOULD NOT conflict with those in
/// the earlier DHCPOFFER"). `same_lease`: the two give one lease time.
pub(super) fn conflicts(a: &Params, b: &Params, same_lease: bool) -> bool {
    let mut i = 0;
    while i < a.count {
        if entry_conflicts(a, a.entries[i], b, same_lease) {
            return true;
        }
        i += 1;
    }
    false
}

/// Lets go of the offers whose hold has ended at `now_ms`; the new count.
pub(super) fn drop_offers(rows: &mut [Offer], len: usize, now_ms: u64) -> usize {
    let mut kept = 0;
    let mut i = 0;
    while i < len {
        let o = rows[i];
        if now_ms < o.held_until_ms {
            rows[kept] = o;
            kept += 1;
        }
        i += 1;
    }
    kept
}

/// Whether row `d`'s probation is over at `now_s`.
pub(super) const fn probation_over(d: &Declined, now_s: u64, probation: Option<u64>) -> bool {
    match probation {
        None => false,
        Some(p) => (d.at_s <= now_s) & (now_s - d.at_s >= p),
    }
}

/// Lets go of the declined addresses whose probation is over; the new
/// count.
pub(super) fn drop_declined(
    rows: &mut [Declined],
    len: usize,
    now_s: u64,
    probation: Option<u64>,
) -> usize {
    let mut kept = 0;
    let mut i = 0;
    while i < len {
        let d = rows[i];
        if !probation_over(&d, now_s, probation) {
            rows[kept] = d;
            kept += 1;
        }
        i += 1;
    }
    kept
}

/// Marks `address` not available at `now_s` (RFC 2131 section 4.3.3); the
/// new count, `None` when the table is full.
pub(super) fn mark_declined(
    rows: &mut [Declined],
    len: usize,
    address: u32,
    now_s: u64,
) -> Option<usize> {
    match declined_row(rows, len, address) {
        Some(i) => {
            rows[i].at_s = now_s;
            Some(len)
        }
        None => {
            if len < rows.len() {
                rows[len] = Declined {
                    address: Ipv4Addr::from_bits(address),
                    at_s: now_s,
                };
                Some(len + 1)
            } else {
                None
            }
        }
    }
}

/// How many of the first `len` declined rows hold an address no pool
/// leases.
pub(super) fn outside_rows(rows: &[Declined], len: usize, pools: &[PoolRow]) -> usize {
    let mut count = 0;
    let mut i = 0;
    while i < len {
        if !leased(pools, rows[i].address.to_bits()) {
            count += 1;
        }
        i += 1;
    }
    count
}

/// The stored value of `code` in `params`: its start and length.
pub(super) fn param_of(params: &Params, code: u8) -> Option<(usize, usize)> {
    let mut i = 0;
    while i < params.count {
        let e = params.entries[i];
        if e.code == code {
            return Some((e.start as usize, e.length as usize));
        }
        i += 1;
    }
    None
}

/// Whether stored parameters are ones a DHCPACK carries: entries in the
/// octets, configuration codes, values that meet RFC 2132.
fn params_sound(params: &Params) -> bool {
    if params.count > PARAMS_MAX {
        return false;
    }
    let mut i = 0;
    while i < params.count {
        let e = params.entries[i];
        let start = e.start as usize;
        let end = start + e.length as usize;
        if end > PARAM_BYTES_MAX {
            return false;
        }
        if !super::select::config_param(e.code) {
            return false;
        }
        if !dhcp::option_valid(e.code, &params.octets[start..end]) {
            return false;
        }
        i += 1;
    }
    true
}

/// 2^32 seconds: a lease's seconds left fit the 32-bit lease time field
/// below it (RFC 2132 section 9.2), less one for infinity.
const REMAINING_S: u64 = 0xffff_ffff;

/// Whether a restored binding is by itself one this server writes.
fn binding_sound(config: Config<'_>, b: &Binding, now_s: u64) -> Result<(), BindingError> {
    if b.pool >= config.pools.len() {
        return Err(BindingError::Pool);
    }
    if b.key.length > KEY_BYTES_MAX {
        return Err(BindingError::Key);
    }
    let kind = b.key.kind;
    if matches!(kind, KeyKind::Hardware) & (b.key.length > 16) {
        return Err(BindingError::Key);
    }
    if b.hardware.length > 16 {
        return Err(BindingError::Hardware);
    }
    if !on_pool(&config.pools[b.pool], b.address.to_bits()) {
        return Err(BindingError::Address);
    }
    if let Some(t) = b.expires_s {
        if t > now_s {
            if t - now_s >= REMAINING_S {
                return Err(BindingError::Expiry);
            }
        }
    }
    if !stored_sound(config.rules.several_vendor_items, &b.params) {
        return Err(BindingError::Parameters);
    }
    Ok(())
}

/// Whether restored parameters are ones a DHCPACK of this configuration
/// carries: [`params_sound`], and option 43 values that meet RFC 2132
/// section 8.4 when there are `several` items in one.
fn stored_sound(several: bool, params: &Params) -> bool {
    if !params_sound(params) {
        return false;
    }
    params_vendor(several, params)
}

/// Whether every stored option 43 value meets RFC 2132 section 8.4, in
/// parameters [`params_sound`] accepted.
fn params_vendor(several: bool, params: &Params) -> bool {
    let mut i = 0;
    while i < params.count {
        let e = params.entries[i];
        let start = e.start as usize;
        let end = start + e.length as usize;
        if !vendor_value_sound(several, e.code, &params.octets[start..end]) {
            return false;
        }
        i += 1;
    }
    true
}

/// The first row before `i` that is a live lease of row `i`'s address when
/// row `i` is one (RFC 2131 section 1.6: "Guarantee that any specific
/// network address will not be in use by more than one DHCP client at a
/// time").
fn other_holder(rows: &[Binding], i: usize, now_s: u64) -> Option<usize> {
    let b = &rows[i];
    if !active(b, now_s) {
        return None;
    }
    let mut j = 0;
    while j < i {
        if active(&rows[j], now_s) & (rows[j].address == b.address) {
            return Some(j);
        }
        j += 1;
    }
    None
}

/// Whether the rows are bindings this server writes: at most
/// one per client, and at most one live lease per address.
pub(super) fn bindings_sound(
    config: Config<'_>,
    rows: &[Binding],
    now_s: u64,
) -> Result<(), BuildError> {
    let mut i = 0;
    while i < rows.len() {
        if let Err(error) = restored_sound(config, rows, i, now_s) {
            return Err(BuildError::Binding { row: i, error });
        }
        i += 1;
    }
    Ok(())
}

/// Whether row `i` is a binding this server writes after those before it.
fn restored_sound(
    config: Config<'_>,
    rows: &[Binding],
    i: usize,
    now_s: u64,
) -> Result<(), BindingError> {
    let b = &rows[i];
    binding_sound(config, b, now_s)?;
    if let Some(row) = binding_for(rows, i, b.pool, &b.key) {
        return Err(BindingError::SameClient { row });
    }
    match other_holder(rows, i, now_s) {
        Some(row) => Err(BindingError::SameAddress { row }),
        None => Ok(()),
    }
}

/// Whether the rows are declined addresses, each once, none
/// declined in the future.
pub(super) fn declined_sound(rows: &[Declined], now_s: u64) -> Result<(), BuildError> {
    let mut row = 0;
    while row < rows.len() {
        let d = rows[row];
        if d.at_s > now_s {
            let error = DeclinedError::Future;
            return Err(BuildError::Declined { row, error });
        }
        if let Some(same) = declined_row(rows, row, d.address.to_bits()) {
            let error = DeclinedError::SameAddress { row: same };
            return Err(BuildError::Declined { row, error });
        }
        row += 1;
    }
    Ok(())
}
