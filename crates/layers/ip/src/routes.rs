//! Static CIDR routing tables with longest-prefix match and expiry (RFC 1812
//! section 5.2.4.3, RFC 4632 section 5.1), and IPv6/IPv4 source address
//! selection (RFC 6724 sections 2.2, 3.1, and 5).

use crate::{Cidr4, Cidr6, LINK_LOCAL_BROADCAST, mask4, mask6};

/// How many static routes of each family an interface holds by default
/// (`Limits::routes4`, `Limits::routes6`).
pub const ROUTES: usize = 8;

/// One static IPv4 route entry: `prefix`/`prefix_len` via `gateway`, active
/// while `now < expires_at`.
///
/// Set `expires_at` to `u64::MAX` for a permanent route.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Route4 {
    /// Network prefix (host bits ignored under `prefix_len`).
    pub prefix: u32,
    /// Prefix length in bits, at most 32.
    pub prefix_len: u8,
    /// Next-hop gateway IPv4 address (nonzero).
    pub gateway: u32,
    /// Expiry timestamp in milliseconds; ignored once `expires_at <= now`.
    pub expires_at: u64,
}

/// An empty IPv4 route place.
pub const NO_ROUTE4: Route4 = Route4 {
    prefix: 0,
    prefix_len: 0,
    gateway: 0,
    expires_at: 0,
};

/// One static IPv6 route entry: `prefix`/`prefix_len` via `gateway`, active
/// while `now < expires_at`.
///
/// Set `expires_at` to `u64::MAX` for a permanent route.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Route6 {
    /// Network prefix (host bits ignored under `prefix_len`).
    pub prefix: u128,
    /// Prefix length in bits, at most 128.
    pub prefix_len: u8,
    /// Next-hop gateway IPv6 address (nonzero).
    pub gateway: u128,
    /// Expiry timestamp in milliseconds; ignored once `expires_at <= now`.
    pub expires_at: u64,
}

/// An empty IPv6 route place.
pub const NO_ROUTE6: Route6 = Route6 {
    prefix: 0,
    prefix_len: 0,
    gateway: 0,
    expires_at: 0,
};

/// Whether `address` is a valid IPv4 unicast address.
///
/// Excludes 0/8, 127/8, multicast (224/4), class E / limited broadcast (240/4),
/// and the broadcast address of the link-local prefix.
#[must_use]
pub const fn is_unicast4(address: u32) -> bool {
    (address >> 24 != 0)
        & (address >> 24 != 127)
        & (address >> 28 < 14)
        & (address != LINK_LOCAL_BROADCAST)
}

/// Whether `address` is a valid IPv6 unicast address.
///
/// Excludes unspecified (`::`), loopback (`::1`), and multicast (`ff00::/8`).
#[must_use]
pub const fn is_unicast6(address: u128) -> bool {
    (address != 0) & (address != 1) & (address >> 120 != 0xff)
}

/// Longest-prefix match for IPv4 `destination` at time `now`.
///
/// Scans the first `len` entries of `table`, ignoring expired entries
/// (`expires_at <= now`), invalid prefix lengths (`> 32`), and zero gateways
/// (RFC 1812 section 5.2.4.3, RFC 4632 section 5.1). Of several default
/// routes it takes the one in use (`default4`).
#[must_use]
pub const fn lookup4(
    table: &[Route4],
    len: usize,
    from: usize,
    destination: u32,
    now: u64,
) -> Option<u32> {
    let limit = if len < table.len() { len } else { table.len() };
    let mut found = false;
    let mut best_len: u8 = 0;
    let mut best_gw: u32 = 0;
    let mut at = 0;
    while at < limit {
        let r = table[at];
        if (r.expires_at > now) & (r.prefix_len <= 32) & (r.gateway != 0) {
            let mask = mask4(r.prefix_len);
            if (r.prefix & mask) == (destination & mask) && (!found | (r.prefix_len > best_len)) {
                found = true;
                best_len = r.prefix_len;
                best_gw = r.gateway;
            }
        }
        at += 1;
    }
    if found & (best_len == 0) {
        return Some(table[default4(table, len, from, now)].gateway);
    }
    if found { Some(best_gw) } else { None }
}

/// Longest-prefix match for IPv6 `destination` at time `now`.
///
/// Scans the first `len` entries of `table`, ignoring expired entries
/// (`expires_at <= now`), invalid prefix lengths (`> 128`), and zero gateways
/// (RFC 4632 section 5.1). Of several default routes it takes the one in use
/// (`default6`).
#[must_use]
pub const fn lookup6(
    table: &[Route6],
    len: usize,
    from: usize,
    destination: u128,
    now: u64,
) -> Option<u128> {
    let limit = if len < table.len() { len } else { table.len() };
    let mut found = false;
    let mut best_len: u8 = 0;
    let mut best_gw: u128 = 0;
    let mut at = 0;
    while at < limit {
        let r = table[at];
        if (r.expires_at > now) & (r.prefix_len <= 128) & (r.gateway != 0) {
            let mask = mask6(r.prefix_len);
            if (r.prefix & mask) == (destination & mask) && (!found | (r.prefix_len > best_len)) {
                found = true;
                best_len = r.prefix_len;
                best_gw = r.gateway;
            }
        }
        at += 1;
    }
    if found & (best_len == 0) {
        return Some(table[default6(table, len, from, now)].gateway);
    }
    if found { Some(best_gw) } else { None }
}

/// The place of the default route in use at `now` among the first `len`
/// entries of `table`: that of the first unexpired one from the place `from`
/// on, else of the first unexpired one; `len` if there is none.
#[must_use]
pub const fn default4(table: &[Route4], len: usize, from: usize, now: u64) -> usize {
    let limit = if len < table.len() { len } else { table.len() };
    let mut used = limit;
    let mut at = 0;
    while at < limit {
        let r = table[at];
        if (r.expires_at > now)
            & (r.prefix_len == 0)
            & (r.gateway != 0)
            & ((used == limit) | ((used < from) & (at >= from)))
        {
            used = at;
        }
        at += 1;
    }
    used
}

/// Where the choice of a default route begins once `router` did not answer:
/// behind the default route in use if it goes through `router`, else at
/// `from` as before.
#[must_use]
pub const fn pass_default4(
    table: &[Route4],
    len: usize,
    from: usize,
    router: u32,
    now: u64,
) -> usize {
    let used = default4(table, len, from, now);
    if used < len && used < table.len() && table[used].gateway == router {
        return used + 1;
    }
    from
}

/// The place of the default route in use at `now` among the first `len`
/// entries of `table`: that of the first unexpired one from the place `from`
/// on, else of the first unexpired one; `len` if there is none.
#[must_use]
pub const fn default6(table: &[Route6], len: usize, from: usize, now: u64) -> usize {
    let limit = if len < table.len() { len } else { table.len() };
    let mut used = limit;
    let mut at = 0;
    while at < limit {
        let r = table[at];
        if (r.expires_at > now)
            & (r.prefix_len == 0)
            & (r.gateway != 0)
            & ((used == limit) | ((used < from) & (at >= from)))
        {
            used = at;
        }
        at += 1;
    }
    used
}

/// Where the choice of a default route begins once `router` did not answer:
/// behind the default route in use if it goes through `router`, else at
/// `from` as before.
#[must_use]
pub const fn pass_default6(
    table: &[Route6],
    len: usize,
    from: usize,
    router: u128,
    now: u64,
) -> usize {
    let used = default6(table, len, from, now);
    if used < len && used < table.len() && table[used].gateway == router {
        return used + 1;
    }
    from
}

/// Earliest expiry timestamp strictly after `now` among the first `len` IPv4
/// routes, or `u64::MAX` if none expires after `now`.
#[must_use]
pub const fn earliest_expiry4(table: &[Route4], len: usize, now: u64) -> u64 {
    let limit = if len < table.len() { len } else { table.len() };
    let mut earliest = u64::MAX;
    let mut at = 0;
    while at < limit {
        let exp = table[at].expires_at;
        if (exp > now) & (exp < earliest) {
            earliest = exp;
        }
        at += 1;
    }
    earliest
}

/// Earliest expiry timestamp strictly after `now` among the first `len` IPv6
/// routes, or `u64::MAX` if none expires after `now`.
#[must_use]
pub const fn earliest_expiry6(table: &[Route6], len: usize, now: u64) -> u64 {
    let limit = if len < table.len() { len } else { table.len() };
    let mut earliest = u64::MAX;
    let mut at = 0;
    while at < limit {
        let exp = table[at].expires_at;
        if (exp > now) & (exp < earliest) {
            earliest = exp;
        }
        at += 1;
    }
    earliest
}

/// The scope of an IPv6 address on the 4-bit multicast scope scale (RFC 6724
/// section 3.1, RFC 4291 section 2.7).
///
/// Multicast (`ff00::/8`) uses its 4-bit `scop` field; loopback (`::1`) and
/// link-local unicast (`fe80::/10`) map to 0x2; site-local unicast
/// (`fec0::/10`) maps to 0x5; all other unicast (global and ULA) map to 0xe.
#[must_use]
pub const fn scope6(address: u128) -> u8 {
    if address >> 120 == 0xff {
        return ((address >> 112) as u8) & 0x0f;
    }
    if (address == 1) | (address >> 118 == 0x3fa) {
        return 0x02;
    }
    if address >> 118 == 0x3fb {
        return 0x05;
    }
    0x0e
}

/// The label of an IPv6 address in the default policy table of RFC 6724
/// section 2.1. The entry with the longest prefix counts, so they stand here
/// longest first.
#[must_use]
pub const fn label6(address: u128) -> u8 {
    if address == 1 {
        return 0;
    }
    if address >> 32 == 0xffff {
        return 4;
    }
    if address >> 32 == 0 {
        return 3;
    }
    if address >> 96 == 0x2001_0000 {
        return 5;
    }
    if address >> 112 == 0x2002 {
        return 2;
    }
    if address >> 112 == 0x3ffe {
        return 12;
    }
    if address >> 118 == 0x3fb {
        return 11;
    }
    if address >> 121 == 0x7e {
        return 13;
    }
    1
}

/// The length of the longest leftmost prefix that `source` and `destination`
/// share, capped at `prefix_len` (RFC 6724 section 2.2).
#[must_use]
pub const fn common_prefix_len6(source: u128, prefix_len: u8, destination: u128) -> u8 {
    let limit = if prefix_len > 128 { 128 } else { prefix_len };
    let diff = source ^ destination;
    let mut n: u8 = 0;
    while n < limit {
        if (diff >> (127 - n)) & 1 != 0 {
            return n;
        }
        n += 1;
    }
    limit
}

/// Whether candidate IPv6 source `sa` is strictly preferred over candidate
/// `sb` for `destination` under RFC 6724 section 5 (Rules 1, 2, 6, and 8),
/// neither of them deprecated.
#[must_use]
pub const fn prefer6(sa: Cidr6, sb: Cidr6, destination: u128) -> bool {
    prefer6_avoiding(sa, false, sb, false, destination)
}

/// Whether candidate IPv6 source `sa` is strictly preferred over candidate
/// `sb` for `destination` under RFC 6724 section 5 (Rules 1, 2, 3, 6, and 8).
///
/// `deprecated_a` and `deprecated_b`: whether the link reported `sa` and
/// `sb` deprecated (RFC 4862 section 5.5.4).
#[must_use]
pub const fn prefer6_avoiding(
    sa: Cidr6,
    deprecated_a: bool,
    sb: Cidr6,
    deprecated_b: bool,
    destination: u128,
) -> bool {
    // Rule 1: Prefer same address.
    if sa.address == destination {
        return sb.address != destination;
    }
    if sb.address == destination {
        return false;
    }
    // Rule 2: Prefer appropriate scope.
    let scope_a = scope6(sa.address);
    let scope_b = scope6(sb.address);
    let scope_d = scope6(destination);
    if scope_a < scope_b {
        return scope_a >= scope_d;
    }
    if scope_b < scope_a {
        return scope_b < scope_d;
    }
    // Rule 3: Avoid deprecated addresses.
    if deprecated_a != deprecated_b {
        return deprecated_b;
    }
    // Rule 6: Prefer matching label.
    let label_d = label6(destination);
    let matches_a = label6(sa.address) == label_d;
    if matches_a != (label6(sb.address) == label_d) {
        return matches_a;
    }
    // Rule 8: Use longest matching prefix.
    let cpl_a = common_prefix_len6(sa.address, sa.prefix, destination);
    let cpl_b = common_prefix_len6(sb.address, sb.prefix, destination);
    cpl_a > cpl_b
}

/// Selects the best IPv6 source address for `destination` under RFC 6724
/// section 5 (Rules 1, 2, 6, and 8), none of `addresses` deprecated.
#[must_use]
pub const fn select_source6(addresses: &[Cidr6], len: usize, destination: u128) -> Option<u128> {
    select_source6_avoiding(addresses, len, &[], destination)
}

/// Selects the best IPv6 source address for `destination` under RFC 6724
/// section 5 (Rules 1, 2, 3, 6, and 8).
///
/// The addresses in `deprecated` are deprecated (RFC 4862 section 5.5.4);
/// zero fills its unused places, as `::` is never a candidate. Scans the first `len` entries of `addresses`, filtering out unspecified
/// (`::`) and multicast (`ff00::/8`) candidates (RFC 6724 section 4).
#[must_use]
pub const fn select_source6_avoiding(
    addresses: &[Cidr6],
    len: usize,
    deprecated: &[u128],
    destination: u128,
) -> Option<u128> {
    let limit = if len < addresses.len() {
        len
    } else {
        addresses.len()
    };
    let mut found = false;
    let mut best = Cidr6 {
        address: 0,
        prefix: 0,
    };
    let mut best_deprecated = false;
    let mut at = 0;
    while at < limit {
        let cand = addresses[at];
        let valid = (cand.address != 0) & (cand.address >> 120 != 0xff);
        if valid {
            let cand_deprecated = listed6(deprecated, cand.address);
            if !found {
                found = true;
                best = cand;
                best_deprecated = cand_deprecated;
            } else if prefer6_avoiding(cand, cand_deprecated, best, best_deprecated, destination) {
                best = cand;
                best_deprecated = cand_deprecated;
            }
        }
        at += 1;
    }
    if found { Some(best.address) } else { None }
}

/// Whether `address` is one of `list`.
const fn listed6(list: &[u128], address: u128) -> bool {
    let mut at = 0;
    while at < list.len() {
        if list[at] == address {
            return true;
        }
        at += 1;
    }
    false
}

/// Selects the best IPv4 source address for `destination` on a multi-homed
/// host.
///
/// Prefers an exact match, then the longest matching connected prefix, then
/// the first valid unicast interface address.
#[must_use]
#[inline]
pub const fn select_source4(addresses: &[Cidr4], len: usize, destination: u32) -> Option<u32> {
    let limit = if len < addresses.len() {
        len
    } else {
        addresses.len()
    };
    let mut first_valid = false;
    let mut first_addr: u32 = 0;
    let mut matched = false;
    let mut best_prefix: u8 = 0;
    let mut best_addr: u32 = 0;
    let mut at = 0;
    while at < limit {
        let cand = addresses[at];
        if is_unicast4(cand.address) {
            if !first_valid {
                first_valid = true;
                first_addr = cand.address;
            }
            if cand.address == destination {
                return Some(cand.address);
            }
            if cand.prefix <= 32 {
                let mask = mask4(cand.prefix);
                if (cand.address & mask) == (destination & mask)
                    && (!matched | (cand.prefix > best_prefix))
                {
                    matched = true;
                    best_prefix = cand.prefix;
                    best_addr = cand.address;
                }
            }
        }
        at += 1;
    }
    if matched {
        Some(best_addr)
    } else if first_valid {
        Some(first_addr)
    } else {
        None
    }
}
