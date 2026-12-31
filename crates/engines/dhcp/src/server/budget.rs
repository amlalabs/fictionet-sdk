//! What a configuration lets a reply carry, tested once by
//! [`Builder::build_in`](super::Builder::build_in).
//!
//! A reply holds at most one value per option code. For every code the
//! longest value any rule can select is known from the configuration: the
//! longest configured value of the code, or its Host Requirements default.
//! The worst case of a reply is then its fixed part, the control options,
//! the longest client identifier the server keeps, and the longest value
//! of every code. When that fits the 548 octets of a DHCP message in a
//! 576-octet datagram (RFC 2131 section 2), every reply the server builds
//! from the configuration alone (every DHCPACK to a DHCPINFORM, RFC 2131
//! section 3.4) carries every parameter the rules select: the maximum
//! RFC 2131 section 4.3.1 asks for.
//!
//! The one rule between two options of a message, a broadcast address
//! (option 28) legal for the subnet mask (option 1) in the same message
//! (RFC 2132 section 5.3), is tested on every pair the configuration can
//! put together on one pool.

use super::builder::BuildError;
use super::config::{Config, Span, octets};
use crate::{broadcast_address, host_requirement_bytes};

/// The octets of a reply the server sends in a 576-octet datagram (RFC 2131
/// section 2: 576 less 20 octets of IP header and 8 of UDP header).
pub const REPLY_BYTES_MAX: usize = 548;

/// The fixed fields, the magic cookie (236 + 4), and the control options a
/// reply may carry besides the client identifier: message type (3), server
/// identifier (6), lease time, T1 and T2 (6 each), message "NAK" (5), end
/// (1).
const CONTROL_BYTES: usize = 240 + 3 + 6 + 6 + 6 + 6 + 5 + 1;

/// The longer of `a` and `b`.
const fn longer(a: usize, b: usize) -> usize {
    if a > b { a } else { b }
}

/// The longest explicit default of `code`, `0` when there is none, as
/// one more than its length.
fn explicit_longest(config: Config<'_>, code: u8) -> usize {
    let mut best = 0;
    let mut i = 0;
    while i < config.explicit.len() {
        let p = config.explicit[i];
        if p.code == code {
            best = longer(best, p.value.length + 1);
        }
        i += 1;
    }
    best
}

/// The longest client parameter of `code`, as one more than its length.
fn clients_longest(config: Config<'_>, code: u8) -> usize {
    let mut best = 0;
    let mut i = 0;
    while i < config.clients.len() {
        let p = config.clients[i];
        if p.code == code {
            best = longer(best, p.value.length + 1);
        }
        i += 1;
    }
    best
}

/// The longest class parameter of `code`, as one more than its length.
fn classes_longest(config: Config<'_>, code: u8) -> usize {
    let mut best = 0;
    let mut i = 0;
    while i < config.classes.len() {
        let p = config.classes[i];
        if p.code == code {
            best = longer(best, p.value.length + 1);
        }
        i += 1;
    }
    best
}

/// The longest subnet parameter of `code`, as one more than its length. A
/// subnet with no mask configured (option 1) has its pool's.
fn subnets_longest(config: Config<'_>, code: u8) -> usize {
    let mut best = if code == 1 { 5 } else { 0 };
    let mut i = 0;
    while i < config.subnets.len() {
        let p = config.subnets[i];
        if p.code == code {
            best = longer(best, p.value.length + 1);
        }
        i += 1;
    }
    best
}

/// The length of the Host Requirements default of `code`, as one more
/// than its length; `0` when the server does not recognize the code or
/// there is no default. Option 28's default is an address.
fn default_longest(config: Config<'_>, code: u8) -> usize {
    if !config.rules.recognized.has(code) {
        return 0;
    }
    if code == 28 {
        return 5;
    }
    let (present, _) = host_requirement_bytes(&config.rules.host, code);
    if present == 0 { 0 } else { present + 1 }
}

/// The octets the longest selected value of `code` takes in a reply: its
/// code, its length and its value; `0` when no rule selects one.
fn code_cost(config: Config<'_>, code: u8) -> usize {
    let mut best = explicit_longest(config, code);
    best = longer(best, clients_longest(config, code));
    best = longer(best, classes_longest(config, code));
    best = longer(best, subnets_longest(config, code));
    best = longer(best, default_longest(config, code));
    if best == 0 { 0 } else { best + 1 }
}

/// The octets of the worst-case reply. Each code's cost is at most 258 and
/// there are 254 codes, so the sum does not overflow.
fn reply_bytes(config: Config<'_>) -> usize {
    let mut total = CONTROL_BYTES + 2 + config.rules.client_id_bytes;
    let mut code: usize = 1;
    while code < 255 {
        total += code_cost(config, code as u8);
        code += 1;
    }
    total
}

/// The big-endian word of a 4-octet value.
fn word(value: &[u8]) -> u32 {
    crate::values::be32(value, 0)
}

/// How many configured values `code` has on pool `pool`, over all tables.
fn count_all(config: Config<'_>, pool: usize, code: u8) -> usize {
    count_explicit(config, code)
        + count_clients(config, pool, code)
        + count_classes(config, code)
        + count_subnets(config, pool, code)
}

/// Whether the broadcast address `b` is legal under every subnet mask a
/// reply on pool `pool` can carry: the pool's own, and every one configured
/// (option 1).
fn broadcast_legal(config: Config<'_>, pool: usize, b: u32) -> bool {
    let own = config.pools[pool].mask;
    if !fictionet_proto_dhcp::dhcp::legal_broadcast(Some(own), b) {
        return false;
    }
    let n = count_all(config, pool, 1);
    let mut ok = true;
    let mut i = 0;
    while i < n {
        let m = word(octets(config.values, nth_span(config, pool, 1, i)));
        ok &= fictionet_proto_dhcp::dhcp::legal_broadcast(Some(m), b);
        i += 1;
    }
    ok
}

/// Rows of `code` in the explicit table.
fn count_explicit(config: Config<'_>, code: u8) -> usize {
    let mut n = 0;
    let mut i = 0;
    while i < config.explicit.len() {
        if config.explicit[i].code == code {
            n += 1;
        }
        i += 1;
    }
    n
}

/// Rows of `code` for pool `pool` in the client table.
fn count_clients(config: Config<'_>, pool: usize, code: u8) -> usize {
    let mut n = 0;
    let mut i = 0;
    while i < config.clients.len() {
        let p = config.clients[i];
        if (p.pool == pool) & (p.code == code) {
            n += 1;
        }
        i += 1;
    }
    n
}

/// Rows of `code` in the class table.
fn count_classes(config: Config<'_>, code: u8) -> usize {
    let mut n = 0;
    let mut i = 0;
    while i < config.classes.len() {
        if config.classes[i].code == code {
            n += 1;
        }
        i += 1;
    }
    n
}

/// Rows of `code` for pool `pool` in the subnet table.
fn count_subnets(config: Config<'_>, pool: usize, code: u8) -> usize {
    let mut n = 0;
    let mut i = 0;
    while i < config.subnets.len() {
        let p = config.subnets[i];
        if (p.pool == pool) & (p.code == code) {
            n += 1;
        }
        i += 1;
    }
    n
}

/// The value of the `i`th row of `code` for pool `pool`, tables in the
/// order explicit, client, class, subnet. `i` is below the count of such
/// rows.
fn nth_span(config: Config<'_>, pool: usize, code: u8, i: usize) -> Span {
    let mut k = i;
    let mut j = 0;
    while j < config.explicit.len() {
        let p = config.explicit[j];
        if p.code == code {
            if k == 0 {
                return p.value;
            }
            k -= 1;
        }
        j += 1;
    }
    nth_client_span(config, pool, code, k)
}

/// [`nth_span`] past the explicit table.
fn nth_client_span(config: Config<'_>, pool: usize, code: u8, i: usize) -> Span {
    let mut k = i;
    let mut j = 0;
    while j < config.clients.len() {
        let p = config.clients[j];
        if (p.pool == pool) & (p.code == code) {
            if k == 0 {
                return p.value;
            }
            k -= 1;
        }
        j += 1;
    }
    nth_class_span(config, pool, code, k)
}

/// [`nth_span`] past the client table.
fn nth_class_span(config: Config<'_>, pool: usize, code: u8, i: usize) -> Span {
    let mut k = i;
    let mut j = 0;
    while j < config.classes.len() {
        let p = config.classes[j];
        if p.code == code {
            if k == 0 {
                return p.value;
            }
            k -= 1;
        }
        j += 1;
    }
    nth_subnet_span(config, pool, code, k)
}

/// [`nth_span`] past the class table.
fn nth_subnet_span(config: Config<'_>, pool: usize, code: u8, i: usize) -> Span {
    let mut k = i;
    let mut j = 0;
    while j < config.subnets.len() {
        let p = config.subnets[j];
        if (p.pool == pool) & (p.code == code) {
            if k == 0 {
                return p.value;
            }
            k -= 1;
        }
        j += 1;
    }
    Span::EMPTY
}

/// Every broadcast address (option 28) configured for pool `pool` legal.
fn configured_broadcasts_legal(config: Config<'_>, pool: usize) -> bool {
    let n = count_all(config, pool, 28);
    let mut i = 0;
    let mut ok = true;
    while i < n {
        let b = word(octets(config.values, nth_span(config, pool, 28, i)));
        ok &= broadcast_legal(config, pool, b);
        i += 1;
    }
    ok
}

/// Pool `pool`'s subnet broadcast default legal, when the server
/// recognizes option 28.
fn default_broadcast_legal(config: Config<'_>, pool: usize) -> bool {
    if !config.rules.recognized.has(28) {
        return true;
    }
    let p = config.pools[pool];
    broadcast_legal(config, pool, broadcast_address(p.network, p.mask))
}

/// The first pool where a reply can carry a broadcast address illegal under
/// a mask that can go with it.
fn illegal_broadcast(config: Config<'_>) -> Option<usize> {
    let mut i = 0;
    while i < config.pools.len() {
        if !(configured_broadcasts_legal(config, i) & default_broadcast_legal(config, i)) {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// Whether every reply the settings can make fits and is consistent.
pub(super) fn fits(config: Config<'_>) -> Result<(), BuildError> {
    let bytes = reply_bytes(config);
    if bytes > REPLY_BYTES_MAX {
        let most = REPLY_BYTES_MAX;
        return Err(BuildError::ReplyTooLong { bytes, most });
    }
    match illegal_broadcast(config) {
        Some(pool) => Err(BuildError::Broadcast { pool }),
        None => Ok(()),
    }
}
