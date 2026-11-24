//! The parameters of a reply (RFC 2131 section 4.3.1, `ServerConfig.choices`
//! and `SelectOk`), decided code by code, and the options of the reply
//! gathered for the encoder (a [`Draft`]: option entries over one octet
//! buffer).
//!
//! For a requested code: the client's value, its class's, its subnet's,
//! the existing binding's, or the explicit default (`configured`), else the
//! Host Requirements default (`hostReq`), else none. For a code not
//! requested: the existing binding's unless it is the Host Requirements
//! default, the client's, the class's, or the subnet's unless it is the
//! default (`later`). Every code whose choice is a value is carried.

use fictionet_proto_dhcp::dhcp;

use super::budget::REPLY_BYTES_MAX;
use super::config::{Config, Pool, Span, octets};
use super::reply::duration_octets;
use super::request::Request;
use super::table::{param_of, same_octets, span_is_key};
use super::{Key, Params};
use crate::{Duration, host_requirement_bytes};

/// The most options a reply carries: each takes at least two octets of the
/// options field.
pub(super) const ENTRIES_MAX: usize = 160;

/// The options of a reply being built: `count` entries whose values are in
/// the first `used` octets of `values`.
pub(super) struct Draft {
    pub count: usize,
    pub entries: [dhcp::OptionEntry; ENTRIES_MAX],
    pub used: usize,
    pub values: [u8; REPLY_BYTES_MAX],
}

impl Draft {
    /// No options.
    pub const fn new() -> Self {
        Self {
            count: 0,
            entries: [dhcp::OptionEntry {
                code: 0,
                start: 0,
                len: 0,
            }; ENTRIES_MAX],
            used: 0,
            values: [0; REPLY_BYTES_MAX],
        }
    }

    /// Adds option `code` with `value`; `false`, with nothing added, when
    /// there is no room.
    pub fn push(&mut self, code: u8, value: &[u8]) -> bool {
        if self.count >= ENTRIES_MAX {
            return false;
        }
        if value.len() > REPLY_BYTES_MAX - self.used {
            return false;
        }
        let start = self.used;
        self.values[start..start + value.len()].copy_from_slice(value);
        self.entries[self.count] = dhcp::OptionEntry {
            code,
            start,
            len: value.len(),
        };
        self.used = start + value.len();
        self.count += 1;
        true
    }

    /// The value of option `code` in the draft: its start and length.
    pub fn find(&self, code: u8) -> Option<(usize, usize)> {
        let mut i = 0;
        while i < self.count {
            let e = self.entries[i];
            if e.code == code {
                return Some((e.start, e.len));
            }
            i += 1;
        }
        None
    }
}

/// `isConfigParam`: a configuration code (RFC 2132 sections 3 to 8), or
/// the renewal and rebinding times (sections 9.11 and 9.12).
pub(super) fn config_param(code: u8) -> bool {
    if crate::configuration_code(code) {
        return true;
    }
    (code == 58) | (code == 59)
}

/// Where a chosen value is.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Pick {
    /// No rule gives a value.
    Nothing,
    /// A configured value.
    Configured(Span),
    /// A value of the existing binding: start and length in its octets.
    Stored(usize, usize),
    /// A value of at most four octets the server writes itself, its length
    /// and octets: a Host Requirements default, or a pool's configured T1
    /// or T2.
    Inline(usize, [u8; 4]),
}

/// What a choice is made for: the configuration, the client's pool and
/// key, the request and the joined values of its options, and the
/// parameters of the client's existing binding (none for a DHCPINFORM,
/// RFC 2131 section 3.4).
#[derive(Clone, Copy)]
pub(super) struct Context<'a> {
    pub config: Config<'a>,
    pub pool: usize,
    pub key: &'a Key,
    pub request: &'a Request,
    pub joined: &'a [u8],
    pub binding: &'a Params,
}

/// `explicit c`: the first explicit default of `code`.
fn explicit_pick(config: Config<'_>, code: u8) -> Pick {
    let mut i = 0;
    while i < config.explicit.len() {
        let p = config.explicit[i];
        if p.code == code {
            return Pick::Configured(p.value);
        }
        i += 1;
    }
    Pick::Nothing
}

/// `perClient`: the first parameter of `code` for `key` on `pool`.
fn client_pick(config: Config<'_>, pool: usize, key: &Key, code: u8) -> Pick {
    let mut i = 0;
    while i < config.clients.len() {
        let p = config.clients[i];
        if (p.pool == pool) & (p.code == code) {
            if span_is_key(config.values, &p.key, key) {
                return Pick::Configured(p.value);
            }
        }
        i += 1;
    }
    Pick::Nothing
}

/// `perClass` of the request's vendor class, by an exact match of its
/// octets (RFC 2131 section 4.3.1); none without a class.
fn class_pick(config: Config<'_>, request: &Request, joined: &[u8], code: u8) -> Pick {
    if !request.class.present {
        return Pick::Nothing;
    }
    let class = request.class.value(joined);
    let mut i = 0;
    while i < config.classes.len() {
        let p = config.classes[i];
        if p.code == code {
            if same_octets(octets(config.values, p.class), class) {
                return Pick::Configured(p.value);
            }
        }
        i += 1;
    }
    Pick::Nothing
}

/// `perSubnet`: the first parameter of `code` for `pool`'s subnet, else
/// the pool's configured T1 or T2.
fn subnet_pick(config: Config<'_>, pool: usize, code: u8) -> Pick {
    let mut i = 0;
    while i < config.subnets.len() {
        let p = config.subnets[i];
        if (p.pool == pool) & (p.code == code) {
            return Pick::Configured(p.value);
        }
        i += 1;
    }
    pool_timer(&config.pools[pool], code)
}

/// The renewal (58) or rebinding (59) time pool `p` is configured with.
/// RFC 2131 section 4.4.5: "Times T1 and T2 are configurable by the server
/// through options"; section 4.3.1: "IF the server has been explicitly
/// configured with a default value for the parameter, the server MUST
/// include that value in an appropriate option in the 'option' field".
fn pool_timer(p: &Pool, code: u8) -> Pick {
    let configured = if code == 58 {
        p.renewal_time
    } else if code == 59 {
        p.rebinding_time
    } else {
        None
    };
    match configured {
        Some(d) => Pick::Inline(4, duration_octets(d)),
        None => Pick::Nothing,
    }
}

/// `binding.params c`.
fn stored_pick(params: &Params, code: u8) -> Pick {
    match param_of(params, code) {
        Some((start, length)) => Pick::Stored(start, length),
        None => Pick::Nothing,
    }
}

/// The octets of address `a`, big-endian.
const fn address_octets(a: u32) -> [u8; 4] {
    [(a >> 24) as u8, (a >> 16) as u8, (a >> 8) as u8, a as u8]
}

/// `hostReq`: the Host Requirements default of `code` on `pool`'s subnet,
/// when the server recognizes the code: the subnet's broadcast address
/// for option 28 (RFC 1122 section 3.3.6), RFC 1122's default otherwise.
fn default_pick(config: Config<'_>, pool: usize, code: u8) -> Pick {
    if !config.recognized.has(code) {
        return Pick::Nothing;
    }
    if code == 28 {
        let p = config.pools[pool];
        return Pick::Inline(4, address_octets(p.network | !p.mask));
    }
    let (length, bytes) = host_requirement_bytes(&config.host, code);
    if length == 0 {
        Pick::Nothing
    } else {
        Pick::Inline(length, bytes)
    }
}

/// Whether `pick` holds the octets `value`.
pub(super) fn pick_is(ctx: Context<'_>, pick: Pick, value: &[u8]) -> bool {
    match pick {
        Pick::Nothing => false,
        Pick::Configured(span) => same_octets(octets(ctx.config.values, span), value),
        Pick::Stored(start, length) => {
            same_octets(&ctx.binding.octets[start..start + length], value)
        }
        Pick::Inline(length, bytes) => same_octets(&bytes[..length], value),
    }
}

/// The value `pick` holds is `default`'s, a Host Requirements default.
fn is_default(ctx: Context<'_>, pick: Pick, default: Pick) -> bool {
    match default {
        Pick::Inline(length, bytes) => pick_is(ctx, pick, &bytes[..length]),
        _ => false,
    }
}

/// `pick`, or nothing when it is the Host Requirements default (`later`'s
/// `differs`).
fn differs(ctx: Context<'_>, pick: Pick, code: u8) -> Pick {
    let default = default_pick(ctx.config, ctx.pool, code);
    if is_default(ctx, pick, default) {
        Pick::Nothing
    } else {
        pick
    }
}

/// `pick` when it holds a value, else `next`.
const fn or(pick: Pick, next: Pick) -> Pick {
    match pick {
        Pick::Nothing => next,
        _ => pick,
    }
}

/// `configured c <|> hostReq c`: the choice for a requested code.
fn requested_pick(ctx: Context<'_>, code: u8) -> Pick {
    let c = ctx.config;
    let client = client_pick(c, ctx.pool, ctx.key, code);
    let class = class_pick(c, ctx.request, ctx.joined, code);
    let subnet = subnet_pick(c, ctx.pool, code);
    let stored = stored_pick(ctx.binding, code);
    let explicit = explicit_pick(c, code);
    let default = default_pick(c, ctx.pool, code);
    or(
        client,
        or(class, or(subnet, or(stored, or(explicit, default)))),
    )
}

/// `later c`: the choice for a code not requested.
fn later_pick(ctx: Context<'_>, code: u8) -> Pick {
    let c = ctx.config;
    let stored = differs(ctx, stored_pick(ctx.binding, code), code);
    let client = client_pick(c, ctx.pool, ctx.key, code);
    let class = class_pick(c, ctx.request, ctx.joined, code);
    let subnet = differs(ctx, subnet_pick(c, ctx.pool, code), code);
    or(stored, or(client, or(class, subnet)))
}

/// `choices`: the value the rules select for `code`.
pub(super) fn choice(ctx: Context<'_>, code: u8) -> Pick {
    if ctx.request.requests(ctx.joined, code) {
        requested_pick(ctx, code)
    } else {
        later_pick(ctx, code)
    }
}

/// Adds option `code` with the value `pick` holds; `false` when there is no
/// room. Nothing is added for [`Pick::Nothing`].
pub(super) fn push_pick(draft: &mut Draft, ctx: Context<'_>, code: u8, pick: Pick) -> bool {
    match pick {
        Pick::Nothing => true,
        Pick::Configured(span) => draft.push(code, octets(ctx.config.values, span)),
        Pick::Stored(start, length) => draft.push(code, &ctx.binding.octets[start..start + length]),
        Pick::Inline(length, bytes) => draft.push(code, &bytes[..length]),
    }
}

/// Adds every configuration parameter but T1 and T2 the rules select, in
/// code order; `false` when they do not fit.
pub(super) fn parameters(draft: &mut Draft, ctx: Context<'_>) -> bool {
    let mut code: u32 = 1;
    while code < 255 {
        let c = code as u8;
        if config_param(c) & (c != 58) & (c != 59) {
            let pick = choice(ctx, c);
            if !push_pick(draft, ctx, c, pick) {
                return false;
            }
        }
        code += 1;
    }
    true
}

/// A timer option (58 or 59) the reply may carry (RFC 2131 sections 4.3.1
/// and 4.4.5): the value a rule selects; with none selected, nothing when
/// the client requested the option (the server "MUST NOT return a value")
/// and else the server's `computed` timer.
#[derive(Clone, Copy)]
pub(super) struct Timer {
    pub value: Option<Duration>,
    /// The value is the one a rule selects.
    pub selected: bool,
    pub requested: bool,
}

/// The big-endian word `pick` holds, when it holds four octets.
fn pick_word(ctx: Context<'_>, pick: Pick) -> Option<u32> {
    match pick {
        Pick::Nothing => None,
        Pick::Configured(span) => word_of(octets(ctx.config.values, span)),
        Pick::Stored(start, length) => word_of(&ctx.binding.octets[start..start + length]),
        Pick::Inline(length, bytes) => word_of(&bytes[..length]),
    }
}

/// The big-endian word of four octets.
fn word_of(value: &[u8]) -> Option<u32> {
    if value.len() == 4 {
        Some(crate::values::be32(value, 0))
    } else {
        None
    }
}

/// The candidate of timer option `code`.
pub(super) fn timer(ctx: Context<'_>, code: u8, computed: Option<Duration>) -> Timer {
    let requested = ctx.request.requests(ctx.joined, code);
    let want = choice(ctx, code);
    match want {
        Pick::Nothing => Timer {
            value: if requested { None } else { computed },
            selected: false,
            requested,
        },
        _ => match pick_word(ctx, want) {
            Some(w) => Timer {
                value: Some(crate::duration_of(w)),
                selected: true,
                requested,
            },
            None => Timer {
                value: None,
                selected: false,
                requested,
            },
        },
    }
}
