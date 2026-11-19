//! The parameters of a reply, one function per spec function of
//! `selectParameters` in `engines/dhcp/verification/DhcpEngineSpec.lean`:
//! the Host Requirements defaults the server recognizes
//! (`ServerConfig.hostDefaults`), by code, the administrative tables
//! (`lookupParameters`), the selection itself, and `optionOrder`.
//! `Server::receive` calls them; until it exists they are used only by the
//! tests and the proofs.
#![allow(dead_code)]

use alloc::vec::Vec;

use super::receive::same_key;
use super::{ClientKey, ServerConfig};
use crate::{Codes, Parameter, Value, configuration_code};

/// RFC 1122 section 3.3.6 and RFC 2132 section 5.3: the standard subnet
/// broadcast address (`DhcpHostDefaults.broadcastAddress`).
pub(super) fn broadcast_address(network: u32, mask: u32) -> u32 {
    network | !mask
}

/// `ServerConfig.hostDefaults` of pool `pool`, at `code`: the Host
/// Requirements default for the pool's subnet
/// (`DhcpHostDefaults.subnetDefault`: the subnet's broadcast address for
/// option 28, RFC 1122's defaults otherwise) when the server recognizes
/// `code`. A pool out of range has none.
pub(super) fn host_default(config: &ServerConfig, pool: usize, code: u8) -> Option<Value> {
    if pool >= config.pools.len() {
        return None;
    }
    if !config.recognized.has(code) {
        return None;
    }
    if code == 28 {
        let p = &config.pools[pool];
        return Some(Value::Addr(broadcast_address(p.network, p.mask)));
    }
    crate::host_requirement(&config.host, code)
}

/// A default's value is `value`. Defaults are flags, 32-bit numbers and
/// addresses (`defaultParameter`); no other value equals one.
pub(super) fn same_default(default: &Value, value: &Value) -> bool {
    match default {
        Value::Flag(a) => match value {
            Value::Flag(b) => *a == *b,
            _ => false,
        },
        Value::U32(a) => match value {
            Value::U32(b) => *a == *b,
            _ => false,
        },
        Value::Addr(a) => match value {
            Value::Addr(b) => *a == *b,
            _ => false,
        },
        _ => false,
    }
}

/// `p` is one of the pool's Host Requirements defaults (the test that
/// leaves it out of an existing binding's parameters in
/// `selectParameters`): its code has a default and its value is it.
pub(super) fn is_host_default(config: &ServerConfig, pool: usize, p: &Parameter) -> bool {
    match host_default(config, pool, p.code) {
        Some(d) => same_default(&d, &p.value),
        None => false,
    }
}

/// The value `selectParameters` gives a requested code: the first explicit
/// default with the code, else the pool's Host Requirements default for
/// it (RFC 2131 section 4.3.1), else none.
pub(super) fn requested_value(config: &ServerConfig, pool: usize, code: u8) -> Option<Parameter> {
    match explicit_default(&config.explicit_defaults, code) {
        Some(p) => Some(p),
        None => match host_default(config, pool, code) {
            Some(value) => Some(Parameter { code, value }),
            None => None,
        },
    }
}

/// The first explicit default with `code`.
fn explicit_default(defaults: &[Parameter], code: u8) -> Option<Parameter> {
    let mut i = 0;
    while i < defaults.len() {
        if defaults[i].code == code {
            return Some(defaults[i].clone());
        }
        i += 1;
    }
    None
}

/// The values of the requested codes, first occurrence of each code, in
/// request order, configuration codes only; and the set of every code the
/// client requested. RFC 2131 section 4.3.1: a requested code without a
/// default stays absent, so no later rule may supply it either.
pub(super) fn take_requested(
    config: &ServerConfig,
    pool: usize,
    requested: &[u8],
) -> (Vec<Parameter>, Codes) {
    let mut out = Vec::new();
    let mut chosen = Codes::NONE;
    let mut asked = Codes::NONE;
    let mut i = 0;
    while i < requested.len() {
        let code = requested[i];
        asked.add(code);
        take_code(config, pool, code, &mut out, &mut chosen);
        i += 1;
    }
    (out, asked)
}

/// The value of one requested code joins the selection when its code is a
/// configuration code not yet chosen and it has one.
fn take_code(
    config: &ServerConfig,
    pool: usize,
    code: u8,
    out: &mut Vec<Parameter>,
    chosen: &mut Codes,
) {
    if chosen.has(code) {
        return;
    }
    if !configuration_code(code) {
        return;
    }
    if let Some(p) = requested_value(config, pool, code) {
        chosen.add(code);
        out.push(p);
    }
}

/// Whether the pool's Host Requirements defaults are left out of a list:
/// an existing binding's are (`selectParameters`), a table's are not.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(super) enum Defaults {
    Kept,
    Dropped,
}

/// Whether `p` joins the selection: its code is not taken (requested or
/// already chosen), it is a configuration code, and it is not a dropped
/// Host Requirements default.
fn wanted(
    config: &ServerConfig,
    pool: usize,
    defaults: Defaults,
    taken: &Codes,
    p: &Parameter,
) -> bool {
    if taken.has(p.code) {
        return false;
    }
    if !configuration_code(p.code) {
        return false;
    }
    match defaults {
        Defaults::Kept => true,
        Defaults::Dropped => {
            if is_host_default(config, pool, p) {
                return false;
            }
            true
        }
    }
}

/// `firstParameters` of the selection and `list`: each parameter of `list`
/// that is `wanted` is appended and takes its code (RFC 2131 section
/// 4.3.1: an earlier rule is never overridden).
pub(super) fn take_first(
    config: &ServerConfig,
    pool: usize,
    defaults: Defaults,
    list: &[Parameter],
    mut out: Vec<Parameter>,
    mut taken: Codes,
) -> (Vec<Parameter>, Codes) {
    let mut i = 0;
    while i < list.len() {
        take_one(config, pool, defaults, &list[i], &mut out, &mut taken);
        i += 1;
    }
    (out, taken)
}

/// `p` joins the selection and takes its code when it is `wanted`.
fn take_one(
    config: &ServerConfig,
    pool: usize,
    defaults: Defaults,
    p: &Parameter,
    out: &mut Vec<Parameter>,
    taken: &mut Codes,
) {
    if wanted(config, pool, defaults, taken, p) {
        taken.add(p.code);
        out.push(p.clone());
    }
}

/// `lookupParameters` of the client table: the parameters of the first row
/// for `key`, none without one.
pub(super) fn client_parameters<'a>(
    rows: &'a [(ClientKey, Vec<Parameter>)],
    key: &ClientKey,
) -> &'a [Parameter] {
    let mut i = 0;
    while i < rows.len() {
        if same_key(&rows[i].0, key) {
            return &rows[i].1;
        }
        i += 1;
    }
    &[]
}

/// `lookupParameters` of the class table at the vendor class, exact octet
/// matching (RFC 2132 section 9.13); none without a class.
pub(super) fn class_parameters<'a>(
    rows: &'a [(Vec<u8>, Vec<Parameter>)],
    class: Option<&[u8]>,
) -> &'a [Parameter] {
    match class {
        None => &[],
        Some(class) => {
            let mut i = 0;
            while i < rows.len() {
                if crate::same(&rows[i].0, class) {
                    return &rows[i].1;
                }
                i += 1;
            }
            &[]
        }
    }
}

/// `lookupParameters` of the subnet table at `pool`.
pub(super) fn subnet_parameters(rows: &[(usize, Vec<Parameter>)], pool: usize) -> &[Parameter] {
    let mut i = 0;
    while i < rows.len() {
        if rows[i].0 == pool {
            return &rows[i].1;
        }
        i += 1;
    }
    &[]
}

/// `selectParameters` (RFC 2131 section 4.3.1, RFC 2132 sections 8.4 and
/// 9.13): the requested values first, then, for every code not requested,
/// the first value of the existing binding (less the pool's Host
/// Requirements defaults), the client's, the class's and the subnet's,
/// configuration codes only. `requested` is the parameter request list
/// (empty without one), `class` the vendor class and `key` the client key.
pub(super) fn select_parameters(
    config: &ServerConfig,
    existing: &[Parameter],
    requested: &[u8],
    class: Option<&[u8]>,
    key: &ClientKey,
    pool: usize,
) -> Vec<Parameter> {
    let (out, taken) = take_requested(config, pool, requested);
    let (out, taken) = take_first(config, pool, Defaults::Dropped, existing, out, taken);
    let client = client_parameters(&config.client_parameters, key);
    let (out, taken) = take_first(config, pool, Defaults::Kept, client, out, taken);
    let class = class_parameters(&config.class_parameters, class);
    let (out, taken) = take_first(config, pool, Defaults::Kept, class, out, taken);
    let subnet = subnet_parameters(&config.subnet_parameters, pool);
    let (out, _) = take_first(config, pool, Defaults::Kept, subnet, out, taken);
    out
}

/// `optionOrder` (RFC 2132 sections 3.3 and 9.8): with a router option
/// present, the subnet mask moves to the front; the others keep their
/// order. The selection's codes are distinct, so there is at most one
/// subnet mask.
pub(super) fn option_order(ps: &mut [Parameter]) {
    if !has_code(ps, 3) {
        return;
    }
    if let Some(i) = position(ps, 1) {
        to_front(ps, i);
    }
}

/// Whether a parameter has `code`.
fn has_code(ps: &[Parameter], code: u8) -> bool {
    let mut i = 0;
    while i < ps.len() {
        if ps[i].code == code {
            return true;
        }
        i += 1;
    }
    false
}

/// The index of the first parameter with `code`.
fn position(ps: &[Parameter], code: u8) -> Option<usize> {
    let mut i = 0;
    while i < ps.len() {
        if ps[i].code == code {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// Moves `ps[i]` to the front, the ones before it one place on.
fn to_front(ps: &mut [Parameter], i: usize) {
    let mut j = i;
    while j > 0 {
        ps.swap(j - 1, j);
        j -= 1;
    }
}
