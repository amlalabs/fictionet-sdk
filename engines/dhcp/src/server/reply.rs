//! The parameters of a reply, one function per spec function of
//! `selectParameters` in `engines/dhcp/verification/DhcpEngineSpec.lean`:
//! the Host Requirements defaults the server recognizes
//! (`ServerConfig.hostDefaults`), by code.
//! `Server::receive` calls them; until it exists they are used only by the
//! tests and the proofs.
#![allow(dead_code)]

use super::ServerConfig;
use crate::{Parameter, Value};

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
