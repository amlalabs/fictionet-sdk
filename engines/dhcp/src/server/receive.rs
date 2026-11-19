//! The decisions of a received message, one function per spec function of
//! `ServerReceive` in `engines/dhcp/verification/DhcpEngineSpec.lean`:
//! the client key test, `registered`, `receivePool` and `available`.
//! `Server::receive` (the next step) calls them; until it exists they are
//! used only by the tests and the proofs.
#![allow(dead_code)]

use fictionet_proto_dhcp::dhcp;

use super::{
    Activity, Binding, ClientKey, HeldOffer, Hold, PendingOffer, Pool, Server, ServerConfig,
};

/// `ClientKey` equality: the same kind of identity with the same octets.
pub(super) fn same_key(a: &ClientKey, b: &ClientKey) -> bool {
    match a {
        ClientKey::ClientId(x) => match b {
            ClientKey::ClientId(y) => crate::same(x, y),
            ClientKey::Hw(_, _) => false,
        },
        ClientKey::Hw(h, x) => match b {
            ClientKey::ClientId(_) => false,
            ClientKey::Hw(g, y) => (*h == *g) & crate::same(x, y),
        },
    }
}

/// `clients.contains key`.
pub(super) fn listed_key(clients: &[ClientKey], key: &ClientKey) -> bool {
    let mut found = false;
    let mut i = 0;
    while i < clients.len() {
        found |= same_key(&clients[i], key);
        i += 1;
    }
    found
}

/// `registered`: RFC 2131 section 4.2 administrative filtering, every
/// client when no list is configured.
pub(super) fn registered(config: &ServerConfig, key: &ClientKey) -> bool {
    match &config.registered_clients {
        None => true,
        Some(clients) => listed_key(clients, key),
    }
}

/// `onSubnet`: RFC 2131 section 4.3.1, compared under the pool's mask.
pub(super) fn on_subnet(pool: &Pool, address: u32) -> bool {
    (address & pool.mask) == (pool.network & pool.mask)
}

/// The first pool whose subnet holds `address`.
pub(super) fn subnet_pool(pools: &[Pool], address: u32) -> Option<usize> {
    let mut i = 0;
    while i < pools.len() {
        if on_subnet(&pools[i], address) {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// The pool of the first row of `table` naming `address`.
pub(super) fn pool_of(table: &[(u32, usize)], address: u32) -> Option<usize> {
    let mut i = 0;
    while i < table.len() {
        if table[i].0 == address {
            return Some(table[i].1);
        }
        i += 1;
    }
    None
}

/// `receivePool` for an allocation message: the receiving interface's
/// pool, or the relay's when 'giaddr' is set (RFC 2131 section 4.3.1).
pub(super) fn allocation_pool(
    config: &ServerConfig,
    giaddr: u32,
    interface_address: u32,
) -> Option<usize> {
    if giaddr == 0 {
        pool_of(&config.interface_pools, interface_address)
    } else {
        pool_of(&config.relay_pools, giaddr)
    }
}

/// `receivePool`: an INFORM with 'ciaddr' set is located by its own
/// address (RFC 2131 sections 3.4 and 4.3.5); every other message by the
/// interface or relay it came through.
pub(super) fn receive_pool(
    config: &ServerConfig,
    kind: dhcp::MessageType,
    ciaddr: u32,
    giaddr: u32,
    interface_address: u32,
) -> Option<usize> {
    match kind {
        dhcp::MessageType::Inform => {
            if ciaddr != 0 {
                return subnet_pool(&config.pools, ciaddr);
            }
        }
        _ => {}
    }
    allocation_pool(config, giaddr, interface_address)
}

/// A live lease of `address` to a client other than `key`.
pub(super) fn bound_to_other(b: &Binding, key: &ClientKey, address: u32) -> bool {
    let activity = b.activity;
    match activity {
        Activity::Inactive => return false,
        Activity::Active => {}
    }
    if b.address != address {
        return false;
    }
    !same_key(&b.key, key)
}

/// `available`'s binding test.
pub(super) fn bound_elsewhere(bindings: &[Binding], key: &ClientKey, address: u32) -> bool {
    let mut found = false;
    let mut i = 0;
    while i < bindings.len() {
        found |= bound_to_other(&bindings[i], key, address);
        i += 1;
    }
    found
}

/// A reserving offer of `address`, still held at `now`, to a client other
/// than `key`.
pub(super) fn offered_to_other(o: &HeldOffer, now: u64, key: &ClientKey, address: u32) -> bool {
    let hold = o.hold;
    match hold {
        Hold::Shares => return false,
        Hold::Reserves => {}
    }
    if now >= o.held_until {
        return false;
    }
    if o.address != address {
        return false;
    }
    !same_key(&o.key, key)
}

/// `available`'s offer test.
pub(super) fn offered_elsewhere(
    offers: &[HeldOffer],
    now: u64,
    key: &ClientKey,
    address: u32,
) -> bool {
    let mut found = false;
    let mut i = 0;
    while i < offers.len() {
        found |= offered_to_other(&offers[i], now, key, address);
        i += 1;
    }
    found
}

/// A check of `address` for a client other than `key`.
pub(super) fn checked_for_other<B>(p: &PendingOffer<B>, key: &ClientKey, address: u32) -> bool {
    if p.address != address {
        return false;
    }
    !same_key(&p.key, key)
}

/// `available`'s check test.
pub(super) fn checked_elsewhere<B>(
    checks: &[PendingOffer<B>],
    key: &ClientKey,
    address: u32,
) -> bool {
    let mut found = false;
    let mut i = 0;
    while i < checks.len() {
        found |= checked_for_other(&checks[i], key, address);
        i += 1;
    }
    found
}

impl<B, const OUT: usize> Server<B, OUT> {
    /// `available`: RFC 2131 sections 3.1 and 4.3.1, `address` is not
    /// marked in use, leased to another client, held for another client's
    /// offer, or being checked for another client.
    pub(super) fn available(&self, key: &ClientKey, address: u32) -> bool {
        if crate::contains(&self.unavailable, address) {
            return false;
        }
        if bound_elsewhere(&self.bindings, key, address) {
            return false;
        }
        if offered_elsewhere(&self.offers, self.now, key, address) {
            return false;
        }
        !checked_elsewhere(&self.checks, key, address)
    }
}
