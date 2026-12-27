//! The server's configuration (`Dhcp.ServerConfig`), read in place: the
//! caller keeps it, the server holds a shared reference for its whole
//! life. Every table is a slice of fixed rows; every option value and
//! every identifier is a span of the one `values` arena.
//!
//! [`sound`] is the test [`Server::new`](super::Server::new) puts a
//! configuration to: pools on disjoint subnets with usable addresses,
//! leases of at least a second, option values that meet RFC 2132 (with the
//! vendor rules of sections 8.4 and 9.13), and a
//! worst-case DHCPACK to a DHCPINFORM that fits the 576 octets every
//! client takes (RFC 2131 section 2), so the server always has an answer
//! to a DHCPINFORM that carries every parameter the rules select.

use fictionet_proto_dhcp::dhcp;

use crate::{Codes, Duration, HostContext};

/// Whether the server may extend a lease in this pool on its own
/// authority (`ServerConfig.authority`, RFC 2131 section 4.3.2: "A DHCP
/// server MAY extend a client's lease only if it has local administrative
/// authority to do so").
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Authority {
    /// The server extends leases of this pool's addresses.
    Extends,
    /// Another mechanism owns the leases: a renewal keeps the expiry.
    Defers,
}

/// An address pool on one subnet (RFC 2131 section 4.3.1, `pool`,
/// `subnetOf`, `subnetMask`, `reachable`).
#[derive(Clone, Copy, Debug)]
pub struct Pool {
    /// The subnet number: `network & mask == network`.
    pub network: u32,
    /// The subnet mask, contiguous ones.
    pub mask: u32,
    /// The server's own address for this pool's clients: its 'server
    /// identifier' and the IP source of every reply for the subnet (RFC
    /// 2131 section 4.1). On a subnet the server is attached to, "the IP
    /// address the server is using for communication on that subnet"; on a
    /// subnet reached through relay agents, the address of the server's
    /// interface the relayed messages arrive on ("an address from the
    /// interface on which the message was recieved").
    pub server_address: u32,
    /// The first address the pool leases.
    pub first: u32,
    /// The last address the pool leases, at least `first`.
    pub last: u32,
    /// Whether the server may extend leases of this pool.
    pub authority: Authority,
    /// T1 to advertise, when configured (RFC 2132 section 9.11).
    pub renewal_time: Option<Duration>,
    /// T2 to advertise, when configured (RFC 2132 section 9.12).
    pub rebinding_time: Option<Duration>,
}

/// `length` octets of the `values` arena from `start`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Span {
    pub start: usize,
    pub length: usize,
}

/// How a client is identified (`ClientKey`, RFC 2131 section 4.2).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum KeyKind {
    /// Option 61, 'client identifier'.
    ClientId,
    /// 'htype' and 'chaddr', when the client sends no option 61.
    Hardware,
}

/// A client identity in the `values` arena.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct KeySpan {
    pub kind: KeyKind,
    /// 'htype'; not compared for a client identifier.
    pub htype: u8,
    pub octets: Span,
}

/// An explicit default (`ServerConfig.explicit`): option `code` with the
/// value at `value`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Param {
    pub code: u8,
    pub value: Span,
}

/// A parameter of one client on one pool's subnet (`perClient`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ClientParam {
    pub pool: usize,
    pub key: KeySpan,
    pub code: u8,
    pub value: Span,
}

/// A parameter of a vendor class (`perClass`), matched by an exact match
/// of the class identifier (RFC 2131 section 4.3.1).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ClassParam {
    pub class: Span,
    pub code: u8,
    pub value: Span,
}

/// A parameter of one pool's subnet (`perSubnet`). A subnet given no mask
/// (option 1) has its pool's [`mask`](Pool::mask).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SubnetParam {
    pub pool: usize,
    pub code: u8,
    pub value: Span,
}

/// Whether the server honors a lease time the client asks for.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LeaseRequests {
    Honored,
    Ignored,
}

/// Whether the lower layer can send a datagram to an IP address at a
/// six-octet (Ethernet) hardware address without ARP (`canUnicast`, RFC
/// 2131 section 4.1).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Unicast {
    Possible,
    Impossible,
}

/// Whether the vendor-specific information the administrator configures
/// (option 43) holds more than one item. RFC 2132 section 8.4: "If a vendor
/// potentially encodes more than one item of information in this option,
/// then the vendor SHOULD encode the option using "Encapsulated
/// vendor-specific options"".
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum VendorItems {
    /// One item: an option 43 value is opaque.
    One,
    /// Several items: every option 43 value is encapsulated
    /// vendor-specific options.
    Several,
}

/// The server's configuration (`Dhcp.ServerConfig`).
#[derive(Clone, Copy, Debug)]
pub struct Config<'c> {
    /// The address pools, on disjoint subnets.
    pub pools: &'c [Pool],
    /// The octets every span below points into.
    pub values: &'c [u8],
    pub explicit: &'c [Param],
    pub clients: &'c [ClientParam],
    pub classes: &'c [ClassParam],
    pub subnets: &'c [SubnetParam],
    /// The Host Requirements parameters the server recognizes
    /// (`recognizesHostParameter`).
    pub recognized: Codes,
    /// The capabilities that decide the Host Requirements defaults.
    pub host: HostContext,
    /// "a locally configured default lease time" (RFC 2131 section 4.3.1).
    pub default_lease: Duration,
    /// The longest lease the server gives.
    pub maximum_lease: Duration,
    pub lease_requests: LeaseRequests,
    /// How long an offered address is held for its client, in
    /// milliseconds (RFC 2131 sections 4.3.1 and 4.3.2).
    pub offer_hold_ms: u64,
    /// After how many seconds a declined address may be used again, if
    /// ever (RFC 2131 section 4.3.3, `declineProbation`).
    pub decline_probation_s: Option<u64>,
    pub unicast: Unicast,
    /// 'siaddr' of an offer or acknowledgement.
    pub boot_server: u32,
    /// 'sname', at most 63 octets with no NUL.
    pub server_name: &'c [u8],
    /// 'file', at most 127 octets with no NUL.
    pub boot_file: &'c [u8],
    /// The longest client identifier the server keeps, at most 255.
    pub client_id_bytes_max: usize,
    /// Whether option 43 values hold several items (RFC 2132 section 8.4).
    pub vendor_items: VendorItems,
    /// The most clients one normalized hardware address (the 16 octets of
    /// 'chaddr', ignoring 'htype' and 'hlen', with 'hlen' 0 sharing the
    /// all-zero bucket) holds offers for, and the most it holds live leases
    /// for. ISC dhcpd and Kea have no such limit; a client with several
    /// client identifiers behind one hardware address (a network boot, then
    /// the system it boots) needs more than one, and links where all clients
    /// send 'hlen' 0 (such as RFC 4390 InfiniBand) should set this to match
    /// their pool.
    pub hardware_clients_max: usize,
}

/// The octets of `span`, which [`sound`] checked lie in `values`.
pub(super) fn octets(arena: &[u8], span: Span) -> &[u8] {
    &arena[span.start..span.start + span.length]
}

/// Whether `span` lies in `values`.
fn inside(arena: &[u8], span: Span) -> bool {
    if span.start > arena.len() {
        return false;
    }
    span.length <= arena.len() - span.start
}

/// `onSubnet`'s pool test: `address` is on the subnet of `pool`.
pub(super) const fn on_pool(pool: &Pool, address: u32) -> bool {
    (address & pool.mask) == pool.network
}

/// The first pool whose subnet holds `address` (`subnetOf`'s pool).
pub(super) fn pool_of(pools: &[Pool], address: u32) -> Option<usize> {
    let mut i = 0;
    while i < pools.len() {
        if on_pool(&pools[i], address) {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// 2^32: the number of IPv4 addresses.
pub(super) const ADDRESSES: u64 = 4_294_967_296;

/// How many addresses the pools lease, `first` to `last` of each, or
/// 2^32 when that is more: no list of distinct addresses is longer.
pub(super) const fn pool_addresses(pools: &[Pool]) -> u64 {
    let mut total: u64 = 0;
    let mut i = 0;
    while i < pools.len() {
        let p = pools[i];
        if p.first <= p.last {
            total += (p.last - p.first) as u64 + 1;
        }
        if total >= ADDRESSES {
            return ADDRESSES;
        }
        i += 1;
    }
    total
}

/// Whether some pool leases `address` (`ServerConfig.pool`: `first` to
/// `last` of a pool).
pub(super) fn leased(pools: &[Pool], address: u32) -> bool {
    let mut i = 0;
    while i < pools.len() {
        let p = pools[i];
        if (p.first <= address) & (address <= p.last) {
            return true;
        }
        i += 1;
    }
    false
}

/// Whether `address` is one of the server's own (`self`).
pub(super) fn own_address(pools: &[Pool], address: u32) -> bool {
    let mut i = 0;
    while i < pools.len() {
        if pools[i].server_address == address {
            return true;
        }
        i += 1;
    }
    false
}

/// Whether `mask` is contiguous ones followed by zeros.
const fn contiguous(mask: u32) -> bool {
    let inverse = !mask;
    (inverse & inverse.wrapping_add(1)) == 0
}

/// Whether one pool is sound: a subnet number under a contiguous mask,
/// the server's address one a host may have, every leased address on the
/// subnet, and every leased address usable under the mask (RFC 1122
/// section 3.2.1.3).
fn pool_sound(pool: &Pool) -> bool {
    if !contiguous(pool.mask) {
        return false;
    }
    if (pool.network & pool.mask) != pool.network {
        return false;
    }
    if !crate::host_address(pool.server_address) {
        return false;
    }
    if pool.first > pool.last {
        return false;
    }
    if !on_pool(pool, pool.first) {
        return false;
    }
    if !on_pool(pool, pool.last) {
        return false;
    }
    if !crate::usable(pool.first, Some(pool.mask)) {
        return false;
    }
    if !crate::usable(pool.last, Some(pool.mask)) {
        return false;
    }
    if !timer_sound(pool.renewal_time) {
        return false;
    }
    timer_sound(pool.rebinding_time)
}

/// Whether pools `i` and `j` share an address.
const fn overlap(a: &Pool, b: &Pool) -> bool {
    ((a.network & b.mask) == b.network) | ((b.network & a.mask) == a.network)
}

/// Whether pool `i` overlaps a later pool.
fn overlaps_later(pools: &[Pool], i: usize) -> bool {
    let mut j = i + 1;
    while j < pools.len() {
        if overlap(&pools[i], &pools[j]) {
            return true;
        }
        j += 1;
    }
    false
}

/// Every pool sound, no two on overlapping subnets, and no server address
/// one a pool leases: the server's own address is always in use, and RFC
/// 2131 section 1.6 asks the server to "Guarantee that any specific network
/// address will not be in use by more than one DHCP client at a time". A
/// pool's leased addresses are all usable when its first and last are:
/// usability under one mask excludes only the subnet's first and last
/// addresses.
fn pools_sound(pools: &[Pool]) -> bool {
    let mut i = 0;
    while i < pools.len() {
        if !pool_sound(&pools[i]) {
            return false;
        }
        if overlaps_later(pools, i) {
            return false;
        }
        if leased(pools, pools[i].server_address) {
            return false;
        }
        i += 1;
    }
    true
}

/// A lease of at least one second, and below the 0xffffffff that means
/// infinity on the wire (RFC 2131 section 3.3).
const fn lease_sound(d: Duration) -> bool {
    match d {
        Duration::Seconds(n) => (n >= 1) & (n < 0xffff_ffff),
        Duration::Infinity => true,
    }
}

/// A timer below the 0xffffffff that means infinity on the wire.
const fn timer_sound(d: Option<Duration>) -> bool {
    match d {
        Some(Duration::Seconds(n)) => n < 0xffff_ffff,
        _ => true,
    }
}

/// A configured parameter: a configuration code other than T1 and T2
/// (the server computes those), and a value that lies in `values`, has at
/// most 255 octets and meets RFC 2132.
fn param_sound(arena: &[u8], code: u8, value: Span) -> bool {
    if !crate::configuration_code(code) {
        return false;
    }
    if (code == 58) | (code == 59) {
        return false;
    }
    if !inside(arena, value) {
        return false;
    }
    if value.length > 255 {
        return false;
    }
    dhcp::option_valid(code, octets(arena, value))
}

/// Every explicit default sound.
fn explicit_sound(config: Config<'_>) -> bool {
    let mut i = 0;
    while i < config.explicit.len() {
        let p = config.explicit[i];
        if !param_sound(config.values, p.code, p.value) {
            return false;
        }
        i += 1;
    }
    true
}

/// Every client parameter sound, on a pool, its key in `values`.
fn clients_sound(config: Config<'_>) -> bool {
    let mut i = 0;
    while i < config.clients.len() {
        let p = config.clients[i];
        if p.pool >= config.pools.len() {
            return false;
        }
        if !inside(config.values, p.key.octets) {
            return false;
        }
        if !param_sound(config.values, p.code, p.value) {
            return false;
        }
        i += 1;
    }
    true
}

/// Every class parameter sound, its class in `values`.
fn classes_sound(config: Config<'_>) -> bool {
    let mut i = 0;
    while i < config.classes.len() {
        let p = config.classes[i];
        if !inside(config.values, p.class) {
            return false;
        }
        if !param_sound(config.values, p.code, p.value) {
            return false;
        }
        i += 1;
    }
    true
}

/// Every subnet parameter sound and on a pool.
fn subnets_sound(config: Config<'_>) -> bool {
    let mut i = 0;
    while i < config.subnets.len() {
        let p = config.subnets[i];
        if p.pool >= config.pools.len() {
            return false;
        }
        if !param_sound(config.values, p.code, p.value) {
            return false;
        }
        i += 1;
    }
    true
}

/// Whether `text` holds no NUL octet.
fn no_nul(text: &[u8]) -> bool {
    let mut i = 0;
    while i < text.len() {
        if text[i] == 0 {
            return false;
        }
        i += 1;
    }
    true
}

/// The boot fields: text the encoder takes (RFC 2131 Table 1).
fn boot_sound(config: Config<'_>) -> bool {
    if config.server_name.len() > 63 {
        return false;
    }
    if config.boot_file.len() > 127 {
        return false;
    }
    if !no_nul(config.server_name) {
        return false;
    }
    no_nul(config.boot_file)
}

/// The scalar settings.
fn settings_sound(config: Config<'_>) -> bool {
    if !lease_sound(config.default_lease) {
        return false;
    }
    if !lease_sound(config.maximum_lease) {
        return false;
    }
    if !crate::dur_le(config.default_lease, config.maximum_lease) {
        return false;
    }
    if config.offer_hold_ms > crate::LIMIT {
        return false;
    }
    if config.client_id_bytes_max > 255 {
        return false;
    }
    if config.host.keepalive_interval_seconds < 7200 {
        return false;
    }
    match config.decline_probation_s {
        Some(s) => s <= crate::LIMIT,
        None => true,
    }
}

/// Whether an option 43 value meets RFC 2132 section 8.4 for `items`: with
/// several items, it is encapsulated vendor-specific options. Every other
/// code passes.
pub(super) fn vendor_value_sound(items: VendorItems, code: u8, value: &[u8]) -> bool {
    if code != 43 {
        return true;
    }
    match items {
        VendorItems::One => true,
        VendorItems::Several => dhcp::encapsulated(value),
    }
}

/// Every explicit default's option 43 value sound for `items`.
fn explicit_vendor(arena: &[u8], items: VendorItems, rows: &[Param]) -> bool {
    let mut i = 0;
    while i < rows.len() {
        let p = rows[i];
        if !vendor_value_sound(items, p.code, octets(arena, p.value)) {
            return false;
        }
        i += 1;
    }
    true
}

/// Every client parameter's option 43 value sound for `items`.
fn clients_vendor(arena: &[u8], items: VendorItems, rows: &[ClientParam]) -> bool {
    let mut i = 0;
    while i < rows.len() {
        let p = rows[i];
        if !vendor_value_sound(items, p.code, octets(arena, p.value)) {
            return false;
        }
        i += 1;
    }
    true
}

/// Every class parameter in an option RFC 2132 defines, its option 43
/// value sound for `items`. RFC 2132 section 9.13: "Servers that respond
/// SHOULD only use option 43 to return the vendor-specific information to
/// the client": a class row in a code RFC 2132 gives no meaning would
/// return the class's vendor-specific information outside option 43.
fn classes_vendor(arena: &[u8], items: VendorItems, rows: &[ClassParam]) -> bool {
    let mut i = 0;
    while i < rows.len() {
        let p = rows[i];
        if !dhcp::option_defined(p.code) {
            return false;
        }
        if !vendor_value_sound(items, p.code, octets(arena, p.value)) {
            return false;
        }
        i += 1;
    }
    true
}

/// Every subnet parameter's option 43 value sound for `items`.
fn subnets_vendor(arena: &[u8], items: VendorItems, rows: &[SubnetParam]) -> bool {
    let mut i = 0;
    while i < rows.len() {
        let p = rows[i];
        if !vendor_value_sound(items, p.code, octets(arena, p.value)) {
            return false;
        }
        i += 1;
    }
    true
}

/// The vendor rules of RFC 2132 sections 8.4 and 9.13 on every parameter
/// table, whose spans [`sound`] has already found inside `values`.
fn vendor_sound(config: Config<'_>) -> bool {
    let items = config.vendor_items;
    if !explicit_vendor(config.values, items, config.explicit) {
        return false;
    }
    if !clients_vendor(config.values, items, config.clients) {
        return false;
    }
    if !classes_vendor(config.values, items, config.classes) {
        return false;
    }
    subnets_vendor(config.values, items, config.subnets)
}

/// Whether `config` is one the server runs on.
pub(super) fn sound(config: Config<'_>) -> bool {
    if !pools_sound(config.pools) {
        return false;
    }
    if !settings_sound(config) {
        return false;
    }
    if !boot_sound(config) {
        return false;
    }
    if !explicit_sound(config) {
        return false;
    }
    if !clients_sound(config) {
        return false;
    }
    if !classes_sound(config) {
        return false;
    }
    if !subnets_sound(config) {
        return false;
    }
    if !vendor_sound(config) {
        return false;
    }
    super::budget::fits(config)
}
