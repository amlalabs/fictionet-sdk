//! The rows of the settings as the server keeps them, and the tests
//! [`Builder::build_in`](super::Builder::build_in) puts them to: pools on
//! disjoint subnets with usable addresses, option values that meet RFC 2132
//! (with the vendor rules of sections 8.4 and 9.13), and a worst-case
//! DHCPACK to a DHCPINFORM that fits the 576 octets every client takes (RFC
//! 2131 section 2), so the server always has an answer to a DHCPINFORM that
//! carries every parameter the rules select.
//!
//! Every option value and every identifier is a span of the `values` table.

use fictionet_proto_dhcp::dhcp;

use super::builder::{BuildError, ParameterError, ParameterList, PoolError};
use crate::builder::HARDWARE_MOST;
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

/// `length` octets of a table of octets, from `start`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Span {
    pub start: usize,
    pub length: usize,
}

impl Span {
    pub(super) const EMPTY: Self = Self {
        start: 0,
        length: 0,
    };
}

/// How a client is identified (`ClientKey`, RFC 2131 section 4.2).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum KeyKind {
    /// Option 61, 'client identifier'.
    ClientId,
    /// 'htype' and 'chaddr', when the client sends no option 61.
    Hardware,
}

/// A client identity in `values`.
#[derive(Clone, Copy, Debug)]
pub(super) struct KeySpan {
    pub kind: KeyKind,
    /// 'htype', 0 for a client identifier.
    pub htype: u8,
    pub octets: Span,
}

/// A [`Pool`](super::Pool) as the server keeps it (RFC 2131 section 4.3.1,
/// `pool`, `subnetOf`, `subnetMask`, `reachable`).
#[derive(Clone, Copy, Debug)]
pub struct PoolRow {
    /// The subnet number: `network & mask == network`.
    pub(super) network: u32,
    /// The subnet mask, contiguous ones.
    pub(super) mask: u32,
    pub(super) server_address: u32,
    pub(super) first: u32,
    pub(super) last: u32,
    pub(super) authority: Authority,
    pub(super) renewal_time: Option<Duration>,
    pub(super) rebinding_time: Option<Duration>,
}

impl PoolRow {
    /// The value of a row not yet written.
    pub const EMPTY: Self = Self {
        network: 0,
        mask: 0,
        server_address: 0,
        first: 0,
        last: 0,
        authority: Authority::Extends,
        renewal_time: None,
        rebinding_time: None,
    };
}

/// A [`Param`](super::Param) as the server keeps it.
#[derive(Clone, Copy, Debug)]
pub struct ParamRow {
    pub(super) code: u8,
    pub(super) value: Span,
}

impl ParamRow {
    /// The value of a row not yet written.
    pub const EMPTY: Self = Self {
        code: 0,
        value: Span::EMPTY,
    };
}

/// A [`SubnetParam`](super::SubnetParam) as the server keeps it.
#[derive(Clone, Copy, Debug)]
pub struct SubnetParamRow {
    pub(super) pool: usize,
    pub(super) code: u8,
    pub(super) value: Span,
}

impl SubnetParamRow {
    /// The value of a row not yet written.
    pub const EMPTY: Self = Self {
        pool: 0,
        code: 0,
        value: Span::EMPTY,
    };
}

/// A [`ClassParam`](super::ClassParam) as the server keeps it.
#[derive(Clone, Copy, Debug)]
pub struct ClassParamRow {
    pub(super) class: Span,
    pub(super) code: u8,
    pub(super) value: Span,
}

impl ClassParamRow {
    /// The value of a row not yet written.
    pub const EMPTY: Self = Self {
        class: Span::EMPTY,
        code: 0,
        value: Span::EMPTY,
    };
}

/// A [`ClientParam`](super::ClientParam) as the server keeps it.
#[derive(Clone, Copy, Debug)]
pub struct ClientParamRow {
    pub(super) pool: usize,
    pub(super) key: KeySpan,
    pub(super) code: u8,
    pub(super) value: Span,
}

impl ClientParamRow {
    /// The value of a row not yet written.
    pub const EMPTY: Self = Self {
        pool: 0,
        key: KeySpan {
            kind: KeyKind::ClientId,
            htype: 0,
            octets: Span::EMPTY,
        },
        code: 0,
        value: Span::EMPTY,
    };
}

/// The settings that are no lists, by the names of the builder's methods.
#[derive(Clone, Copy, Debug)]
pub(super) struct Rules {
    pub recognized: Codes,
    pub host: HostContext,
    /// At least a second, and at most `maximum_lease`.
    pub default_lease: Duration,
    pub maximum_lease: Duration,
    pub honors_requested_lease: bool,
    /// At most [`LIMIT`](crate::LIMIT).
    pub offer_hold_ms: u64,
    /// At most `u32::MAX`. `None`: never used again.
    pub decline_probation_s: Option<u64>,
    pub unicasts_unconfigured: bool,
    pub boot_server: u32,
    /// At most 63 octets with no NUL.
    pub server_name: Span,
    /// At most 127 octets with no NUL.
    pub boot_file: Span,
    /// At most 255.
    pub client_id_bytes: usize,
    pub clients_per_hardware: usize,
    pub several_vendor_items: bool,
}

/// The settings (`Dhcp.ServerConfig`), borrowed from the server's memory.
#[derive(Clone, Copy, Debug)]
pub(super) struct Config<'c> {
    pub pools: &'c [PoolRow],
    /// The octets every span points into.
    pub values: &'c [u8],
    pub explicit: &'c [ParamRow],
    pub clients: &'c [ClientParamRow],
    pub classes: &'c [ClassParamRow],
    pub subnets: &'c [SubnetParamRow],
    pub rules: Rules,
}

/// The octets of `span` in `arena`.
pub(super) fn octets(arena: &[u8], span: Span) -> &[u8] {
    &arena[span.start..span.start + span.length]
}

/// `onSubnet`'s pool test: `address` is on the subnet of `pool`.
pub(super) const fn on_pool(pool: &PoolRow, address: u32) -> bool {
    (address & pool.mask) == pool.network
}

/// The first pool whose subnet holds `address` (`subnetOf`'s pool).
pub(super) fn pool_of(pools: &[PoolRow], address: u32) -> Option<usize> {
    let mut i = 0;
    while i < pools.len() {
        if on_pool(&pools[i], address) {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// The first pool that leases `address` (`ServerConfig.pool`: `first` to
/// `last` of a pool).
fn leasing(pools: &[PoolRow], address: u32) -> Option<usize> {
    let mut i = 0;
    while i < pools.len() {
        let p = pools[i];
        if (p.first <= address) & (address <= p.last) {
            return Some(i);
        }
        i += 1;
    }
    None
}

/// Whether some pool leases `address`.
pub(super) fn leased(pools: &[PoolRow], address: u32) -> bool {
    leasing(pools, address).is_some()
}

/// Whether `address` is one of the server's own (`self`).
pub(super) fn own_address(pools: &[PoolRow], address: u32) -> bool {
    let mut i = 0;
    while i < pools.len() {
        if pools[i].server_address == address {
            return true;
        }
        i += 1;
    }
    false
}

/// One pool by itself: the server's address one a host may have, and every
/// leased address on the subnet and usable under its mask (RFC 1122 section
/// 3.2.1.3). They are all usable when the first and the last are: usability
/// under one mask excludes only the subnet's first and last addresses.
fn pool_sound(pool: &PoolRow) -> Result<(), PoolError> {
    if !crate::host_address(pool.server_address) {
        return Err(PoolError::ServerAddress);
    }
    if pool.first > pool.last {
        return Err(PoolError::Range);
    }
    if !on_pool(pool, pool.first) {
        return Err(PoolError::Range);
    }
    if !on_pool(pool, pool.last) {
        return Err(PoolError::Range);
    }
    if !crate::usable(pool.first, Some(pool.mask)) {
        return Err(PoolError::Range);
    }
    if !crate::usable(pool.last, Some(pool.mask)) {
        return Err(PoolError::Range);
    }
    Ok(())
}

/// Whether two pools share an address.
const fn overlap(a: &PoolRow, b: &PoolRow) -> bool {
    ((a.network & b.mask) == b.network) | ((b.network & a.mask) == a.network)
}

/// The first pool after pool `i` that overlaps it.
fn overlaps_later(pools: &[PoolRow], i: usize) -> Option<usize> {
    let mut j = i + 1;
    while j < pools.len() {
        if overlap(&pools[i], &pools[j]) {
            return Some(j);
        }
        j += 1;
    }
    None
}

/// Every pool sound, no two on overlapping subnets, and no server address
/// one a pool leases: the server's own address is always in use, and RFC
/// 2131 section 1.6 asks the server to "Guarantee that any specific network
/// address will not be in use by more than one DHCP client at a time".
fn pools_sound(pools: &[PoolRow]) -> Result<(), BuildError> {
    let mut i = 0;
    while i < pools.len() {
        if let Err(error) = pool_sound(&pools[i]) {
            return Err(BuildError::Pool { pool: i, error });
        }
        if let Some(pool) = overlaps_later(pools, i) {
            let error = PoolError::Overlaps { pool };
            return Err(BuildError::Pool { pool: i, error });
        }
        if let Some(pool) = leasing(pools, pools[i].server_address) {
            let error = PoolError::LeasesServerAddress { pool: i };
            return Err(BuildError::Pool { pool, error });
        }
        i += 1;
    }
    Ok(())
}

/// Whether an option 43 value meets RFC 2132 section 8.4: "If a vendor
/// potentially encodes more than one item of information in this option,
/// then the vendor SHOULD encode the option using "Encapsulated
/// vendor-specific options"". Every other code passes.
pub(super) fn vendor_value_sound(several: bool, code: u8, value: &[u8]) -> bool {
    if (code != 43) | !several {
        return true;
    }
    dhcp::encapsulated(value)
}

/// A configured parameter: a configuration code, and a value of at most 255
/// octets that meets RFC 2132, with its section 8.4 for option 43.
fn param_sound(config: Config<'_>, code: u8, value: Span) -> Result<(), ParameterError> {
    if !crate::configuration_code(code) {
        return Err(ParameterError::Code);
    }
    if value.length > PARAMETER_MOST {
        return Err(ParameterError::Long {
            octets: value.length,
            most: PARAMETER_MOST,
        });
    }
    let value = octets(config.values, value);
    if !dhcp::option_valid(code, value) {
        return Err(ParameterError::Value);
    }
    if !vendor_value_sound(config.rules.several_vendor_items, code, value) {
        return Err(ParameterError::VendorItems);
    }
    Ok(())
}

/// The most octets of one option (RFC 2132 section 2).
const PARAMETER_MOST: usize = 255;

/// Every explicit default sound.
fn explicit_sound(config: Config<'_>) -> Result<(), BuildError> {
    let mut row = 0;
    while row < config.explicit.len() {
        let p = config.explicit[row];
        if let Err(error) = param_sound(config, p.code, p.value) {
            let list = ParameterList::All;
            return Err(BuildError::Parameter { list, row, error });
        }
        row += 1;
    }
    Ok(())
}

/// Every subnet parameter sound and on a pool.
fn subnets_sound(config: Config<'_>) -> Result<(), BuildError> {
    let mut row = 0;
    while row < config.subnets.len() {
        let p = config.subnets[row];
        if let Err(error) = subnet_sound(config, p) {
            let list = ParameterList::Subnet;
            return Err(BuildError::Parameter { list, row, error });
        }
        row += 1;
    }
    Ok(())
}

fn subnet_sound(config: Config<'_>, p: SubnetParamRow) -> Result<(), ParameterError> {
    if p.pool >= config.pools.len() {
        return Err(ParameterError::Pool);
    }
    param_sound(config, p.code, p.value)
}

/// Every class parameter sound.
fn classes_sound(config: Config<'_>) -> Result<(), BuildError> {
    let mut row = 0;
    while row < config.classes.len() {
        let p = config.classes[row];
        if let Err(error) = class_sound(config, p) {
            let list = ParameterList::Class;
            return Err(BuildError::Parameter { list, row, error });
        }
        row += 1;
    }
    Ok(())
}

/// A class parameter in an option RFC 2132 defines. RFC 2132 section 9.13:
/// "Servers that respond SHOULD only use option 43 to return the
/// vendor-specific information to the client": a class row in a code RFC 2132
/// gives no meaning would return the class's vendor-specific information
/// outside option 43.
fn class_sound(config: Config<'_>, p: ClassParamRow) -> Result<(), ParameterError> {
    if !dhcp::option_defined(p.code) {
        return Err(ParameterError::Code);
    }
    param_sound(config, p.code, p.value)
}

/// Every client parameter sound, on a pool, and of a client whose messages
/// the server answers.
fn clients_sound(config: Config<'_>) -> Result<(), BuildError> {
    let mut row = 0;
    while row < config.clients.len() {
        let p = config.clients[row];
        if let Err(error) = client_sound(config, p) {
            let list = ParameterList::Client;
            return Err(BuildError::Parameter { list, row, error });
        }
        row += 1;
    }
    Ok(())
}

fn client_sound(config: Config<'_>, p: ClientParamRow) -> Result<(), ParameterError> {
    if p.pool >= config.pools.len() {
        return Err(ParameterError::Pool);
    }
    let most = match p.key.kind {
        KeyKind::ClientId => config.rules.client_id_bytes,
        KeyKind::Hardware => HARDWARE_MOST,
    };
    if p.key.octets.length > most {
        return Err(ParameterError::Client);
    }
    param_sound(config, p.code, p.value)
}

/// Whether the server runs on `config`.
pub(super) fn sound(config: Config<'_>) -> Result<(), BuildError> {
    pools_sound(config.pools)?;
    explicit_sound(config)?;
    clients_sound(config)?;
    classes_sound(config)?;
    subnets_sound(config)?;
    super::budget::fits(config)
}
