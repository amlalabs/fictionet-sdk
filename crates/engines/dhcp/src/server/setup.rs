//! What a program sets on a [`Builder`](super::Builder), and its copy in the
//! memory of the server.

use core::net::Ipv4Addr;

use fictionet_core::{Address, Cidr};

use super::builder::{BuildError, PoolError, TextError};
use super::config::{
    Authority, ClassParamRow, ClientParamRow, KeyKind, KeySpan, ParamRow, PoolRow, Rules, Span,
    SubnetParamRow,
};
use super::{Binding, Declined};
use crate::builder::{KEEPALIVE_LEAST_S, LEASE_MOST_S};
use crate::setup::{TimeSpan, write};
use crate::{Codes, Duration, Hardware, HostContext, LIMIT, LeaseTime};

/// The addresses to lease on one subnet, and the server's own there.
#[derive(Clone, Copy, Debug)]
pub struct Pool {
    /// The subnet: IPv4, and on no other pool's. The bits after the prefix
    /// are not read.
    pub network: Cidr,
    /// The server's own address for this subnet's clients: its 'server
    /// identifier', and the IP source of every reply to them (RFC 2131
    /// section 4.1). For a subnet behind a relay agent, the address of the
    /// interface that the relayed messages come in on.
    pub server_address: Ipv4Addr,
    /// The first address to lease.
    pub first: Ipv4Addr,
    /// The last address to lease.
    pub last: Ipv4Addr,
    /// Whether the server may extend leases of these addresses.
    pub authority: Authority,
    /// When clients renew their lease (T1, RFC 2132 section 9.11). A part of a
    /// second counts as a whole one. `None`: after about half of the lease.
    pub renewal_time: Option<LeaseTime>,
    /// When clients ask any server to extend their lease (T2, RFC 2132
    /// section 9.12). A part of a second counts as a whole one. `None`: after
    /// about seven eighths of the lease.
    pub rebinding_time: Option<LeaseTime>,
}

/// An option of every client, for [`Builder::parameters`](super::Builder::parameters).
#[derive(Clone, Copy, Debug)]
pub struct Param<'a> {
    pub code: u8,
    /// The octets of the option, as RFC 2132 gives them for `code`.
    pub value: &'a [u8],
}

/// An option of the clients on one subnet, for
/// [`Builder::subnet_parameters`](super::Builder::subnet_parameters).
#[derive(Clone, Copy, Debug)]
pub struct SubnetParam<'a> {
    /// The subnet, as an index into the pools.
    pub pool: usize,
    pub code: u8,
    /// The octets of the option, as RFC 2132 gives them for `code`.
    pub value: &'a [u8],
}

/// An option of the clients of one vendor class, for
/// [`Builder::class_parameters`](super::Builder::class_parameters).
#[derive(Clone, Copy, Debug)]
pub struct ClassParam<'a> {
    /// The vendor class identifier (option 60) of these clients, octet for
    /// octet.
    pub class: &'a [u8],
    pub code: u8,
    /// The octets of the option, as RFC 2132 gives them for `code`.
    pub value: &'a [u8],
}

/// An option of one client on one subnet, for
/// [`Builder::client_parameters`](super::Builder::client_parameters).
#[derive(Clone, Copy, Debug)]
pub struct ClientParam<'a> {
    /// The subnet, as an index into the pools.
    pub pool: usize,
    pub client: ClientKey<'a>,
    pub code: u8,
    /// The octets of the option, as RFC 2132 gives them for `code`.
    pub value: &'a [u8],
}

/// How the server knows a client (RFC 2131 section 4.2).
#[derive(Clone, Copy, Debug)]
pub enum ClientKey<'a> {
    /// By the client identifier it sends (option 61).
    Id(&'a [u8]),
    /// By its hardware address, when it sends no client identifier.
    Hardware(Hardware<'a>),
}

impl ClientKey<'_> {
    const fn length(self) -> usize {
        match self {
            Self::Id(id) => id.len(),
            Self::Hardware(hardware) => hardware.length(),
        }
    }
}

/// The settings, by the names of the builder's methods.
#[derive(Clone, Copy, Debug)]
pub(super) struct Settings<'a> {
    pub pools: &'a [Pool],
    /// `None`: no end.
    pub default_lease: Option<TimeSpan>,
    /// `None`: no end.
    pub maximum_lease: Option<TimeSpan>,
    pub honors_requested_lease: bool,
    pub offer_hold: TimeSpan,
    pub decline_probation: Option<TimeSpan>,
    pub client_id_bytes: usize,
    pub clients_per_hardware: usize,
    pub client_parameters: &'a [ClientParam<'a>],
    pub class_parameters: &'a [ClassParam<'a>],
    pub subnet_parameters: &'a [SubnetParam<'a>],
    pub parameters: &'a [Param<'a>],
    pub recognized: &'a [u8],
    pub host: HostContext,
    pub several_vendor_items: bool,
    pub unicasts_unconfigured: bool,
    pub boot_server: Ipv4Addr,
    pub server_name: &'a [u8],
    pub boot_file: &'a [u8],
    pub bindings: &'a [Binding],
    pub declined: &'a [Declined],
}

/// The octets of the rows from `from` to before `to`, at most the largest
/// count. Each halves the range: Aeneas has no form for a loop over a list of
/// lists, and a constant function calls no trait.
macro_rules! octets_of {
    ($name:ident, $row:ident, |$x:ident| $octets:expr) => {
        const fn $name(rows: &[$row<'_>], from: usize, to: usize) -> usize {
            if from >= to {
                return 0;
            }
            if to - from == 1 {
                let $x = rows[from];
                return $octets;
            }
            let middle = from + (to - from) / 2;
            $name(rows, from, middle).saturating_add($name(rows, middle, to))
        }
    };
}

octets_of!(param_octets, Param, |row| row.value.len());
octets_of!(subnet_octets, SubnetParam, |row| row.value.len());
octets_of!(class_octets, ClassParam, |row| {
    row.class.len().saturating_add(row.value.len())
});
octets_of!(client_octets, ClientParam, |row| {
    row.client.length().saturating_add(row.value.len())
});

/// The most octets of 'sname' and of 'file', less the NUL that ends them (RFC
/// 2131 section 2).
const SERVER_NAME_MOST: usize = 63;
const BOOT_FILE_MOST: usize = 127;
/// The most octets of a client identifier: those of one option.
const CLIENT_ID_MOST: usize = 255;

impl Settings<'_> {
    /// The octets of every list, at most the largest count, which no memory
    /// has.
    pub const fn octets(&self) -> usize {
        let (all, subnets) = (self.parameters, self.subnet_parameters);
        let (classes, clients) = (self.class_parameters, self.client_parameters);
        let mut sum = self.server_name.len().saturating_add(self.boot_file.len());
        sum = sum.saturating_add(param_octets(all, 0, all.len()));
        sum = sum.saturating_add(client_octets(clients, 0, clients.len()));
        sum = sum.saturating_add(class_octets(classes, 0, classes.len()));
        sum.saturating_add(subnet_octets(subnets, 0, subnets.len()))
    }

    /// The settings that are no lists, each when it is one a server can have.
    /// 'sname' and 'file' go first in the table of octets.
    pub fn rules(&self) -> Result<Rules, BuildError> {
        let least = 1;
        let most = LEASE_MOST_S;
        let default_lease = match given(self.default_lease) {
            Ok(lease) => lease,
            Err(seconds) => {
                return Err(BuildError::DefaultLease {
                    seconds,
                    least,
                    most,
                });
            }
        };
        let maximum_lease = match given(self.maximum_lease) {
            Ok(lease) => lease,
            Err(seconds) => {
                return Err(BuildError::MaximumLease {
                    seconds,
                    least,
                    most,
                });
            }
        };
        if !crate::dur_le(default_lease, maximum_lease) {
            return Err(BuildError::DefaultPastMaximum);
        }
        let Some(offer_hold_ms) = self.offer_hold.milliseconds() else {
            return Err(BuildError::OfferHold {
                seconds: self.offer_hold.seconds,
                most: LIMIT / 1000,
            });
        };
        let decline_probation_s = probation(self.decline_probation)?;
        if self.client_id_bytes > CLIENT_ID_MOST {
            return Err(BuildError::ClientIdBytes {
                bytes: self.client_id_bytes,
                most: CLIENT_ID_MOST,
            });
        }
        let seconds = self.host.keepalive_interval_seconds;
        if seconds < KEEPALIVE_LEAST_S {
            return Err(BuildError::KeepaliveInterval {
                seconds,
                least: KEEPALIVE_LEAST_S,
            });
        }
        if let Err(error) = text(self.server_name, SERVER_NAME_MOST) {
            return Err(BuildError::ServerName(error));
        }
        if let Err(error) = text(self.boot_file, BOOT_FILE_MOST) {
            return Err(BuildError::BootFile(error));
        }
        Ok(Rules {
            recognized: codes(self.recognized),
            host: self.host,
            default_lease,
            maximum_lease,
            honors_requested_lease: self.honors_requested_lease,
            offer_hold_ms,
            decline_probation_s,
            unicasts_unconfigured: self.unicasts_unconfigured,
            boot_server: self.boot_server.to_bits(),
            server_name: Span {
                start: 0,
                length: self.server_name.len(),
            },
            boot_file: Span {
                start: self.server_name.len(),
                length: self.boot_file.len(),
            },
            client_id_bytes: self.client_id_bytes,
            clients_per_hardware: self.clients_per_hardware,
            several_vendor_items: self.several_vendor_items,
        })
    }

    /// Writes every list to its table, and the octets they hold to `values`,
    /// one after the other. The tables are as long as the builder's layout
    /// says.
    pub fn keep(
        &self,
        pools: &mut [PoolRow],
        values: &mut [u8],
        parameters: &mut [ParamRow],
        client_parameters: &mut [ClientParamRow],
        class_parameters: &mut [ClassParamRow],
        subnet_parameters: &mut [SubnetParamRow],
    ) -> Result<(), BuildError> {
        keep_pools(self.pools, pools)?;
        let (_, at) = write(self.server_name, values, 0);
        let (_, at) = write(self.boot_file, values, at);
        let at = keep_each(self.parameters, parameters, values, at);
        let at = keep_each(self.client_parameters, client_parameters, values, at);
        let at = keep_each(self.class_parameters, class_parameters, values, at);
        keep_each(self.subnet_parameters, subnet_parameters, values, at);
        Ok(())
    }
}

fn keep_pools(pools: &[Pool], rows: &mut [PoolRow]) -> Result<(), BuildError> {
    let mut i = 0;
    while i < pools.len() {
        match pools[i].row() {
            Ok(row) => rows[i] = row,
            Err(error) => return Err(BuildError::Pool { pool: i, error }),
        }
        i += 1;
    }
    Ok(())
}

impl Pool {
    fn row(&self) -> Result<PoolRow, PoolError> {
        let Address::V4(network) = self.network.address() else {
            return Err(PoolError::Ipv6);
        };
        let mask = mask(self.network.length());
        let renewal_time = match timer(self.renewal_time) {
            Ok(time) => time,
            Err(seconds) => {
                let most = LEASE_MOST_S;
                return Err(PoolError::RenewalTime { seconds, most });
            }
        };
        let rebinding_time = match timer(self.rebinding_time) {
            Ok(time) => time,
            Err(seconds) => {
                let most = LEASE_MOST_S;
                return Err(PoolError::RebindingTime { seconds, most });
            }
        };
        Ok(PoolRow {
            network: u32::from_be_bytes(network) & mask,
            mask,
            server_address: self.server_address.to_bits(),
            first: self.first.to_bits(),
            last: self.last.to_bits(),
            authority: self.authority,
            renewal_time,
            rebinding_time,
        })
    }
}

/// The mask of a prefix of at most 32 bits.
const fn mask(length: u8) -> u32 {
    if length == 0 {
        0
    } else {
        u32::MAX << (32 - length as u32)
    }
}

fn timer(time: Option<LeaseTime>) -> Result<Option<Duration>, u64> {
    match time {
        None => Ok(None),
        Some(time) => match time.carried() {
            Ok(time) => Ok(Some(time)),
            Err(seconds) => Err(seconds),
        },
    }
}

/// A row of a list, and its copy whose octets are in the table of them.
trait Row {
    type Kept;

    /// Writes the octets to `values` from `at`: the copy, and where the next
    /// goes.
    fn keep(&self, values: &mut [u8], at: usize) -> (Self::Kept, usize);
}

impl Row for Param<'_> {
    type Kept = ParamRow;

    fn keep(&self, values: &mut [u8], at: usize) -> (ParamRow, usize) {
        let code = self.code;
        let (value, at) = write(self.value, values, at);
        (ParamRow { code, value }, at)
    }
}

impl Row for SubnetParam<'_> {
    type Kept = SubnetParamRow;

    fn keep(&self, values: &mut [u8], at: usize) -> (SubnetParamRow, usize) {
        let (pool, code) = (self.pool, self.code);
        let (value, at) = write(self.value, values, at);
        (SubnetParamRow { pool, code, value }, at)
    }
}

impl Row for ClassParam<'_> {
    type Kept = ClassParamRow;

    fn keep(&self, values: &mut [u8], at: usize) -> (ClassParamRow, usize) {
        let code = self.code;
        let (class, at) = write(self.class, values, at);
        let (value, at) = write(self.value, values, at);
        (ClassParamRow { class, code, value }, at)
    }
}

impl Row for ClientParam<'_> {
    type Kept = ClientParamRow;

    fn keep(&self, values: &mut [u8], at: usize) -> (ClientParamRow, usize) {
        let (pool, client, code) = (self.pool, self.client, self.code);
        let (kind, htype, (octets, at)) = match client {
            ClientKey::Id(id) => (KeyKind::ClientId, 0, write(id, values, at)),
            ClientKey::Hardware(Hardware::Ethernet(address)) => {
                (KeyKind::Hardware, 1, write(&address, values, at))
            }
            ClientKey::Hardware(Hardware::Other { kind, address }) => {
                (KeyKind::Hardware, kind, write(address, values, at))
            }
        };
        let key = KeySpan {
            kind,
            htype,
            octets,
        };
        let (value, at) = write(self.value, values, at);
        let row = ClientParamRow {
            pool,
            key,
            code,
            value,
        };
        (row, at)
    }
}

/// Writes a copy of each row to `rows` and its octets to `values` from `at`:
/// where the next go.
fn keep_each<T: Row>(list: &[T], rows: &mut [T::Kept], values: &mut [u8], at: usize) -> usize {
    let mut at = at;
    let mut i = 0;
    while i < list.len() {
        (rows[i], at) = list[i].keep(values, at);
        i += 1;
    }
    at
}

/// How many addresses the pools lease, `first` to `last` of each, or 2^32
/// when that is more: no list of distinct addresses is longer.
pub(super) const fn pool_addresses(pools: &[Pool]) -> u64 {
    let mut total: u64 = 0;
    let mut i = 0;
    while i < pools.len() {
        let (first, last) = (pools[i].first.to_bits(), pools[i].last.to_bits());
        if first <= last {
            total += (last - first) as u64 + 1;
        }
        if total >= ADDRESSES {
            return ADDRESSES;
        }
        i += 1;
    }
    total
}

/// 2^32: the number of IPv4 addresses.
const ADDRESSES: u64 = 4_294_967_296;

/// A lease the server gives, or the seconds of one that is too short or too
/// long.
const fn given(lease: Option<TimeSpan>) -> Result<Duration, u64> {
    match lease {
        Some(span) => match span.carried() {
            Ok(Duration::Seconds(0)) => Err(0),
            carried => carried,
        },
        None => Ok(Duration::Infinity),
    }
}

fn probation(wait: Option<TimeSpan>) -> Result<Option<u64>, BuildError> {
    let Some(wait) = wait else {
        return Ok(None);
    };
    match wait.whole_seconds() {
        Some(seconds) => Ok(Some(seconds as u64)),
        None => Err(BuildError::DeclineProbation {
            seconds: wait.seconds,
            most: u32::MAX,
        }),
    }
}

/// Text that the encoder takes (RFC 2131 Table 1).
fn text(x: &[u8], most: usize) -> Result<(), TextError> {
    if x.len() > most {
        return Err(TextError::Long {
            octets: x.len(),
            most,
        });
    }
    let mut i = 0;
    while i < x.len() {
        if x[i] == 0 {
            return Err(TextError::Nul);
        }
        i += 1;
    }
    Ok(())
}

fn codes(list: &[u8]) -> Codes {
    let mut codes = Codes::NONE;
    let mut i = 0;
    while i < list.len() {
        codes.add(list[i]);
        i += 1;
    }
    codes
}
