//! How a [`Server`] is made: [`Builder`], from [`Server::builder`].

use core::alloc::Allocator;
use core::error::Error;
use core::fmt;
use core::net::Ipv4Addr;
use core::time;

use fictionet_block::{Borrowed, DEFAULT_ALLOCATOR, DefaultAllocator};
use fictionet_core::Time;

use super::setup::{ClassParam, ClientParam, Param, Pool, Settings, SubnetParam, pool_addresses};
use super::{
    Arenas, Binding, Declined, JOINED_BYTES, Kept, Limits, Memory, Owned, Server, State, config,
    owned,
};
use crate::setup::TimeSpan;
use crate::{HostContext, LIMIT, LeaseTime};

/// How long each part of the [`Arenas`] is, from [`Builder::layout`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Layout {
    pub bindings: usize,
    pub offers: usize,
    pub declined: usize,
    pub places: usize,
    pub joined: usize,
    pub pools: usize,
    pub values: usize,
    pub parameters: usize,
    pub client_parameters: usize,
    pub class_parameters: usize,
    pub subnet_parameters: usize,
}

/// A server to make, from [`Server::builder`].
///
/// Each method is an optional setting. [`build`](Self::build) then makes the
/// server on memory from an allocator, [`build_in`](Self::build_in) in memory
/// you declare.
///
/// ```
/// use std::net::Ipv4Addr;
///
/// use fictionet_core::{Address, Cidr, Time};
/// use fictionet_engine_dhcp::server::{Authority, Limits, Pool, Server, SubnetParam};
///
/// # fn main() -> Result<(), Box<dyn std::error::Error>> {
/// let pools = [Pool {
///     network: Cidr::new(Address::V4([192, 0, 2, 0]), 24)?,
///     server_address: Ipv4Addr::new(192, 0, 2, 1),
///     first: Ipv4Addr::new(192, 0, 2, 10),
///     last: Ipv4Addr::new(192, 0, 2, 20),
///     authority: Authority::Extends,
///     renewal_time: None,
///     rebinding_time: None,
/// }];
/// let limits = Limits { leases: 11, offers: 11, declined: 2 };
/// let router = SubnetParam { pool: 0, code: 3, value: &[192, 0, 2, 1] };
/// let server = Server::builder(limits, &pools)
///     .subnet_parameters(&[router])
///     .build(Time(0))?;
/// # Ok(())
/// # }
/// ```
///
/// You never write the type parameter `A`: [`allocator`](Self::allocator) sets
/// it.
#[must_use = "a builder makes nothing until build or build_in"]
#[derive(Clone, Debug)]
pub struct Builder<'a, A = DefaultAllocator> {
    limits: Limits,
    settings: Settings<'a>,
    allocator: A,
}

const HOUR_S: u64 = 3600;

impl Server<Owned<Borrowed<'_>>> {
    /// Starts a server that leases the addresses of `pools`, with the default
    /// of every optional setting.
    pub const fn builder(limits: Limits, pools: &[Pool]) -> Builder<'_> {
        Builder {
            limits,
            settings: Settings {
                pools,
                default_lease: Some(TimeSpan {
                    seconds: 12 * HOUR_S,
                    nanoseconds: 0,
                }),
                maximum_lease: Some(TimeSpan {
                    seconds: 24 * HOUR_S,
                    nanoseconds: 0,
                }),
                honors_requested_lease: true,
                offer_hold: TimeSpan {
                    seconds: 120,
                    nanoseconds: 0,
                },
                decline_probation: Some(TimeSpan {
                    seconds: 24 * HOUR_S,
                    nanoseconds: 0,
                }),
                client_id_bytes: 64,
                clients_per_hardware: 4,
                client_parameters: &[],
                class_parameters: &[],
                subnet_parameters: &[],
                parameters: &[],
                recognized: &[],
                host: HostContext::STANDARD,
                several_vendor_items: false,
                unicasts_unconfigured: false,
                boot_server: Ipv4Addr::UNSPECIFIED,
                server_name: &[],
                boot_file: &[],
                bindings: &[],
                declined: &[],
            },
            allocator: DEFAULT_ALLOCATOR,
        }
    }
}

/// Settings. The server copies each list into its own memory.
///
/// An option that a client may have comes from the first of
/// [`client_parameters`](Self::client_parameters),
/// [`class_parameters`](Self::class_parameters),
/// [`subnet_parameters`](Self::subnet_parameters) and
/// [`parameters`](Self::parameters) that has it for this client, and from the
/// first such row there (RFC 2131 section 4.3.1).
impl<'a, A> Builder<'a, A> {
    /// The lease of a client that asks for none: at least a second. A part of
    /// a second counts as a whole one. By default 12 hours, as ISC dhcpd.
    pub const fn default_lease(mut self, lease: LeaseTime) -> Self {
        self.settings.default_lease = lease.span();
        self
    }

    /// The longest lease: a client that asks for a longer one gets this. It is
    /// no shorter than [`default_lease`](Self::default_lease). A part of a
    /// second counts as a whole one. By default 24 hours, as ISC dhcpd.
    pub const fn maximum_lease(mut self, lease: LeaseTime) -> Self {
        self.settings.maximum_lease = lease.span();
        self
    }

    /// Whether a client gets the lease it asks for. If not, every lease is the
    /// [`default_lease`](Self::default_lease). By default true.
    pub const fn honors_requested_lease(mut self, honors: bool) -> Self {
        self.settings.honors_requested_lease = honors;
        self
    }

    /// How long an offered address is held for its client, in milliseconds: a
    /// part of one counts as a whole one (RFC 2131 section 4.3.2). By default
    /// 2 minutes, as ISC dhcpd.
    pub const fn offer_hold(mut self, hold: time::Duration) -> Self {
        self.settings.offer_hold = TimeSpan::of(hold);
        self
    }

    /// After how long an address that a client declined may be leased again,
    /// in seconds: a part of one counts as a whole one. `None`: never. By
    /// default 24 hours, as ISC dhcpd and Kea.
    ///
    /// A client declines an address that it finds in use (RFC 2131 section
    /// 4.3.3).
    pub const fn decline_probation(mut self, wait: Option<time::Duration>) -> Self {
        self.settings.decline_probation = match wait {
            Some(wait) => Some(TimeSpan::of(wait)),
            None => None,
        };
        self
    }

    /// The longest client identifier the server keeps, in octets: at most 255.
    /// By default 64.
    ///
    /// A client with a longer one gets no offer, and is not told why. Raise
    /// this when your clients send longer ones. It costs no memory, but room
    /// in the reply: with 64 octets, 209 are left for parameters, with 255
    /// only 18.
    pub const fn client_id_bytes(mut self, most: usize) -> Self {
        self.settings.client_id_bytes = most;
        self
    }

    /// How many clients may have one hardware address, each with a client
    /// identifier of its own: so many hold offers at a time, and as many live
    /// leases. By default 4.
    ///
    /// A client over it gets no offer, and is not told why. Raise it when many
    /// virtual machines or containers share one address, and on links whose
    /// clients send none, such as InfiniBand (RFC 4390): those all count as
    /// one.
    pub const fn clients_per_hardware(mut self, most: usize) -> Self {
        self.settings.clients_per_hardware = most;
        self
    }

    /// The options of single clients. By default none.
    pub const fn client_parameters(mut self, rows: &'a [ClientParam<'a>]) -> Self {
        self.settings.client_parameters = rows;
        self
    }

    /// The options of the clients of a vendor class. By default none.
    pub const fn class_parameters(mut self, rows: &'a [ClassParam<'a>]) -> Self {
        self.settings.class_parameters = rows;
        self
    }

    /// The options of the clients on a subnet. By default none: a client gets
    /// the subnet mask of its pool.
    pub const fn subnet_parameters(mut self, rows: &'a [SubnetParam<'a>]) -> Self {
        self.settings.subnet_parameters = rows;
        self
    }

    /// The options of every client. By default none.
    pub const fn parameters(mut self, rows: &'a [Param<'a>]) -> Self {
        self.settings.parameters = rows;
        self
    }

    /// The options, by code, that a client gets the Host Requirements default
    /// of when no list has them (RFC 2131 section 4.3.1). By default none.
    pub const fn recognized(mut self, codes: &'a [u8]) -> Self {
        self.settings.recognized = codes;
        self
    }

    /// What decides the defaults of [`recognized`](Self::recognized). By
    /// default [`HostContext::STANDARD`].
    pub const fn host(mut self, host: HostContext) -> Self {
        self.settings.host = host;
        self
    }

    /// Whether your vendor-specific information (option 43) holds more than
    /// one item. Each value of it is then a list of encapsulated options (RFC
    /// 2132 section 8.4). By default false: a value is any octets.
    pub const fn several_vendor_items(mut self, several: bool) -> Self {
        self.settings.several_vendor_items = several;
        self
    }

    /// Whether you can send a datagram to an Ethernet address that does not
    /// answer ARP yet ([`Link::Hardware`](super::Link::Hardware)). By default
    /// false: a client without an address gets its reply by broadcast, which
    /// always arrives (RFC 2131 section 4.1).
    pub const fn unicasts_unconfigured(mut self, unicasts: bool) -> Self {
        self.settings.unicasts_unconfigured = unicasts;
        self
    }

    /// The server that a client boots from next, 'siaddr'. By default 0.0.0.0,
    /// which names none.
    pub const fn boot_server(mut self, address: Ipv4Addr) -> Self {
        self.settings.boot_server = address;
        self
    }

    /// The name of the boot server, 'sname': at most 63 octets, none of them
    /// zero. By default empty.
    pub const fn server_name(mut self, name: &'a [u8]) -> Self {
        self.settings.server_name = name;
        self
    }

    /// The file that a client boots from, 'file': at most 127 octets, none of
    /// them zero. By default empty.
    pub const fn boot_file(mut self, file: &'a [u8]) -> Self {
        self.settings.boot_file = file;
        self
    }

    /// The bindings you stored for an earlier server, which this one goes on
    /// with (RFC 2131 section 2.1). By default none.
    pub const fn bindings(mut self, rows: &'a [Binding]) -> Self {
        self.settings.bindings = rows;
        self
    }

    /// The declined addresses you stored for an earlier server. By default
    /// none.
    pub const fn declined(mut self, rows: &'a [Declined]) -> Self {
        self.settings.declined = rows;
        self
    }

    /// Takes the server's memory from an allocator of yours, and gives it back
    /// when the server is dropped. Without this it is the global allocator.
    ///
    /// Each part holds a clone of `allocator`. If yours is large or has state
    /// of its own, pass a reference to it.
    pub fn allocator<A2: Allocator + Clone>(self, allocator: A2) -> Builder<'a, A2> {
        Builder {
            limits: self.limits,
            settings: self.settings,
            allocator,
        }
    }

    /// Makes the server, its clock at `now`, in milliseconds. The server takes
    /// all its memory here, and none later.
    ///
    /// After a restart, give a `now` on the clock of the stored
    /// [`bindings`](Self::bindings) (RFC 2131 section 3.3).
    ///
    /// # Errors
    ///
    /// - [`BuildError::Allocation`]: there is not enough memory. What the
    ///   allocator had granted has gone back to it.
    /// - The others name the setting that is wrong.
    pub fn build(self, now: Time) -> Result<Server<Owned<A>>, BuildError>
    where
        A: Allocator + Clone,
    {
        let layout = self.layout()?;
        match owned::arenas(&layout, &self.allocator) {
            Ok(arenas) => self.build_in(now, arenas),
            Err(_) => Err(BuildError::Allocation),
        }
    }

    /// How long each part of the memory is that [`build_in`](Self::build_in)
    /// takes, and [`build`](Self::build) asks for.
    ///
    /// Every address of every pool takes a row of `declined` and one of
    /// `places`.
    ///
    /// # Errors
    ///
    /// [`BuildError::TooLarge`].
    pub const fn layout(&self) -> Result<Layout, BuildError> {
        let settings = &self.settings;
        let addresses = pool_addresses(settings.pools);
        if addresses > usize::MAX as u64 {
            return Err(BuildError::TooLarge);
        }
        let addresses = addresses as usize;
        if self.limits.declined > usize::MAX - addresses {
            return Err(BuildError::TooLarge);
        }
        if settings.pools.len() > (usize::MAX - addresses) / 2 {
            return Err(BuildError::TooLarge);
        }
        let values = settings.octets();
        if values == usize::MAX {
            return Err(BuildError::TooLarge);
        }
        Ok(Layout {
            bindings: self.limits.leases,
            offers: self.limits.offers,
            declined: addresses + self.limits.declined,
            places: addresses + 2 * settings.pools.len(),
            joined: JOINED_BYTES,
            pools: settings.pools.len(),
            values,
            parameters: settings.parameters.len(),
            client_parameters: settings.client_parameters.len(),
            class_parameters: settings.class_parameters.len(),
            subnet_parameters: settings.subnet_parameters.len(),
        })
    }

    /// Makes the server in `arenas`, its clock at `now`. It allocates nothing.
    ///
    /// ```
    /// use std::net::Ipv4Addr;
    ///
    /// use fictionet_core::{Address, Cidr, Time};
    /// use fictionet_engine_dhcp::server::{
    ///     Arenas, Authority, Binding, BuildError, Builder, ClassParamRow, ClientParamRow, Declined,
    ///     Layout, Limits, Memory, Offer, ParamRow, Place, Pool, PoolRow, Server, SubnetParamRow,
    /// };
    ///
    /// const POOLS: [Pool; 1] = [Pool {
    ///     network: match Cidr::new(Address::V4([192, 0, 2, 0]), 24) {
    ///         Ok(network) => network,
    ///         Err(_) => panic!("a prefix has at most 32 bits"),
    ///     },
    ///     server_address: Ipv4Addr::new(192, 0, 2, 1),
    ///     first: Ipv4Addr::new(192, 0, 2, 10),
    ///     last: Ipv4Addr::new(192, 0, 2, 20),
    ///     authority: Authority::Extends,
    ///     renewal_time: None,
    ///     rebinding_time: None,
    /// }];
    /// const LIMITS: Limits = Limits { leases: 11, offers: 11, declined: 2 };
    /// const SERVER: Builder = Server::builder(LIMITS, &POOLS);
    /// const SIZE: Layout = match SERVER.layout() {
    ///     Ok(size) => size,
    ///     Err(_) => panic!("a server cannot be so large"),
    /// };
    ///
    /// struct Arrays;
    /// impl Memory for Arrays {
    ///     type Bindings = [Binding; SIZE.bindings];
    ///     type Offers = [Offer; SIZE.offers];
    ///     type Declined = [Declined; SIZE.declined];
    ///     type Places = [Place; SIZE.places];
    ///     type Joined = [u8; SIZE.joined];
    ///     type Pools = [PoolRow; SIZE.pools];
    ///     type Values = [u8; SIZE.values];
    ///     type Parameters = [ParamRow; SIZE.parameters];
    ///     type ClientParameters = [ClientParamRow; SIZE.client_parameters];
    ///     type ClassParameters = [ClassParamRow; SIZE.class_parameters];
    ///     type SubnetParameters = [SubnetParamRow; SIZE.subnet_parameters];
    /// }
    ///
    /// # fn main() -> Result<(), BuildError> {
    /// let server = SERVER.build_in(Time(0), Arenas::<Arrays> {
    ///     bindings: [Binding::EMPTY; SIZE.bindings],
    ///     offers: [Offer::EMPTY; SIZE.offers],
    ///     declined: [Declined::EMPTY; SIZE.declined],
    ///     places: [Place::EMPTY; SIZE.places],
    ///     joined: [0; SIZE.joined],
    ///     pools: [PoolRow::EMPTY; SIZE.pools],
    ///     values: [0; SIZE.values],
    ///     parameters: [ParamRow::EMPTY; SIZE.parameters],
    ///     client_parameters: [ClientParamRow::EMPTY; SIZE.client_parameters],
    ///     class_parameters: [ClassParamRow::EMPTY; SIZE.class_parameters],
    ///     subnet_parameters: [SubnetParamRow::EMPTY; SIZE.subnet_parameters],
    /// })?;
    /// # Ok(())
    /// # }
    /// ```
    ///
    /// # Errors
    ///
    /// As [`build`](Self::build), but [`BuildError::TableLength`] in place of
    /// [`Allocation`](BuildError::Allocation).
    pub fn build_in<M: Memory>(
        self,
        now: Time,
        arenas: Arenas<M>,
    ) -> Result<Server<M>, BuildError> {
        let needed = self.layout()?;
        if now.0 > LIMIT {
            return Err(BuildError::Now {
                milliseconds: now.0,
                most: LIMIT,
            });
        }
        let settings = &self.settings;
        let rules = settings.rules()?;
        fits(&needed, &arenas)?;
        let mut kept: Kept<M> = Kept {
            pools: arenas.pools,
            values: arenas.values,
            parameters: arenas.parameters,
            client_parameters: arenas.client_parameters,
            class_parameters: arenas.class_parameters,
            subnet_parameters: arenas.subnet_parameters,
            rules,
        };
        settings.keep(
            kept.pools.as_mut(),
            kept.values.as_mut(),
            kept.parameters.as_mut(),
            kept.client_parameters.as_mut(),
            kept.class_parameters.as_mut(),
            kept.subnet_parameters.as_mut(),
        )?;
        let config = kept.view();
        config::sound(config)?;
        let mut state = State {
            now_ms: now.0,
            bindings_len: 0,
            offers_len: 0,
            declined_len: 0,
            declined_outside_max: self.limits.declined,
            heads: needed.declined - self.limits.declined,
            bindings: arenas.bindings,
            offers: arenas.offers,
            declined: arenas.declined,
            places: arenas.places,
            joined: arenas.joined,
        };
        state.restore(config, settings.bindings, settings.declined)?;
        Ok(Server { kept, state })
    }
}

/// Whether each table is as long as it has to be.
fn fits<M: Memory>(needed: &Layout, arenas: &Arenas<M>) -> Result<(), BuildError> {
    let tables = [
        (
            Table::Bindings,
            arenas.bindings.as_ref().len(),
            needed.bindings,
        ),
        (Table::Offers, arenas.offers.as_ref().len(), needed.offers),
        (
            Table::Declined,
            arenas.declined.as_ref().len(),
            needed.declined,
        ),
        (Table::Places, arenas.places.as_ref().len(), needed.places),
        (Table::Joined, arenas.joined.as_ref().len(), needed.joined),
        (Table::Pools, arenas.pools.as_ref().len(), needed.pools),
        (Table::Values, arenas.values.as_ref().len(), needed.values),
        (
            Table::Parameters,
            arenas.parameters.as_ref().len(),
            needed.parameters,
        ),
        (
            Table::ClientParameters,
            arenas.client_parameters.as_ref().len(),
            needed.client_parameters,
        ),
        (
            Table::ClassParameters,
            arenas.class_parameters.as_ref().len(),
            needed.class_parameters,
        ),
        (
            Table::SubnetParameters,
            arenas.subnet_parameters.as_ref().len(),
            needed.subnet_parameters,
        ),
    ];
    let mut at = 0;
    while at < tables.len() {
        let (table, length, needed) = tables[at];
        if length != needed {
            return Err(BuildError::TableLength {
                table,
                length,
                needed,
            });
        }
        at += 1;
    }
    Ok(())
}

/// Why no server was made.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BuildError {
    /// The [`Limits`], the pools and the lists need more places than a `usize`
    /// counts.
    TooLarge,
    /// The time is past the server's clock.
    Now { milliseconds: u64, most: u64 },
    /// The pool at this index is wrong.
    Pool { pool: usize, error: PoolError },
    /// [`Builder::default_lease`] is too short or too long for a lease that
    /// ends.
    DefaultLease { seconds: u64, least: u32, most: u32 },
    /// [`Builder::maximum_lease`] is too short or too long for a lease that
    /// ends.
    MaximumLease { seconds: u64, least: u32, most: u32 },
    /// [`Builder::default_lease`] is longer than [`Builder::maximum_lease`].
    DefaultPastMaximum,
    /// [`Builder::offer_hold`] is too long.
    OfferHold { seconds: u64, most: u64 },
    /// [`Builder::decline_probation`] is too long.
    DeclineProbation { seconds: u64, most: u32 },
    /// [`Builder::client_id_bytes`] is more than an option holds.
    ClientIdBytes { bytes: usize, most: usize },
    /// [`HostContext::keepalive_interval_seconds`] is too small.
    KeepaliveInterval { seconds: u32, least: u32 },
    /// [`Builder::server_name`] is wrong.
    ServerName(TextError),
    /// [`Builder::boot_file`] is wrong.
    BootFile(TextError),
    /// The row at this index of a list of parameters is wrong.
    Parameter {
        list: ParameterList,
        row: usize,
        error: ParameterError,
    },
    /// A reply with a client identifier of [`Builder::client_id_bytes`] and
    /// the longest value of each option would have `bytes` octets.
    ReplyTooLong { bytes: usize, most: usize },
    /// A client of the pool at this index could get a broadcast address
    /// (option 28) that its subnet mask (option 1) does not allow (RFC 2132
    /// section 5.3).
    Broadcast { pool: usize },
    /// The row at this index of [`Builder::bindings`] is none that a server
    /// with these settings stores.
    Binding { row: usize, error: BindingError },
    /// The row at this index of [`Builder::declined`] is none that a server
    /// stores.
    Declined { row: usize, error: DeclinedError },
    /// More rows were stored than there is room for: bindings than
    /// [`Limits::leases`], or declined addresses outside every pool than
    /// [`Limits::declined`].
    Restored {
        table: Table,
        rows: usize,
        room: usize,
    },
    /// There is not enough memory: the allocator refused. What it had granted
    /// for this server has gone back to it.
    Allocation,
    /// A part of the [`Arenas`] given to [`Builder::build_in`] does not have
    /// the length it needs.
    TableLength {
        table: Table,
        length: usize,
        needed: usize,
    },
}

/// What is wrong with a [`Pool`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PoolError {
    /// Its network is an IPv6 one.
    Ipv6,
    /// Its server address is one no host has.
    ServerAddress,
    /// `first` is after `last`, or one of them is no address that a host on
    /// this subnet may have.
    Range,
    /// Its renewal time is too long for one that ends.
    RenewalTime { seconds: u64, most: u32 },
    /// Its rebinding time is too long for one that ends.
    RebindingTime { seconds: u64, most: u32 },
    /// Its subnet shares addresses with that of the pool at this index.
    Overlaps { pool: usize },
    /// It leases the server address of the pool at this index.
    LeasesServerAddress { pool: usize },
}

/// What is wrong with [`Builder::server_name`] or [`Builder::boot_file`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum TextError {
    /// It is too long.
    Long { octets: usize, most: usize },
    /// It has an octet that is zero, which would end it.
    Nul,
}

/// One of the lists of parameters.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ParameterList {
    /// [`Builder::parameters`].
    All,
    /// [`Builder::subnet_parameters`].
    Subnet,
    /// [`Builder::class_parameters`].
    Class,
    /// [`Builder::client_parameters`].
    Client,
}

/// What is wrong with a row of a list of parameters.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ParameterError {
    /// There is no pool at its index.
    Pool,
    /// Its client is one the server never answers: a client identifier longer
    /// than [`Builder::client_id_bytes`], or a hardware address of more than
    /// 16 octets.
    Client,
    /// Its code is no configuration parameter. In
    /// [`Builder::class_parameters`] it is also one that RFC 2132 does not
    /// define: a class gets its own information in option 43 (section 9.13).
    Code,
    /// Its value is too long for one option.
    Long { octets: usize, most: usize },
    /// Its value is not one that RFC 2132 allows for its code.
    Value,
    /// Its value for option 43 is no list of encapsulated options, but
    /// [`Builder::several_vendor_items`] is set.
    VendorItems,
}

/// What is wrong with a row of [`Builder::bindings`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BindingError {
    /// There is no pool at its index.
    Pool,
    /// Its key is too long: more than 255 octets, or 16 of a hardware address.
    Key,
    /// Its hardware address has more than 16 octets.
    Hardware,
    /// Its address is not on the subnet of its pool.
    Address,
    /// Its lease ends later than a lease from now could.
    Expiry,
    /// Its parameters are none that a DHCPACK of these settings carries.
    Parameters,
    /// It is of the same client on the same pool as the row at this index.
    SameClient { row: usize },
    /// It leases the same address as the row at this index.
    SameAddress { row: usize },
}

/// What is wrong with a row of [`Builder::declined`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DeclinedError {
    /// It was declined after now.
    Future,
    /// It has the same address as the row at this index.
    SameAddress { row: usize },
}

/// One of the parts of [`Arenas`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Table {
    Bindings,
    Offers,
    Declined,
    Places,
    Joined,
    Pools,
    Values,
    Parameters,
    ClientParameters,
    ClassParameters,
    SubnetParameters,
}

impl fmt::Display for BuildError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::TooLarge => f.write_str("more places than this machine can count"),
            Self::Now { milliseconds, most } => write!(
                f,
                "a clock at {milliseconds} milliseconds, where {most} is the most"
            ),
            Self::Pool { pool, error } => write!(f, "pool {pool}: {error}"),
            Self::DefaultLease {
                seconds,
                least,
                most,
            } => write!(
                f,
                "a default lease of {seconds} seconds, where {least} to {most} are possible"
            ),
            Self::MaximumLease {
                seconds,
                least,
                most,
            } => write!(
                f,
                "a maximum lease of {seconds} seconds, where {least} to {most} are possible"
            ),
            Self::DefaultPastMaximum => {
                f.write_str("a default lease longer than the maximum lease")
            }
            Self::OfferHold { seconds, most } => write!(
                f,
                "an offer held for {seconds} seconds, where {most} is the most"
            ),
            Self::DeclineProbation { seconds, most } => write!(
                f,
                "a declined address kept back for {seconds} seconds, where {most} is the most"
            ),
            Self::ClientIdBytes { bytes, most } => write!(
                f,
                "client identifiers of up to {bytes} octets, where {most} is the most"
            ),
            Self::KeepaliveInterval { seconds, least } => write!(
                f,
                "a keepalive interval of {seconds} seconds, where {least} is the least"
            ),
            Self::ServerName(error) => write!(f, "the server name {error}"),
            Self::BootFile(error) => write!(f, "the boot file {error}"),
            Self::Parameter { list, row, error } => write!(f, "row {row} of {list}: {error}"),
            Self::ReplyTooLong { bytes, most } => write!(
                f,
                "a reply of up to {bytes} octets, where {most} is the most"
            ),
            Self::Broadcast { pool } => write!(
                f,
                "pool {pool}: a broadcast address that the subnet mask does not allow"
            ),
            Self::Binding { row, error } => write!(f, "stored binding {row}: {error}"),
            Self::Declined { row, error } => write!(f, "stored declined address {row}: {error}"),
            Self::Restored { table, rows, room } => {
                write!(f, "{rows} stored rows for {table}, with room for {room}")
            }
            Self::Allocation => f.write_str("the allocator refused memory for the DHCP server"),
            Self::TableLength {
                table,
                length,
                needed,
            } => write!(
                f,
                "{length} places for {table}, where the server needs {needed}"
            ),
        }
    }
}

impl fmt::Display for PoolError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Ipv6 => f.write_str("an IPv6 network"),
            Self::ServerAddress => f.write_str("a server address no host has"),
            Self::Range => f.write_str("a range that no hosts of its network can have"),
            Self::RenewalTime { seconds, most } => write!(
                f,
                "a renewal time of {seconds} seconds, where {most} is the most"
            ),
            Self::RebindingTime { seconds, most } => write!(
                f,
                "a rebinding time of {seconds} seconds, where {most} is the most"
            ),
            Self::Overlaps { pool } => write!(f, "it shares addresses with pool {pool}"),
            Self::LeasesServerAddress { pool } => {
                write!(f, "it leases the server address of pool {pool}")
            }
        }
    }
}

impl fmt::Display for TextError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Long { octets, most } => {
                write!(f, "has {octets} octets, where {most} is the most")
            }
            Self::Nul => f.write_str("has an octet that is zero"),
        }
    }
}

impl fmt::Display for ParameterList {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::All => "the parameters",
            Self::Subnet => "the subnet parameters",
            Self::Class => "the class parameters",
            Self::Client => "the client parameters",
        })
    }
}

impl fmt::Display for ParameterError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Pool => f.write_str("there is no such pool"),
            Self::Client => f.write_str("a client the server never answers"),
            Self::Code => f.write_str("a code that is no parameter"),
            Self::Long { octets, most } => {
                write!(f, "a value of {octets} octets, where {most} is the most")
            }
            Self::Value => f.write_str("a value that its code does not allow"),
            Self::VendorItems => f.write_str("vendor information that is no list of options"),
        }
    }
}

impl fmt::Display for BindingError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Pool => f.write_str("there is no such pool"),
            Self::Key => f.write_str("its key is too long"),
            Self::Hardware => f.write_str("its hardware address is too long"),
            Self::Address => f.write_str("its address is not on the subnet of its pool"),
            Self::Expiry => f.write_str("its lease ends too late"),
            Self::Parameters => f.write_str("parameters that no reply carries"),
            Self::SameClient { row } => write!(f, "the client of row {row}"),
            Self::SameAddress { row } => write!(f, "the address of row {row}"),
        }
    }
}

impl fmt::Display for DeclinedError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Future => f.write_str("it was declined after now"),
            Self::SameAddress { row } => write!(f, "the address of row {row}"),
        }
    }
}

impl fmt::Display for Table {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Bindings => "bindings",
            Self::Offers => "offers",
            Self::Declined => "declined addresses",
            Self::Places => "the addresses of the pools",
            Self::Joined => "octets of joined options",
            Self::Pools => "pools",
            Self::Values => "octets of the settings' lists",
            Self::Parameters => "parameters",
            Self::ClientParameters => "client parameters",
            Self::ClassParameters => "class parameters",
            Self::SubnetParameters => "subnet parameters",
        })
    }
}

impl Error for BuildError {}
