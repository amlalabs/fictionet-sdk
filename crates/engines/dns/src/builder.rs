//! How a [`Resolver`] is made: [`Builder`], from [`Resolver::builder`].

use core::alloc::Allocator;
use core::error::Error;
use core::fmt;
use core::time::Duration;

use fictionet_block::{Borrowed, DEFAULT_ALLOCATOR, DefaultAllocator};
use fictionet_core::{Address, Time};

use crate::resolver::Settings;
use crate::{Arenas, LIMIT, Memory, Owned, ROUND_TRIPS, Resolver, owned};

/// The least UDP reply size (RFC 1035 section 4.2.1).
const REPLY_LEAST: u16 = 512;
/// The bounds of the least wait before a query is sent again, in milliseconds
/// (RFC 1035 sections 4.2.1 and 7.2).
const RETRY_LEAST: (u64, u64) = (2_000, 5_000);
/// The bounds of the first expected round trip, in milliseconds (RFC 1035
/// section 7.2).
const FIRST_ROUND_TRIP: (u64, u64) = (5_000, 10_000);
/// The ports from 1024 up, which queries go from (RFC 5452 section 9.2).
const HIGH_PORTS: usize = 64_512;

/// How much a resolver holds. Each is at least 1.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Limits {
    /// The lookups at once.
    pub lookups: usize,
    /// The servers one lookup can name.
    pub servers: usize,
    /// The work of one lookup: each query, connection asked for, smaller reply
    /// size and reply that makes it ask another way costs one.
    ///
    /// It also bounds the time of a lookup: `work` times the longest wait for a
    /// reply, which is five minutes, or [`Builder::tcp_wait`] when that is
    /// longer. A lookup with a later deadline ends then all the same, with
    /// [`Failure::Timeout`](crate::Failure::Timeout), and may have work left:
    /// it waited for a draw or for a place for its connection, or the clock
    /// came late.
    pub work: usize,
    /// The TCP connections, open and being opened. At the limit a lookup that
    /// needs a new one takes the place of an open one that is not in use: each
    /// query on it has had its whole [`Builder::tcp_wait`], and no lookup can
    /// ask its server next. Of several, the resolver closes the first in
    /// [`Arenas::connections`], not the one that is idle longest. While all are
    /// in use, the lookup waits for a place.
    pub connections: usize,
}

/// How long each part of the [`Arenas`] is, from [`Builder::layout`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Layout {
    pub lookups: usize,
    pub servers: usize,
    pub attempts: usize,
    pub connections: usize,
    pub round_trips: usize,
    pub addresses: usize,
    pub ports: usize,
}

/// A span of time, in milliseconds: a part of one counts as a whole one. One
/// that does not fit ends at the largest number.
const fn milliseconds(span: Duration) -> u64 {
    let part = (span.subsec_nanos() as u64).div_ceil(1_000_000);
    match span.as_secs().checked_mul(1000) {
        Some(whole) => whole.saturating_add(part),
        None => u64::MAX,
    }
}

/// A resolver to make, from [`Resolver::builder`].
///
/// Each method is an optional setting. [`build`](Self::build) then makes the
/// resolver on memory from an allocator, [`build_in`](Self::build_in) in memory
/// you declare.
///
/// ```
/// use fictionet_core::{Address, Time};
/// use fictionet_engine_dns::{Limits, Resolver};
///
/// # fn main() -> Result<(), fictionet_engine_dns::BuildError> {
/// let address = Address::V4([192, 0, 2, 7]);
/// let limits = Limits { lookups: 4, servers: 2, work: 8, connections: 2 };
/// let resolver = Resolver::builder(limits, &[address])
///     .sends_per_server(2)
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
    addresses: &'a [Address],
    udp_reply_bytes: u16,
    retry_least_ms: u64,
    first_round_trip_ms: u64,
    sends_per_server: u32,
    tcp_wait_ms: u64,
    excluded_ports: &'a [u16],
    allocator: A,
}

impl Resolver<Owned<Borrowed<'_>>> {
    /// Starts a resolver that sends from `addresses`, those of this host, with
    /// the default of every optional setting. It cannot ask a server of a
    /// family that none of them has.
    pub const fn builder(limits: Limits, addresses: &[Address]) -> Builder<'_> {
        Builder {
            limits,
            addresses,
            udp_reply_bytes: 1232,
            retry_least_ms: RETRY_LEAST.0,
            first_round_trip_ms: FIRST_ROUND_TRIP.0,
            sends_per_server: 4,
            tcp_wait_ms: 10_000,
            excluded_ports: &[],
            allocator: DEFAULT_ALLOCATOR,
        }
    }
}

/// Settings. A span of time counts in milliseconds, a part of one as a whole
/// one.
impl<'a, A> Builder<'a, A> {
    /// The longest reply to offer to take over UDP with EDNS, in octets: at
    /// least 512. By default 1232, which fits one IPv6 packet of 1280 octets.
    pub const fn udp_reply_bytes(mut self, bytes: u16) -> Self {
        self.udp_reply_bytes = bytes;
        self
    }

    /// The least wait for a reply over UDP before the lookup asks again: 2 to 5
    /// seconds (RFC 1035 section 7.2). By default 2 seconds.
    pub const fn retry_least(mut self, wait: Duration) -> Self {
        self.retry_least_ms = milliseconds(wait);
        self
    }

    /// How long a server is expected to take that has not replied yet: 5 to 10
    /// seconds (RFC 1035 section 7.2). The wait is half as long again, and never
    /// longer than 5 minutes. By default 5 seconds.
    pub const fn first_round_trip(mut self, time: Duration) -> Self {
        self.first_round_trip_ms = milliseconds(time);
        self
    }

    /// How often one lookup asks one server the same question over UDP, and
    /// again over TCP: at least once. By default 4 times.
    pub const fn sends_per_server(mut self, sends: u32) -> Self {
        self.sends_per_server = sends;
        self
    }

    /// How long to wait for a connection to open, and for a reply on it: more
    /// than zero. By default 10 seconds. More than five minutes also gives each
    /// lookup more time ([`Limits::work`]).
    pub const fn tcp_wait(mut self, wait: Duration) -> Self {
        self.tcp_wait_ms = milliseconds(wait);
        self
    }

    /// The ports that no query may go from. By default none.
    pub const fn excluded_ports(mut self, ports: &'a [u16]) -> Self {
        self.excluded_ports = ports;
        self
    }

    /// Takes the resolver's memory from an allocator of yours, and gives it back
    /// when the resolver is dropped. Without this it is the global allocator.
    ///
    /// Each part holds a clone of `allocator`. If yours is large or has state
    /// of its own, pass a reference to it.
    pub fn allocator<A2: Allocator + Clone>(self, allocator: A2) -> Builder<'a, A2> {
        Builder {
            limits: self.limits,
            addresses: self.addresses,
            udp_reply_bytes: self.udp_reply_bytes,
            retry_least_ms: self.retry_least_ms,
            first_round_trip_ms: self.first_round_trip_ms,
            sends_per_server: self.sends_per_server,
            tcp_wait_ms: self.tcp_wait_ms,
            excluded_ports: self.excluded_ports,
            allocator,
        }
    }

    /// Makes the resolver. `now` is the time in milliseconds, on the clock of
    /// all later calls. It takes all its memory here, and none later.
    ///
    /// # Errors
    ///
    /// - Those of [`layout`](Self::layout), before it asks for memory.
    /// - [`BuildError::Allocation`]: there is not enough memory. What the
    ///   allocator had granted has gone back to it.
    /// - The others name the setting that is wrong.
    pub fn build(self, now: Time) -> Result<Resolver<Owned<A>>, BuildError>
    where
        A: Allocator + Clone,
    {
        let needed = self.layout()?;
        match owned::arenas(&needed, &self.allocator) {
            Ok(arenas) => self.build_in(now, arenas),
            Err(_) => Err(BuildError::Allocation),
        }
    }

    /// How long each part of the memory is that [`build_in`](Self::build_in)
    /// takes, and [`build`](Self::build) asks for.
    ///
    /// # Errors
    ///
    /// [`BuildError::Limits`] and [`BuildError::TooFewPorts`]: no resolver can
    /// have these [`Limits`].
    pub const fn layout(&self) -> Result<Layout, BuildError> {
        let limits = self.limits;
        if (limits.lookups == 0)
            | (limits.servers == 0)
            | (limits.work == 0)
            | (limits.connections == 0)
        {
            return Err(BuildError::Limits);
        }
        let Some(servers) = limits.lookups.checked_mul(limits.servers) else {
            return Err(BuildError::Limits);
        };
        let Some(attempts) = limits.lookups.checked_mul(limits.work) else {
            return Err(BuildError::Limits);
        };
        // A query needs a port that no other in flight has.
        let Some(ports) = attempts.checked_add(self.excluded_ports.len()) else {
            return Err(BuildError::Limits);
        };
        if ports >= HIGH_PORTS {
            return Err(BuildError::TooFewPorts {
                needed: ports,
                most: HIGH_PORTS - 1,
            });
        }
        Ok(Layout {
            lookups: limits.lookups,
            servers,
            attempts,
            connections: limits.connections,
            round_trips: ROUND_TRIPS,
            addresses: self.addresses.len(),
            ports: self.excluded_ports.len(),
        })
    }

    /// Makes the resolver in `arenas`. It allocates nothing.
    ///
    /// ```
    /// use fictionet_core::{Address, Time};
    /// use fictionet_engine_dns::{
    ///     Arenas, Attempt, Builder, ConnectionRow, Layout, Limits, LookupRow, Memory, Resolver,
    ///     RoundTrip, ServerRow,
    /// };
    ///
    /// const ADDRESS: Address = Address::V4([192, 0, 2, 7]);
    /// const LIMITS: Limits = Limits { lookups: 4, servers: 2, work: 8, connections: 2 };
    /// const RESOLVER: Builder = Resolver::builder(LIMITS, &[ADDRESS]);
    /// const SIZE: Layout = match RESOLVER.layout() {
    ///     Ok(size) => size,
    ///     Err(_) => panic!("a resolver cannot have these limits"),
    /// };
    ///
    /// struct Arrays;
    /// impl Memory for Arrays {
    ///     type Lookups = [LookupRow; SIZE.lookups];
    ///     type Servers = [ServerRow; SIZE.servers];
    ///     type Attempts = [Attempt; SIZE.attempts];
    ///     type Connections = [ConnectionRow; SIZE.connections];
    ///     type RoundTrips = [RoundTrip; SIZE.round_trips];
    ///     type Addresses = [Address; SIZE.addresses];
    ///     type Ports = [u16; SIZE.ports];
    /// }
    ///
    /// # fn main() -> Result<(), fictionet_engine_dns::BuildError> {
    /// let resolver = RESOLVER.build_in(Time(0), Arenas::<Arrays> {
    ///     lookups: [LookupRow::EMPTY; SIZE.lookups],
    ///     servers: [ServerRow::EMPTY; SIZE.servers],
    ///     attempts: [Attempt::EMPTY; SIZE.attempts],
    ///     connections: [ConnectionRow::EMPTY; SIZE.connections],
    ///     round_trips: [RoundTrip::EMPTY; SIZE.round_trips],
    ///     addresses: [ADDRESS; SIZE.addresses],
    ///     ports: [0; SIZE.ports],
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
    ) -> Result<Resolver<M>, BuildError> {
        let needed = self.layout()?;
        self.checked()?;
        table(
            Table::Lookups,
            arenas.lookups.as_ref().len(),
            needed.lookups,
        )?;
        table(
            Table::Servers,
            arenas.servers.as_ref().len(),
            needed.servers,
        )?;
        table(
            Table::Attempts,
            arenas.attempts.as_ref().len(),
            needed.attempts,
        )?;
        table(
            Table::Connections,
            arenas.connections.as_ref().len(),
            needed.connections,
        )?;
        table(
            Table::RoundTrips,
            arenas.round_trips.as_ref().len(),
            needed.round_trips,
        )?;
        table(
            Table::Addresses,
            arenas.addresses.as_ref().len(),
            needed.addresses,
        )?;
        table(Table::Ports, arenas.ports.as_ref().len(), needed.ports)?;
        let settings = Settings {
            servers: self.limits.servers,
            work: self.limits.work,
            udp_reply_bytes: self.udp_reply_bytes,
            retry_least_ms: self.retry_least_ms,
            first_round_trip_ms: self.first_round_trip_ms,
            sends_per_server: self.sends_per_server,
            tcp_wait_ms: self.tcp_wait_ms,
        };
        Ok(Resolver::new(
            now,
            settings,
            self.addresses,
            self.excluded_ports,
            arenas,
        ))
    }

    /// Whether a resolver can have these settings, beside its [`Limits`].
    fn checked(&self) -> Result<(), BuildError> {
        if let Some(address) = shared(self.addresses) {
            return Err(BuildError::Address { address });
        }
        if self.udp_reply_bytes < REPLY_LEAST {
            return Err(BuildError::UdpReplyBytes {
                bytes: self.udp_reply_bytes,
                least: REPLY_LEAST,
            });
        }
        if self.sends_per_server == 0 {
            return Err(BuildError::SendsPerServer);
        }
        span(Span::RetryLeast, self.retry_least_ms, RETRY_LEAST)?;
        span(
            Span::FirstRoundTrip,
            self.first_round_trip_ms,
            FIRST_ROUND_TRIP,
        )?;
        span(Span::TcpWait, self.tcp_wait_ms, (1, LIMIT))
    }
}

/// Whether one host can have this address: it is not the unspecified one, a
/// multicast one or the IPv4 broadcast one (RFC 1122 section 3.2.1.3, RFC 4291
/// section 2.4).
fn unicast(address: &Address) -> bool {
    match address {
        Address::V4(octets) => (*octets != [0; 4]) & (octets[0] < 224),
        Address::V6(octets) => (*octets != [0; 16]) & (octets[0] != 255),
    }
}

/// The first of these addresses that no single host has.
fn shared(addresses: &[Address]) -> Option<Address> {
    let mut at = 0;
    while at < addresses.len() {
        if !unicast(&addresses[at]) {
            return Some(addresses[at]);
        }
        at += 1;
    }
    None
}

/// Whether the setting is within its bounds.
fn span(span: Span, milliseconds: u64, bounds: (u64, u64)) -> Result<(), BuildError> {
    if (milliseconds >= bounds.0) & (milliseconds <= bounds.1) {
        return Ok(());
    }
    Err(BuildError::Span {
        span,
        milliseconds,
        least: bounds.0,
        most: bounds.1,
    })
}

/// Whether the table is as long as it has to be.
const fn table(table: Table, length: usize, needed: usize) -> Result<(), BuildError> {
    if length == needed {
        return Ok(());
    }
    Err(BuildError::TableLength {
        table,
        length,
        needed,
    })
}

/// Why no resolver was made.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BuildError {
    /// One of the [`Limits`] is zero, or a `usize` can't count the places that
    /// they need together.
    Limits,
    /// The queries of all lookups at once and the
    /// [`excluded_ports`](Builder::excluded_ports) are more than the ports
    /// from 1024 up.
    TooFewPorts { needed: usize, most: usize },
    /// An address to send from is one no single host has.
    Address { address: Address },
    /// [`Builder::udp_reply_bytes`] is too small.
    UdpReplyBytes { bytes: u16, least: u16 },
    /// [`Builder::sends_per_server`] is zero.
    SendsPerServer,
    /// A span of time is out of bounds.
    Span {
        span: Span,
        milliseconds: u64,
        least: u64,
        most: u64,
    },
    /// There is not enough memory: the allocator refused. What it had granted
    /// for this resolver has gone back to it.
    Allocation,
    /// A part of the [`Arenas`] given to [`Builder::build_in`] does not have
    /// the length it needs.
    TableLength {
        table: Table,
        length: usize,
        needed: usize,
    },
}

/// One of the settings that are spans of time.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Span {
    RetryLeast,
    FirstRoundTrip,
    TcpWait,
}

/// One of the parts of [`Arenas`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Table {
    Lookups,
    Servers,
    Attempts,
    Connections,
    RoundTrips,
    Addresses,
    Ports,
}

impl fmt::Display for Span {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::RetryLeast => "retry_least",
            Self::FirstRoundTrip => "first_round_trip",
            Self::TcpWait => "tcp_wait",
        })
    }
}

impl fmt::Display for Table {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::Lookups => "lookups",
            Self::Servers => "servers",
            Self::Attempts => "attempts",
            Self::Connections => "connections",
            Self::RoundTrips => "round_trips",
            Self::Addresses => "addresses",
            Self::Ports => "ports",
        })
    }
}

impl fmt::Display for BuildError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Limits => f.write_str("a limit is zero, or the limits together are too large"),
            Self::TooFewPorts { needed, most } => write!(
                f,
                "{needed} ports for the queries at once and the excluded ones, of at most {most}"
            ),
            Self::Address { address } => {
                write!(f, "{address:?} is no address of a single host")
            }
            Self::UdpReplyBytes { bytes, least } => {
                write!(f, "udp_reply_bytes is {bytes}, and at least {least}")
            }
            Self::SendsPerServer => f.write_str("sends_per_server is zero"),
            Self::Span {
                span,
                milliseconds,
                least,
                most,
            } => write!(
                f,
                "{span} is {milliseconds} ms, and must be from {least} to {most} ms"
            ),
            Self::Allocation => f.write_str("the allocator refused the resolver's memory"),
            Self::TableLength {
                table,
                length,
                needed,
            } => write!(f, "{table} has {length} places, and needs {needed}"),
        }
    }
}

impl Error for BuildError {}
