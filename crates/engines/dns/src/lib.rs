#![no_std]
#![cfg_attr(fictionet_model, feature(allocator_api))]
//! A DNS stub resolver ([`Resolver`]) and a DNS server ([`responder`]), with
//! no I/O.
//!
//! The resolver asks the servers you name, over UDP and TCP (RFC 1034 section
//! 5, RFC 1035 section 7, RFC 5452, RFC 6891, RFC 7766). It sends again after
//! a wait, turns to the next server when one fails, goes over to TCP when a
//! reply was cut short, and follows aliases. [`Resolver::builder`] makes one. It
//! takes all its memory then, and none later.
//!
//! Your program is its network and its clock. In each turn:
//!
//! 1. Give it the time with [`step`](Resolver::step), and each reply with
//!    [`take_below`](Resolver::take_below).
//! 2. Give it lookups, and what became of its connections, with
//!    [`take_above`](Resolver::take_above).
//! 3. Take what it wants done with [`give`](Resolver::give) until there is
//!    nothing more. Before each of these calls, offer it random numbers
//!    ([`Application::Entropy`]).
//! 4. Wait for a packet, or until [`wake`](Resolver::wake).

// The shapes Aeneas translates without axioms: `&` and `|` in place of the
// short-circuit forms, `match` in place of `?` and the `Option` helpers,
// and `while` over an index in place of iterators.
#![allow(
    clippy::collapsible_if,
    clippy::collapsible_match,
    clippy::large_enum_variant,
    clippy::manual_clamp,
    clippy::manual_div_ceil,
    clippy::manual_map,
    clippy::manual_range_contains,
    clippy::needless_range_loop,
    clippy::question_mark,
    clippy::redundant_pattern_matching,
    clippy::single_match,
    clippy::too_many_arguments
)]

#[cfg(test)]
extern crate std;

#[cfg(test)]
mod tests;

mod builder;
mod connections;
mod lookup;
pub mod message;
mod names;
mod owned;
pub mod query;
mod records;
mod resolver;
pub mod responder;
mod round_trips;
mod zones;

pub use builder::{BuildError, Builder, Layout, Limits, Span, Table};
pub use connections::ConnectionRow;
pub use lookup::{Attempt, LookupRow, ServerRow};
pub use names::{Name, NameError};
pub use owned::Owned;
pub use records::{Class, Data, Record, RecordType, Soa};
pub use resolver::{Arenas, Memory, Resolver};
pub use round_trips::{ROUND_TRIPS, RoundTrip};

use core::error::Error;
use core::fmt;

use fictionet_core::{Address, Endpoint, Time};

/// The longest a resolver runs, and the longest wait it takes, in
/// milliseconds: no sum of a time and the waits after it overflows.
pub const LIMIT: u64 = 1 << 61;

/// Fills a place of a table that holds no endpoint.
pub(crate) const NO_ENDPOINT: Endpoint = Endpoint {
    address: Address::V4([0; 4]),
    port: 0,
};

/// The way of a query and its reply (RFC 2181 section 4): over UDP between two
/// endpoints, or on the connection with a key.
#[derive(Clone, Copy, Debug)]
pub enum Route {
    Udp { local: Endpoint, remote: Endpoint },
    Tcp { key: u64 },
}

impl Route {
    const fn is_udp(&self) -> bool {
        matches!(self, Self::Udp { .. })
    }

    fn is_tcp(&self, key: u64) -> bool {
        match self {
            Self::Tcp { key: own } => *own == key,
            Self::Udp { .. } => false,
        }
    }

    fn same(&self, other: &Self) -> bool {
        match self {
            Self::Udp { local, remote } => match other {
                Self::Udp {
                    local: other_local,
                    remote: other_remote,
                } => (*local == *other_local) & (*remote == *other_remote),
                Self::Tcp { .. } => false,
            },
            Self::Tcp { key } => other.is_tcp(*key),
        }
    }
}

/// Whether a lookup offers EDNS (RFC 6891 section 6.2.2).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum EdnsMode {
    Off,
    /// It asks again without EDNS when a server does not take it.
    Optional,
    /// It ends with [`Failure::EdnsUnavailable`] when a server does not take
    /// it.
    Required,
}

/// A question: name, QTYPE and QCLASS.
#[derive(Clone, Copy, Debug)]
pub struct Question {
    pub name: Name,
    pub qtype: u16,
    pub qclass: u16,
}

/// A server that a lookup may ask.
#[derive(Clone, Copy, Debug)]
pub struct Server {
    pub remote: Endpoint,
    /// The address of this host to send from: the one your IP layer picks for
    /// this server (RFC 6724 section 5, RFC 1122 section 3.3.4.3). With `None`
    /// it is the resolver's first address of the server's family.
    pub local: Option<Address>,
}

/// A question to look up.
#[derive(Clone, Copy, Debug)]
pub struct Lookup<'a> {
    /// Your name for it. It is free again when you have the lookup's result, or
    /// have cancelled it.
    pub handle: u64,
    pub question: Question,
    /// The servers to ask, the first one first: at least one, each once.
    pub servers: &'a [Server],
    /// When it must be over. The resolver's settings can end it earlier
    /// ([`Limits::work`]).
    pub deadline: Time,
    /// Whether to start over TCP.
    pub tcp_first: bool,
    pub edns: EdnsMode,
}

/// Why a lookup ended without data.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Failure {
    /// Its time is over: its deadline came, or the settings give it no more
    /// ([`Limits::work`]).
    Timeout,
    /// It spent its work ([`Limits::work`]).
    Exhausted,
    /// Every server failed, was asked as often as it may be, or cannot be
    /// reached from this host's addresses.
    NoServers,
    /// The name is an alias that leads back to itself.
    AliasLoop,
    /// A reply over TCP was cut short.
    Truncated,
    /// A server does not take EDNS, and the lookup requires it.
    EdnsUnavailable,
    /// The name exists and has no data of this type.
    NoData,
    /// The name does not exist.
    NameError,
}

/// Random numbers for one query. Draw each from a secure random source: they
/// keep others from forging a reply (RFC 5452).
#[derive(Clone, Copy, Debug)]
pub struct Draw {
    pub id: u16,
    /// The port to send from over UDP. A draw with a port that is below 1024
    /// and not 53, excluded, or in use is dropped.
    pub port: u16,
    /// The case of each letter of the name ([`Name::with_case`]).
    pub case: [u8; 32],
}

/// What a program tells the resolver.
#[derive(Clone, Copy, Debug)]
pub enum Application<'a> {
    Lookup(Lookup<'a>),
    /// The lookup is no longer wanted. It gives nothing more.
    Cancel(u64),
    /// Offer servers a smaller reply size for this lookup, after a wait for a
    /// reply has passed (RFC 6891 section 6.2.5).
    ReduceUdp {
        handle: u64,
        bytes: u16,
    },
    /// The resolver holds one draw. A lookup that has none waits for the next.
    Entropy(Draw),
    /// A connection from [`Output::Connect`] is open. `key` is your name for
    /// it, until it is closed.
    Connected {
        key: u64,
        local: Address,
        remote: Endpoint,
    },
    /// A connection from [`Output::Connect`] could not be opened.
    ConnectFailed {
        local: Address,
        remote: Endpoint,
    },
    /// The connection is closed.
    Closed(u64),
    /// Close the connection.
    Abort(u64),
}

/// What became of an [`Application`] input.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Answer {
    Consumed,
    /// No room for it now: every place for a lookup is taken, or a draw waits.
    /// Nothing changed.
    Busy,
    /// Not allowed in this state. Nothing changed.
    Refused,
}

/// What the resolver wants done.
#[derive(Clone, Copy, Debug)]
pub enum Output {
    /// Send this query. [`query_wire`](query::query_wire) writes it.
    Query {
        handle: u64,
        route: Route,
        id: u16,
        question: Question,
        /// The reply size its OPT record offers, if it has one.
        opt: Option<u16>,
    },
    /// Open a connection, and tell
    /// [`Application::Connected`] or [`Application::ConnectFailed`]. It is for
    /// this lookup, and others may use it too.
    Connect {
        handle: u64,
        local: Address,
        remote: Endpoint,
    },
    /// Close the connection.
    Close { key: u64 },
    /// The lookup ended without data.
    Failed { handle: u64, why: Failure },
}

/// What a reply did.
#[derive(Clone, Copy, Debug)]
pub enum Taken {
    /// It answers no query in flight.
    Unmatched,
    /// Its lookup asks again.
    Again,
    /// Its lookup failed. [`Resolver::give`] says why.
    Ended,
    /// Its lookup is over: the reply's answers at `name`
    /// ([`is_at`](message::Message::is_at)), of the type asked for, are the
    /// data.
    Answer { handle: u64, name: Name },
}

/// The reading of the clock is before the last one, or past [`LIMIT`]. Nothing
/// changed.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Refused;

impl fmt::Display for Refused {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("a time before the last one, or past the limit")
    }
}

impl Error for Refused {}
