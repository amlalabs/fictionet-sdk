#![no_std]
//! The DNS endpoint engine (RFC 1034, RFC 1035, RFC 2181, RFC 6891,
//! RFC 7766), written from `engines/dns/verification/DnsEngineSpec.lean`.
//! No I/O: one call takes one input and returns at most one output, as the
//! spec's `Interface.Engine` says.
//!
//! State is fixed by the types: at most `L` outstanding lookups with `S`
//! servers and `A` in-flight transmissions each, `C` connections and as
//! many pending opens, and `Q` queued outputs. Nothing is allocated after
//! `Dns::new`. Each function below is named after the spec definition it
//! implements.

// The shapes Aeneas translates without axioms: `&` and `|` in place of the
// short-circuit forms, `match` in place of `?` and the `Option` helpers,
// and `while` over an index in place of iterators.
#![allow(
    clippy::collapsible_if,
    clippy::manual_map,
    clippy::question_mark,
    clippy::needless_range_loop,
    clippy::manual_range_contains,
    clippy::len_without_is_empty,
    clippy::too_many_arguments,
    clippy::new_without_default,
    clippy::nonminimal_bool,
    clippy::bool_comparison,
    clippy::large_enum_variant,
    clippy::collapsible_match,
    clippy::single_match,
    clippy::manual_div_ceil,
    clippy::assign_op_pattern,
    // `Result::is_ok` and `Option::is_some` from a match, and `Ord::clamp`,
    // which Aeneas leaves without definitions.
    clippy::redundant_pattern_matching,
    clippy::manual_clamp
)]

#[cfg(test)]
extern crate std;

#[cfg(test)]
mod tests;

mod lookup;
pub mod message;
mod names;
mod reply;
pub mod responder;
mod retry;
mod rtt;
mod server;
mod slots;
mod table;
mod tick;
mod wake;
mod zones;

use message::Octets;
pub use names::Name;
use slots::Slots;

use fictionet_core::Queue;

/// An IP endpoint: four address octets (`wide` false) or sixteen (`wide`
/// true), and a port. The IP layer supplies only those two lengths
/// (`Endpoint.Valid`); a port of zero is not valid.
#[derive(Clone, Copy)]
pub struct Endpoint {
    pub addr: [u8; 16],
    pub wide: bool,
    pub port: u16,
}

impl Endpoint {
    pub const ZERO: Endpoint = Endpoint {
        addr: [0; 16],
        wide: false,
        port: 0,
    };

    /// The address octets the endpoint has.
    pub fn octets(&self) -> usize {
        if self.wide { 16 } else { 4 }
    }

    /// The same address: the same length and the same octets.
    pub fn same_addr(&self, other: &Endpoint) -> bool {
        if self.wide != other.wide {
            return false;
        }
        let count = self.octets();
        let mut at = 0;
        while at < count {
            if self.addr[at] != other.addr[at] {
                return false;
            }
            at += 1;
        }
        true
    }

    /// The same endpoint: the same address and port.
    pub fn same(&self, other: &Endpoint) -> bool {
        if self.port != other.port {
            return false;
        }
        self.same_addr(other)
    }

    /// `Endpoint.Valid`: a nonzero port (the length is four or sixteen by
    /// construction).
    pub fn valid(&self) -> bool {
        self.port > 0
    }
}

/// An IP address with no port: four octets (`wide` false) or sixteen.
#[derive(Clone, Copy)]
pub struct Address {
    pub addr: [u8; 16],
    pub wide: bool,
}

impl Address {
    pub const ZERO: Address = Address {
        addr: [0; 16],
        wide: false,
    };

    /// Whether this is `endpoint`'s address: the same length and octets.
    pub fn is_of(&self, endpoint: &Endpoint) -> bool {
        let own = Endpoint {
            addr: self.addr,
            wide: self.wide,
            port: 0,
        };
        own.same_addr(endpoint)
    }
}

/// RFC 2181 section 4: exact endpoints for UDP, connection identity for TCP.
#[derive(Clone, Copy)]
pub enum Route {
    Udp { local: Endpoint, remote: Endpoint },
    Tcp { key: u64 },
}

impl Route {
    /// Whether this is TCP connection `key`.
    pub fn is_tcp(&self, key: u64) -> bool {
        match self {
            Route::Tcp { key: own } => *own == key,
            Route::Udp { .. } => false,
        }
    }

    /// The same route: the same endpoint pair, or the same connection.
    pub fn same(&self, other: &Route) -> bool {
        match self {
            Route::Udp { local, remote } => match other {
                Route::Udp {
                    local: other_local,
                    remote: other_remote,
                } => {
                    if !local.same(other_local) {
                        return false;
                    }
                    remote.same(other_remote)
                }
                Route::Tcp { .. } => false,
            },
            Route::Tcp { key } => other.is_tcp(*key),
        }
    }
}

/// RFC 7766 section 6: a connection, its endpoints, who opened it and the
/// clock of its last complete DNS message. No idle timeout is negotiated
/// (`Establishment` admits none).
#[derive(Clone, Copy)]
pub struct Connection {
    pub key: u64,
    pub local: Endpoint,
    pub remote: Endpoint,
    pub client: bool,
    pub activity: u64,
}

impl Connection {
    pub const ZERO: Connection = Connection {
        key: 0,
        local: Endpoint::ZERO,
        remote: Endpoint::ZERO,
        client: false,
        activity: 0,
    };
}

/// A pending TCP open, shared by every lookup that needs that server.
#[derive(Clone, Copy)]
pub struct Open {
    pub local: Endpoint,
    pub remote: Endpoint,
    pub deadline: u64,
}

impl Open {
    pub const ZERO: Open = Open {
        local: Endpoint::ZERO,
        remote: Endpoint::ZERO,
        deadline: 0,
    };
}

/// RFC 6891 section 6.2.2: whether a lookup offers EDNS, and whether it
/// may fall back without it.
#[derive(Clone, Copy)]
pub enum EdnsMode {
    Off,
    Optional,
    Required,
}

/// A question: name, QTYPE and QCLASS.
#[derive(Clone, Copy)]
pub struct Question {
    pub name: Name,
    pub qtype: u16,
    pub qclass: u16,
}

/// RFC 1034 section 5.2.1: a caller's request and its service budget.
#[derive(Clone, Copy)]
pub struct Lookup<const S: usize> {
    pub handle: u64,
    pub question: Question,
    pub servers: [Endpoint; S],
    /// How many of `servers` are given, in order.
    pub server_count: usize,
    pub deadline: u64,
    pub tcp_first: bool,
    pub edns: EdnsMode,
}

/// RFC 1034 section 5.2.1: why a lookup ended without data.
#[derive(Clone, Copy)]
pub enum Failure {
    BadRequest,
    Timeout,
    Exhausted,
    NoServers,
    AliasLoop,
    Truncated,
    EdnsUnavailable,
    NoData,
    NameError,
    Busy,
}

/// The engine's configuration: the spec's `Config` fields the engine
/// reads, with at most `P` source endpoints, `P` listeners, `P` unicast
/// addresses and `X` excluded ports.
#[derive(Clone, Copy)]
pub struct Config<const P: usize, const X: usize> {
    /// Units of resolver work per lookup (`workLimit`, positive).
    pub work_limit: u32,
    /// Retained runtime credit (`maxRetained`, positive).
    pub max_retained: u64,
    /// Outstanding lookups held at once (`maxLookups`, positive).
    pub max_lookups: u32,
    /// The UDP payload size this endpoint offers (`udpReceive`, at least 512).
    pub udp_receive: u16,
    /// The least UDP retransmission wait in milliseconds (`udpMinimum`,
    /// 2000 to 5000).
    pub udp_minimum: u32,
    /// The RTT assumed for a server with no sample (`noHistory`, 5000 to
    /// 10000).
    pub no_history: u32,
    /// Sends per server and transport (`retryLimit`, positive).
    pub retry_limit: u32,
    /// The TCP establishment and reply wait (`tcpWait`, positive, below
    /// 2^63).
    pub tcp_wait: u64,
    /// The server idle timeout without an override (`serverIdle`).
    pub server_idle: u64,
    /// Bound local endpoints (`sources`): the first `source_count`.
    pub sources: [Endpoint; P],
    pub source_count: usize,
    /// Ports the platform cannot use for queries (`excludedPorts`): the
    /// first `excluded_count`.
    pub excluded: [u16; X],
    pub excluded_count: usize,
    /// The endpoints the server side listens on (`listeners`): the first
    /// `listener_count`.
    pub listeners: [Endpoint; P],
    pub listener_count: usize,
    /// IP's legal local unicast source addresses (`unicastAddresses`, RFC
    /// 2181 section 4.1): the first `unicast_count`.
    pub unicast: [Address; P],
    pub unicast_count: usize,
    /// How long the server holds a question for the application, in
    /// milliseconds (`serverHold`, positive, below `CLOCK_LIMIT`).
    pub server_hold_ms: u64,
    /// The questions the server holds at once (`maxPending`, positive).
    pub held_max: u32,
}

impl<const P: usize, const X: usize> Config<P, X> {
    /// `Config.Valid` and `ReplySources` on the tables (RFC 1035 section
    /// 4.2, RFC 2181 section 4.1): every source is a bound endpoint (no
    /// port 0) on one of the host's unicast addresses, no listener has
    /// port 0, and when anything listens, one listener is on port 53 and
    /// the host has a unicast address to answer from.
    fn tables_valid(&self) -> bool {
        if table::any(&self.sources, self.source_count, &table::OnPort(0)) {
            return false;
        }
        let foreign = table::Foreign {
            unicast: self.unicast,
            count: self.unicast_count,
        };
        if table::any(&self.sources, self.source_count, &foreign) {
            return false;
        }
        if table::any(&self.listeners, self.listener_count, &table::OnPort(0)) {
            return false;
        }
        if self.listener_count == 0 {
            return true;
        }
        if self.unicast_count == 0 {
            return false;
        }
        table::any(&self.listeners, self.listener_count, &table::OnPort(53))
    }

    /// Whether `local` is a listener (`cfg.listeners`).
    pub fn listens(&self, local: &Endpoint) -> bool {
        table::any(
            &self.listeners,
            self.listener_count,
            &table::SameEndpoint(*local),
        )
    }

    /// Whether `endpoint`'s address is a unicast address of this host.
    pub fn is_unicast(&self, endpoint: &Endpoint) -> bool {
        table::any(
            &self.unicast,
            self.unicast_count,
            &table::AddressOf(*endpoint),
        )
    }

    /// A unicast address to answer `remote` from when the listener's own
    /// address is not one (RFC 2181 section 4.1): the first of `remote`'s
    /// family, so the reply can be sent, or else the first.
    pub fn reply_address(&self, remote: &Endpoint) -> Option<Address> {
        let mut at = 0;
        while at < self.unicast_count {
            if at < P {
                let address = self.unicast[at];
                if address.wide == remote.wide {
                    return Some(address);
                }
            }
            at += 1;
        }
        if (self.unicast_count > 0) & (0 < P) {
            Some(self.unicast[0])
        } else {
            None
        }
    }

    /// RFC 5452 section 9.2 (`UsablePort`): 53 or 1024 and above, and not
    /// excluded.
    pub fn usable_port(&self, port: u16) -> bool {
        if (port != 53) & (port < 1024) {
            return false;
        }
        !table::any(&self.excluded, self.excluded_count, &table::PortIs(port))
    }

    /// RFC 1035 section 7.2 (`RetryDelay`): 50% above the predicted RTT,
    /// rounded up, and no less than `udp_minimum`. `(3p + 1) / 2` is
    /// computed as `p + (p + 1) / 2`, which does not overflow for a
    /// prediction below the clock limit.
    pub fn udp_delay(&self, predicted: u64) -> u64 {
        let wait = predicted + (predicted + 1) / 2;
        if wait < self.udp_minimum as u64 {
            self.udp_minimum as u64
        } else {
            wait
        }
    }
}

/// One input (`Input`), as the layers below and the caller hand it over.
pub enum Input<B, const S: usize> {
    Lookup(Lookup<S>),
    PartialRead {
        key: u64,
    },
    Established(Connection),
    Closed {
        key: u64,
    },
    ConnectFailed {
        local: Endpoint,
        remote: Endpoint,
    },
    AbortConnection {
        key: u64,
    },
    ServerIdlePolicy {
        milliseconds: u64,
    },
    Entropy {
        id: u16,
        port: u16,
    },
    Drain,
    /// Time moves on by `elapsed_ms` milliseconds (`Transition.tick`). The
    /// engine refuses, with no effect, a tick that would carry its clock to
    /// `CLOCK_LIMIT` (owner decision 1: fail closed past the machine limit).
    Tick {
        elapsed_ms: u64,
    },
    /// The driver's EDNS size fallback (`Transition.reduceUdp`, RFC 6891
    /// section 6.2.5): offer `size_bytes` for lookup `handle` from now on.
    /// The driver gives it only where `ReduceAllowed` holds; elsewhere the
    /// engine changes nothing.
    ReduceUdp {
        handle: u64,
        size_bytes: u16,
    },
    /// A message on `route` the codec could not decode
    /// (`Transition.malformed`, RFC 1035 section 4.1.1, RFC 6891 section
    /// 7). `octets` holds what arrived; `opt_present` is the codec's
    /// finding that it carried OPT (`DecodeFailure.optPresent`). The header,
    /// the questions and the OPT record the codec recovered are read from
    /// the octets, so they cannot disagree with them.
    Malformed {
        route: Route,
        octets: B,
        opt_present: bool,
    },
    /// The application answers the held question `handle`
    /// (`Transition.answer`, RFC 1034 section 4.3.2); a handle that names
    /// no live, connected question changes nothing (`staleAnswer`).
    Answer {
        handle: u64,
    },
}

/// What a response answers (`Origin`). The octets are handed back with
/// it, for the codec to build the reply from.
pub enum Origin<B> {
    /// A received message the codec could not decode: its octets and
    /// whether it carried OPT. The reply is FORMERR (`malformedOutput`).
    Malformed { octets: B, opt_present: bool },
    /// A decoded query: its octets and the reply's RCODE, with no answer
    /// or authority data and no additional addresses (`serverOutput` with
    /// that plan and no zone).
    Query { octets: B, rcode: u16 },
}

/// A query the server holds until it is answered (`Asked`, RFC 7766
/// section 6.2.1.1): its handle, the route the reply goes back on, the
/// query's octets and when it expires. The engine holds no zone yet, so
/// the row's zone snapshot is empty.
pub(crate) struct Asked<B> {
    pub(crate) handle: u64,
    pub(crate) route: Route,
    pub(crate) query: B,
    pub(crate) deadline: u64,
}

/// RFC 1035 section 4.1.1: RCODE 5, REFUSED. With no zone the server is
/// authoritative for nothing, so every held question is refused
/// (`primaryAuthorityPlan` of no zone).
pub(crate) const REFUSED: u16 = 5;

/// RFC 1035 section 4.1.1: RCODE 2, SERVFAIL, for a held question that
/// expires (`expireAsked`).
pub(crate) const SERVFAIL: u16 = 2;

/// One output (`Output`), as `Dns::step` hands it over: complete, with
/// nothing left to read from the engine.
pub enum Output<B> {
    /// A standard query (`queryMessage`): `id`, `question`, and an OPT
    /// offering `opt` octets when EDNS is on.
    Query {
        route: Route,
        id: u16,
        question: Question,
        opt: Option<u16>,
    },
    Connect {
        local: Endpoint,
        remote: Endpoint,
    },
    Close {
        key: u64,
    },
    Failed {
        handle: u64,
        why: Failure,
    },
    /// A response to send on `route` (`Output.respond`), with what it
    /// answers.
    Respond {
        route: Route,
        origin: Origin<B>,
    },
}

/// One output in the queue. A query holds its own question, as the spec's
/// queued message does: a reply can answer a transmission while its query
/// is still queued (`consumeAttempt`), and that query then stays queued
/// after its lookup finishes or its slot is reused (`clearQueries` drops by
/// route and ID, `table`'s `Test<Queued>` for `Pending`).
pub(crate) enum Queued<B> {
    Query {
        route: Route,
        id: u16,
        question: Question,
        opt: Option<u16>,
    },
    Connect {
        local: Endpoint,
        remote: Endpoint,
    },
    Close {
        key: u64,
    },
    Failed {
        handle: u64,
        why: Failure,
    },
    Respond {
        route: Route,
        origin: Origin<B>,
    },
}

impl<B> Queued<B> {
    /// RFC 7766 section 6.2.4: a write on connection `key` (`Output.uses`).
    pub(crate) fn uses(&self, key: u64) -> bool {
        match self {
            Queued::Query { route, .. } => route.is_tcp(key),
            Queued::Connect { .. } => false,
            Queued::Close { .. } => false,
            Queued::Failed { .. } => false,
            Queued::Respond { route, .. } => route.is_tcp(key),
        }
    }

    /// The output this queued one stands for.
    fn emit(self) -> Output<B> {
        match self {
            Queued::Query {
                route,
                id,
                question,
                opt,
            } => Output::Query {
                route,
                id,
                question,
                opt,
            },
            Queued::Connect { local, remote } => Output::Connect { local, remote },
            Queued::Close { key } => Output::Close { key },
            Queued::Failed { handle, why } => Output::Failed { handle, why },
            Queued::Respond { route, origin } => Output::Respond { route, origin },
        }
    }
}

/// One send in a lookup's log (`sentTo`): the server's index and the
/// transport.
#[derive(Clone, Copy)]
pub struct Sent {
    pub server: u8,
    pub tcp: bool,
}

impl Sent {
    pub const ZERO: Sent = Sent {
        server: 0,
        tcp: false,
    };
}

/// One in-flight transmission (`Attempt`). Its question is the lookup's
/// current question: a new question clears the attempts.
#[derive(Clone, Copy)]
pub struct Attempt {
    pub route: Route,
    pub id: u16,
    /// The UDP payload size offered in OPT, when OPT was sent.
    pub opt: Option<u16>,
    pub sent: u64,
}

impl Attempt {
    pub const ZERO: Attempt = Attempt {
        route: Route::Tcp { key: 0 },
        id: 0,
        opt: None,
        sent: 0,
    };
}

/// All memory for one outstanding lookup (`Pending`).
#[derive(Clone, Copy)]
pub struct Pending<const S: usize, const A: usize> {
    pub request: Lookup<S>,
    pub current: Name,
    pub attempts: [Attempt; A],
    pub attempt_count: usize,
    /// Servers removed after a failure, as a mask over `request.servers`.
    pub removed: u64,
    /// The servers tried in this round, latest first, as server indexes.
    pub round: [u8; S],
    pub round_count: usize,
    /// Every send of this lookup, oldest first (`sentTo`). At most
    /// `work_limit`, which is at most `A`.
    pub sent: [Sent; A],
    pub sent_count: usize,
    /// The sends to each server over UDP and over TCP: the counts of
    /// `sent` by server and transport, so that eligibility is one read.
    pub udp_sends: [u32; S],
    pub tcp_sends: [u32; S],
    pub next: u64,
    pub remaining: u32,
    pub tcp: bool,
    pub edns: bool,
    pub udp_size: u16,
    pub middle_size_tried: bool,
    /// The server that sent TC, as a server index.
    pub preferred: Option<u8>,
}

/// One row of the RTT prediction cache (`rtts`): the local endpoint a
/// query went from, the server, and the smoothed round trip in
/// milliseconds.
#[derive(Clone, Copy)]
pub struct Rtt {
    pub local: Endpoint,
    pub remote: Endpoint,
    pub value: u64,
}

impl Rtt {
    pub const ZERO: Rtt = Rtt {
        local: Endpoint::ZERO,
        remote: Endpoint::ZERO,
        value: 0,
    };

    /// The row for a query from `local`'s address to `remote` (`rttKey`).
    pub fn is_for(&self, local: &Endpoint, remote: &Endpoint) -> bool {
        if !self.local.same_addr(local) {
            return false;
        }
        self.remote.same(remote)
    }
}

/// The RTT prediction cache keeps the most recent 1024 endpoint pairs.
pub const RTT_ROWS: usize = 1024;

/// The engine. Hot fields first: the clock, the counts and the queues.
pub struct Dns<
    B,
    const L: usize,
    const S: usize,
    const A: usize,
    const C: usize,
    const Q: usize,
    const P: usize,
    const X: usize,
> {
    now: u64,
    connection_count: usize,
    opening_count: usize,
    /// `clientCredits`: the sum of `2 * remaining + 1` over the lookups.
    client_credits: u64,
    /// The one entropy draw not yet used (`draws`).
    draw: Option<(u16, u16)>,
    server_idle: Option<u64>,
    output: Queue<Queued<B>, Q>,
    /// The held questions (`asked`), oldest first. Every one is counted in
    /// `retainedCredits`, so they fit the `Q` rows the output queue has.
    asked: Queue<Asked<B>, Q>,
    /// The handle the next held question gets (`nextHandle`).
    next_handle: u64,
    config: Config<P, X>,
    /// The outstanding lookups (`lookups`), in stable slots.
    lookups: Slots<Pending<S, A>, L>,
    /// The RTT prediction cache (`rtts`), newest first.
    rtts: Slots<Rtt, RTT_ROWS>,
    connections: [Connection; C],
    opening: [Open; C],
}

/// The clock and every wait stay below this, so no sum of a clock, a wait
/// and an RTT-based retry delay overflows: 2^62 milliseconds is 146
/// million years.
pub const CLOCK_LIMIT: u64 = 4_611_686_018_427_387_904;

/// Usable query ports from 1024 up (RFC 5452 section 9.2).
const HIGH_PORTS: u64 = 64512;

impl<
    B,
    const L: usize,
    const S: usize,
    const A: usize,
    const C: usize,
    const Q: usize,
    const P: usize,
    const X: usize,
> Dns<B, L, S, A, C, Q, P, X>
{
    /// The engine in the spec's `Initial` state. None when the
    /// configuration is out of range or does not fit the tables: the
    /// output queue and the connection and open tables hold `max_retained`
    /// entries, the lookup table holds `max_lookups` lookups, a lookup's
    /// `A` rows hold its `work_limit` sends, and the excluded ports and
    /// the source ports of `max_lookups * work_limit` in-flight
    /// transmissions fit the ports from 1024 up, so a usable port is always
    /// free for a UDP send. The listener and unicast tables hold their
    /// counts, a question is held for a positive time below the clock
    /// limit and at least one can be held, and the tables meet
    /// `Config.Valid` and `ReplySources`
    /// (`tables_valid`).
    pub fn new(config: Config<P, X>) -> Option<Self> {
        if (config.work_limit == 0) | (config.max_retained == 0) | (config.udp_receive < 512) {
            return None;
        }
        if (config.max_lookups == 0) | (config.max_lookups as u64 > L as u64) {
            return None;
        }
        if (config.max_retained > C as u64) | (config.max_retained > Q as u64) {
            return None;
        }
        if (S > 64) | (config.work_limit as u64 > A as u64) {
            return None;
        }
        if (config.udp_minimum < 2000) | (config.udp_minimum > 5000) {
            return None;
        }
        if (config.no_history < 5000) | (config.no_history > 10000) {
            return None;
        }
        if (config.retry_limit == 0) | (config.tcp_wait == 0) | (config.tcp_wait >= CLOCK_LIMIT) {
            return None;
        }
        if (config.source_count > P) | (config.excluded_count > X) {
            return None;
        }
        if (L as u64 >= HIGH_PORTS) | (config.excluded_count as u64 >= HIGH_PORTS) {
            return None;
        }
        let in_flight = config.max_lookups as u64 * config.work_limit as u64;
        if in_flight + config.excluded_count as u64 >= HIGH_PORTS {
            return None;
        }
        if (config.listener_count > P) | (config.unicast_count > P) {
            return None;
        }
        if (config.server_hold_ms == 0)
            | (config.server_hold_ms >= CLOCK_LIMIT)
            | (config.held_max == 0)
        {
            return None;
        }
        if !config.tables_valid() {
            return None;
        }
        Some(Dns {
            now: 0,
            connection_count: 0,
            opening_count: 0,
            client_credits: 0,
            draw: None,
            server_idle: None,
            output: Queue::new(),
            asked: Queue::new(),
            next_handle: 0,
            config,
            lookups: Slots::new(lookup::empty()),
            rtts: Slots::new(Rtt::ZERO),
            connections: [Connection::ZERO; C],
            opening: [Open::ZERO; C],
        })
    }

    /// The current question of the lookup in slot `slot`: what a query it
    /// sends now asks.
    fn question(&self, slot: u16) -> Question {
        let at = slot as usize;
        if at >= L {
            return Question {
                name: Name::ROOT,
                qtype: 0,
                qclass: 0,
            };
        }
        let row = &self.lookups.rows[at];
        Question {
            name: row.current,
            qtype: row.request.question.qtype,
            qclass: row.request.question.qclass,
        }
    }

    /// One input, at most one output (`Interface.Engine.step`).
    pub fn step(&mut self, input: Input<B, S>) -> Option<Output<B>>
    where
        B: Octets,
    {
        match input {
            Input::Lookup(request) => self.lookup(request),
            Input::PartialRead { .. } => None,
            Input::Established(connection) => {
                self.established(connection);
                None
            }
            Input::Closed { key } => {
                self.lose_connection(key);
                None
            }
            Input::ConnectFailed { local, remote } => {
                self.remove_opening(&local, &remote);
                None
            }
            Input::AbortConnection { key } => {
                self.abort_connection(key);
                None
            }
            Input::ServerIdlePolicy { milliseconds } => {
                self.server_idle = Some(milliseconds);
                None
            }
            Input::Entropy { id, port } => {
                self.entropy(id, port);
                None
            }
            Input::Tick { elapsed_ms } => {
                if elapsed_ms < CLOCK_LIMIT - self.now {
                    self.tick(elapsed_ms);
                }
                None
            }
            Input::ReduceUdp { handle, size_bytes } => {
                self.reduce_udp(handle, size_bytes);
                None
            }
            Input::Drain => match self.output.pop() {
                None => None,
                Some(queued) => Some(queued.emit()),
            },
            Input::Malformed {
                route,
                octets,
                opt_present,
            } => {
                self.malformed(route, octets, opt_present);
                None
            }
            Input::Answer { handle } => {
                self.answer(handle);
                None
            }
        }
    }

    /// The clock.
    pub fn now(&self) -> u64 {
        self.now
    }

    /// Queued outputs.
    pub fn queued(&self) -> usize {
        self.output.len()
    }

    /// Whether a drain gives an output now.
    pub fn holds(&self) -> bool {
        !self.output.is_empty()
    }

    /// Outstanding lookups.
    pub fn lookups(&self) -> usize {
        self.lookups.count
    }

    /// Live connections.
    pub fn connections(&self) -> usize {
        self.connection_count
    }

    /// Pending TCP opens.
    pub fn opening(&self) -> usize {
        self.opening_count
    }

    /// Held questions.
    pub fn held(&self) -> usize {
        self.asked.len()
    }

    /// `retainedCredits`: queued outputs, held questions, connections,
    /// opens and the credits reserved by live lookups.
    pub fn retained(&self) -> u64 {
        let queues = self.output.len() as u64 + self.asked.len() as u64;
        let fixed = queues + self.connection_count as u64 + self.opening_count as u64;
        fixed + self.client_credits
    }

    /// `CreditRoom`.
    pub fn credit_room(&self) -> bool {
        self.retained() < self.config.max_retained
    }

    /// `LookupRoom`: fewer than `max_lookups` lookups, and the credits a
    /// new lookup reserves are free.
    pub fn lookup_room(&self) -> bool {
        if self.lookups.count as u64 >= self.config.max_lookups as u64 {
            return false;
        }
        let reserve = 2 * self.config.work_limit as u64 + 1;
        if reserve > self.config.max_retained {
            return false;
        }
        self.retained() <= self.config.max_retained - reserve
    }

    /// `Transition.entropy`, for the one draw slot the driver fills only
    /// when it is empty (`InputBelow`).
    fn entropy(&mut self, id: u16, port: u16) {
        match self.draw {
            Some(_) => {}
            None => self.draw = Some((id, port)),
        }
    }

    /// `enqueue`: a full queue cannot happen while credit is reserved, and
    /// then the output is dropped.
    fn enqueue(&mut self, output: Queued<B>) {
        let _ = self.output.push(output);
    }

    /// `DnsEngine.established`: keep the connection and satisfy its open.
    fn established(&mut self, connection: Connection) {
        if self.connection_count < C {
            self.connections[self.connection_count] = connection;
            self.connection_count += 1;
        }
        self.remove_opening(&connection.local, &connection.remote);
    }

    /// Whether connection `key` is live.
    pub fn has_connection(&self, key: u64) -> bool {
        table::any(&self.connections, self.connection_count, &table::KeyIs(key))
    }

    /// `Transition.abortConnection`: close a live connection.
    fn abort_connection(&mut self, key: u64) {
        if self.has_connection(key) {
            self.lose_connection(key);
            self.enqueue(Queued::Close { key });
        }
    }

    /// `loseConnection`: drop the connection, the questions held on it,
    /// its unsent writes, and reschedule the lookups that had a
    /// transmission on it.
    fn lose_connection(&mut self, key: u64) {
        self.connection_count = table::remove(
            &mut self.connections,
            self.connection_count,
            &table::KeyIs(key),
        );
        table::drop_where(&mut self.asked, &table::Uses(key));
        table::drop_where(&mut self.output, &table::Uses(key));
        lookup::lose_all(&mut self.lookups, key, self.now);
    }

    /// Drop the pending opens from `local` to `remote`.
    fn remove_opening(&mut self, local: &Endpoint, remote: &Endpoint) {
        let between = table::Between {
            local: *local,
            remote: *remote,
        };
        self.opening_count = table::remove(&mut self.opening, self.opening_count, &between);
    }

    /// `Transition.lookup` and its alternatives: a duplicate handle is
    /// ignored, no room answers busy at once, an invalid request fails,
    /// an expired one times out, and a valid one begins.
    fn lookup(&mut self, request: Lookup<S>) -> Option<Output<B>> {
        if self.handle_in_use(request.handle) {
            return None;
        }
        if !self.lookup_room() {
            return Some(Output::Failed {
                handle: request.handle,
                why: Failure::Busy,
            });
        }
        self.admit(request);
        None
    }

    /// A lookup with a free handle and room for its credits.
    fn admit(&mut self, request: Lookup<S>) {
        if !lookup::valid(&request) {
            self.enqueue(Queued::Failed {
                handle: request.handle,
                why: Failure::BadRequest,
            });
        } else if request.deadline <= self.now {
            self.enqueue(Queued::Failed {
                handle: request.handle,
                why: Failure::Timeout,
            });
        } else {
            self.begin(&request);
        }
    }

    /// `beginLookup`.
    fn begin(&mut self, request: &Lookup<S>) {
        let slot = self.lookups.free();
        if slot < L {
            lookup::begin(
                &mut self.lookups.rows[slot],
                request,
                self.now,
                self.config.work_limit,
                self.config.udp_receive,
            );
            self.lookups.take_free();
            self.client_credits += 2 * self.config.work_limit as u64 + 1;
        }
    }

    /// `Transition.reduceUdp`: the lookup `handle` offers `size` octets
    /// from now on, for one unit of its work, where `ReduceAllowed` holds.
    fn reduce_udp(&mut self, handle: u64, size: u16) {
        let at = self.lookups.find(&table::HandleIs(handle));
        if at < self.lookups.count {
            let slot = self.lookups.slot(at);
            if slot < L {
                let allowed = lookup::reduce_allowed(
                    &self.lookups.rows[slot],
                    self.now,
                    size,
                    self.config.udp_receive,
                );
                if allowed {
                    self.reduce_row(slot, size);
                }
            }
        }
    }

    /// The row in slot `slot` offers `size` octets and has one unit of
    /// work less, with its two credits (`pendingCredits`).
    fn reduce_row(&mut self, slot: usize, size: u16) {
        self.lookups.rows[slot].udp_size = size;
        self.spend(slot);
    }

    /// Whether an outstanding lookup has handle `handle`.
    fn handle_in_use(&self, handle: u64) -> bool {
        self.lookups.any(&table::HandleIs(handle))
    }
}
