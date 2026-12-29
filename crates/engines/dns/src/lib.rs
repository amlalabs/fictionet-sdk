#![no_std]
//! The DNS endpoint engine (RFC 1034, RFC 1035, RFC 2181, RFC 6891,
//! RFC 7766), written from `crates/engines/dns/verification/DnsEngineSpec.lean`.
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
pub mod query;
mod reply;
pub mod responder;
mod retry;
mod rtt;
mod slots;
mod table;
mod tick;
mod wake;
mod zones;

pub use names::Name;
pub use reply::Taken;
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

    /// Whether every octet of the address is zero: the unspecified
    /// address of its family.
    pub fn unspecified(&self) -> bool {
        let a = self.addr;
        let four = a[0] | a[1] | a[2] | a[3];
        if !self.wide {
            return four == 0;
        }
        let rest = a[4] | a[5] | a[6] | a[7] | a[8] | a[9] | a[10] | a[11];
        let last = a[12] | a[13] | a[14] | a[15];
        (four | rest | last) == 0
    }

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
    /// For each server, the address the IP layer sends to it from (RFC
    /// 6724 section 5, rule 2: "Prefer appropriate scope"; RFC 1122
    /// section 3.3.4.3), or an unspecified address when it names none:
    /// then the first source of the server's family is taken.
    pub sources: [Address; S],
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
    /// IP's legal local unicast source addresses (`unicastAddresses`, RFC
    /// 2181 section 4.1): the first `unicast_count`.
    pub unicast: [Address; P],
    pub unicast_count: usize,
}

impl<const P: usize, const X: usize> Config<P, X> {
    /// `Config.Valid` on the tables (RFC 2181 section 4.1): every source
    /// is a bound endpoint (no port 0) on one of the host's unicast
    /// addresses.
    fn tables_valid(&self) -> bool {
        if table::any(&self.sources, self.source_count, &table::OnPort(0)) {
            return false;
        }
        let foreign = table::Foreign {
            unicast: self.unicast,
            count: self.unicast_count,
        };
        !table::any(&self.sources, self.source_count, &foreign)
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
pub enum Input<const S: usize> {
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
    /// One entropy draw (`Transition.entropy`): a query ID and a source
    /// port (RFC 5452 section 9.2), and the case bits of the query's name
    /// ([`Name::with_case`], draft-vixie-dnsext-dns0x20).
    Entropy {
        id: u16,
        port: u16,
        case: [u8; 32],
    },
    Drain,
    /// Time moves on by `elapsed_ms` milliseconds (`Transition.tick`). The
    /// engine refuses, with no effect, a tick that would carry its clock to
    /// `CLOCK_LIMIT` (it fails closed past the machine limit).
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
    /// The caller no longer wants lookup `handle`: it ends with no result,
    /// and nothing more is sent or reported for it.
    Cancel {
        handle: u64,
    },
}

/// One output (`Output`), as `Dns::step` hands it over: complete, with
/// nothing left to read from the engine.
pub enum Output {
    /// A standard query (`queryMessage`) of lookup `handle`: `id`,
    /// `question`, and an OPT offering `opt` octets when EDNS is on.
    Query {
        handle: u64,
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
}

/// One output in the queue. A query holds its own question, as the spec's
/// queued message does: a reply can answer a transmission while its query
/// is still queued (`consumeAttempt`), and that query then stays queued
/// while its lookup goes on. It names the lookup that sent it, `handle`,
/// so the caller can tell whose it is, and a lookup that ends or is
/// cancelled takes its queued queries back (`QueryOf`): none goes out
/// under a later lookup with the same handle.
pub(crate) enum Queued {
    Query {
        handle: u64,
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
}

impl Copy for Queued {}

impl Clone for Queued {
    fn clone(&self) -> Self {
        *self
    }
}

impl Queued {
    /// RFC 7766 section 6.2.4: a write on connection `key` (`Output.uses`).
    pub(crate) fn uses(&self, key: u64) -> bool {
        match self {
            Queued::Query { route, .. } => route.is_tcp(key),
            Queued::Connect { .. } => false,
            Queued::Close { .. } => false,
            Queued::Failed { .. } => false,
        }
    }

    /// The handle of a query queued on TCP connection `key`.
    fn tcp_query_on(&self, key: u64) -> Option<u64> {
        match self {
            Queued::Query { handle, route, .. } => {
                if route.is_tcp(key) {
                    Some(*handle)
                } else {
                    None
                }
            }
            Queued::Connect { .. } => None,
            Queued::Close { .. } => None,
            Queued::Failed { .. } => None,
        }
    }

    /// The output this queued one stands for.
    fn emit(self) -> Output {
        match self {
            Queued::Query {
                handle,
                route,
                id,
                question,
                opt,
            } => Output::Query {
                handle,
                route,
                id,
                question,
                opt,
            },
            Queued::Connect { local, remote } => Output::Connect { local, remote },
            Queued::Close { key } => Output::Close { key },
            Queued::Failed { handle, why } => Output::Failed { handle, why },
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

/// One entropy draw: a query ID, a source port and the case bits of the
/// query's name.
#[derive(Clone, Copy)]
pub struct Draw {
    pub id: u16,
    pub port: u16,
    pub case: [u8; 32],
}

/// One in-flight transmission (`Attempt`). Its question is the lookup's
/// current question: a new question clears the attempts. Its name went out
/// with the case bits `case` ([`Name::with_case`]).
#[derive(Clone, Copy)]
pub struct Attempt {
    pub route: Route,
    pub id: u16,
    /// The UDP payload size offered in OPT, when OPT was sent.
    pub opt: Option<u16>,
    pub sent: u64,
    pub case: [u8; 32],
}

impl Attempt {
    pub const ZERO: Attempt = Attempt {
        route: Route::Tcp { key: 0 },
        id: 0,
        opt: None,
        sent: 0,
        case: [0; 32],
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
    /// RFC 1035 section 7.2: for each server, the time from which a UDP
    /// query may go to it again: its last UDP query's send time plus that
    /// query's retry wait, or the time of a reply from it, whichever came
    /// last.
    pub server_next: [u64; S],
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
    draw: Option<Draw>,
    server_idle: Option<u64>,
    output: Queue<Queued, Q>,
    config: Config<P, X>,
    /// The outstanding lookups (`lookups`), in stable slots.
    lookups: Slots<Pending<S, A>, L>,
    /// The RTT prediction cache (`rtts`), newest first.
    rtts: Slots<Rtt, RTT_ROWS>,
    connections: [Connection; C],
    opening: [Open; C],
}

impl<
    const L: usize,
    const S: usize,
    const A: usize,
    const C: usize,
    const Q: usize,
    const P: usize,
    const X: usize,
> Clone for Dns<L, S, A, C, Q, P, X>
{
    fn clone(&self) -> Self {
        Self {
            now: self.now,
            connection_count: self.connection_count,
            opening_count: self.opening_count,
            client_credits: self.client_credits,
            draw: self.draw,
            server_idle: self.server_idle,
            output: self.output.clone(),
            config: self.config,
            lookups: self.lookups.clone(),
            rtts: self.rtts.clone(),
            connections: self.connections,
            opening: self.opening,
        }
    }
}

/// The clock and every wait stay below this, so no sum of a clock, a wait
/// and an RTT-based retry delay overflows: 2^62 milliseconds is 146
/// million years.
pub const CLOCK_LIMIT: u64 = 4_611_686_018_427_387_904;

/// The shortest configurable UDP retry delay, in milliseconds.
pub const UDP_MINIMUM_LOWER_MS: u32 = 2_000;
const UDP_MINIMUM_UPPER_MS: u32 = 5_000;
/// The smallest configurable RTT estimate without sample history, in milliseconds.
pub const NO_HISTORY_LOWER_MS: u32 = 5_000;
const NO_HISTORY_UPPER_MS: u32 = 10_000;

/// Whether the configured retry timing fits the resolver's scheduling bounds.
#[must_use]
pub const fn timers_valid(
    udp_minimum: u32,
    no_history: u32,
    retry_limit: u32,
    tcp_wait: u64,
) -> bool {
    (udp_minimum >= UDP_MINIMUM_LOWER_MS)
        & (udp_minimum <= UDP_MINIMUM_UPPER_MS)
        & (no_history >= NO_HISTORY_LOWER_MS)
        & (no_history <= NO_HISTORY_UPPER_MS)
        & (retry_limit != 0)
        & (tcp_wait != 0)
        & (tcp_wait < CLOCK_LIMIT)
}

/// Usable query ports from 1024 up (RFC 5452 section 9.2).
const HIGH_PORTS: u64 = 64512;

impl<
    const L: usize,
    const S: usize,
    const A: usize,
    const C: usize,
    const Q: usize,
    const P: usize,
    const X: usize,
> Dns<L, S, A, C, Q, P, X>
{
    /// The engine in the spec's `Initial` state. None when the
    /// configuration is out of range or does not fit the tables: the
    /// output queue and the connection and open tables hold `max_retained`
    /// entries, the lookup table holds `max_lookups` lookups, a lookup's
    /// `A` rows hold its `work_limit` sends, and the excluded ports and
    /// the source ports of `max_lookups * work_limit` in-flight
    /// transmissions fit the ports from 1024 up, so a usable port is always
    /// free for a UDP send. The unicast table holds its count, and the
    /// tables meet `Config.Valid` (`tables_valid`).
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
        if !timers_valid(
            config.udp_minimum,
            config.no_history,
            config.retry_limit,
            config.tcp_wait,
        ) {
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
        if config.unicast_count > P {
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
    pub fn step(&mut self, input: Input<S>) -> Option<Output> {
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
            Input::Entropy { id, port, case } => {
                self.entropy(Draw { id, port, case });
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
            Input::Cancel { handle } => {
                self.cancel(handle);
                None
            }
            Input::Drain => match self.output.pop() {
                None => None,
                Some(queued) => Some(queued.emit()),
            },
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

    /// The handle of the lookup at list position `at`, the position
    /// `reply_lookup` gives, or None past the list.
    pub fn handle_at(&self, at: usize) -> Option<u64> {
        if at >= self.lookups.count {
            return None;
        }
        let slot = self.lookups.slot(at);
        if slot >= L {
            return None;
        }
        Some(self.lookups.rows[slot].request.handle)
    }

    /// Live connections.
    pub fn connections(&self) -> usize {
        self.connection_count
    }

    /// Pending TCP opens.
    pub fn opening(&self) -> usize {
        self.opening_count
    }

    /// `retainedCredits`: queued outputs, connections, opens and the
    /// credits reserved by live lookups.
    pub fn retained(&self) -> u64 {
        let queues = self.output.len() as u64;
        let fixed = queues + self.connection_count as u64 + self.opening_count as u64;
        fixed + self.client_credits
    }

    /// `CreditRoom`.
    pub fn credit_room(&self) -> bool {
        self.retained() < self.config.max_retained
    }

    /// Whether one more output fits the queue beside the result of every
    /// live lookup: a lookup's result (`Failed`) is never dropped, so each
    /// live lookup holds a place for it, and every other output waits
    /// while the queue has no place left.
    pub fn room(&self) -> bool {
        self.lookups.count < Q - self.output.len()
    }

    /// `LookupRoom`: fewer than `max_lookups` lookups, the credits a new
    /// lookup reserves are free, and the queue has a place for its result
    /// and one more output.
    pub fn lookup_room(&self) -> bool {
        if self.lookups.count as u64 >= self.config.max_lookups as u64 {
            return false;
        }
        if self.lookups.count + 1 >= Q - self.output.len() {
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
    fn entropy(&mut self, draw: Draw) {
        match self.draw {
            Some(_) => {}
            None => self.draw = Some(draw),
        }
    }

    /// `enqueue`: every caller has checked the place it takes (`room`, or
    /// the place a finishing lookup held for its result), so the queue is
    /// never full here.
    fn enqueue(&mut self, output: Queued) {
        let _ = self.output.push(output);
    }

    /// `DnsEngine.established`: keep the connection and satisfy its open. A
    /// key names one connection (the driver's identity contract, RFC 7766
    /// section 6.2.1.1): a connection whose key is already live is not
    /// kept, so the first one keeps the key.
    fn established(&mut self, connection: Connection) {
        if (self.connection_count < C) & !self.has_connection(connection.key) {
            self.connections[self.connection_count] = connection;
            self.connection_count += 1;
        }
        self.remove_opening(&connection.local, &connection.remote);
    }

    /// Whether connection `key` is live.
    pub fn has_connection(&self, key: u64) -> bool {
        table::any(&self.connections, self.connection_count, &table::KeyIs(key))
    }

    /// `Transition.abortConnection`: close a live connection. With no
    /// place in the queue for the close the abort is refused, with no
    /// effect: the driver drains the queue and asks again.
    fn abort_connection(&mut self, key: u64) {
        if self.has_connection(key) & self.room() {
            self.lose_connection(key);
            self.enqueue(Queued::Close { key });
        }
    }

    /// `loseConnection`: drop the connection, its unsent writes, and reschedule the lookups that had a
    /// transmission on it. A query still queued on it never went out: its lookup gets back the TCP
    /// send it counted to the connection's server first (`release_unsent`).
    fn lose_connection(&mut self, key: u64) {
        self.release_unsent(key);
        self.connection_count = table::remove(
            &mut self.connections,
            self.connection_count,
            &table::KeyIs(key),
        );
        table::drop_where(&mut self.output, &table::Uses(key));
        lookup::lose_all(&mut self.lookups, key, self.now);
    }

    /// Board decision (lost-unsent TCP queries, option (a)): every query still
    /// queued on connection `key` is one its lookup counted as a TCP send to
    /// the connection's server but that never went out; the lookup gets that
    /// send back (`lookup::unsend`), so its TCP count is of queries the driver
    /// took. The queue goes round once and keeps its order.
    fn release_unsent(&mut self, key: u64) {
        let remote = match reply::connection_remote(&self.connections, self.connection_count, key) {
            Some(remote) => remote,
            None => return,
        };
        let mut left = self.output.len();
        while left > 0 {
            match self.output.pop() {
                Some(item) => {
                    match item.tcp_query_on(key) {
                        Some(handle) => self.unsend(handle, &remote),
                        None => {}
                    }
                    let _ = self.output.push(item);
                }
                None => {}
            }
            left -= 1;
        }
    }

    /// One TCP send to `remote` that never went out leaves the live lookup
    /// with handle `handle`, if there is one.
    fn unsend(&mut self, handle: u64, remote: &Endpoint) {
        let at = self.lookups.find(&table::HandleIs(handle));
        if at < self.lookups.count {
            let slot = self.lookups.slot(at);
            if slot < L {
                let server = reply::server_at(&self.lookups.rows[slot], remote);
                lookup::unsend(&mut self.lookups.rows[slot], server);
            }
        }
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
    fn lookup(&mut self, request: Lookup<S>) -> Option<Output> {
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
            let unreachable = self.config.unreachable(request);
            lookup::begin(
                &mut self.lookups.rows[slot],
                request,
                self.now,
                self.config.work_limit,
                self.config.udp_receive,
                unreachable,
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

    /// `Input::Cancel`: the lookup with handle `handle` leaves the list
    /// with its credits and its queued queries leave the queue, so nothing
    /// more is sent or reported for it. With no live lookup of that handle
    /// the result its ended lookup left queued leaves the queue instead. A
    /// live lookup's cancel never takes the result an earlier lookup with
    /// the same handle left queued. `lookup` keeps handles distinct, so at
    /// most one lookup leaves.
    fn cancel(&mut self, handle: u64) {
        let credits = lookup::remove_handle(&mut self.lookups, handle);
        if credits > 0 {
            self.client_credits -= credits;
            table::drop_where(&mut self.output, &table::QueryOf(handle));
        } else {
            table::drop_where(&mut self.output, &table::OwnedBy(handle));
        }
    }

    /// Whether an outstanding lookup has handle `handle`.
    fn handle_in_use(&self, handle: u64) -> bool {
        self.lookups.any(&table::HandleIs(handle))
    }
}
