//! Programs that run DNS engines on a machine: the engine decides, and the
//! driver here carries its queries, answers, and exchanges as packets.
//!
//! A driver holds the machine's engines, UDP port 53, TCP clients, and
//! exchanges. Its step gathers network input and runs the engines in order.
//! Other procs put queries at its shared door and ring the driver; answers
//! return when the driver rings the callers.
//!
//! Locks are taken in one order: a zone's own lock (a
//! [`Lazy`](fictionet::stdlib::services::dns::zone::Lazy) zone asking its
//! provider, or zone data an authority learns from real servers
//! filing a lookup's response), then the network's lock (a provider
//! placing a host). Nothing that holds the network's lock calls into an
//! engine. A lookup runs in a job of its own, with no lock held.

use std::collections::{BTreeMap, HashMap, VecDeque};
use std::hash::Hash;
use std::net::SocketAddr;
use std::sync::{Arc, Weak};
use std::task::Poll;
use std::time::{Duration, SystemTime};

use fictionet::stdlib::codec::{Decode, Step as Decoded};
use fictionet::stdlib::network::Transport;
use fictionet::stdlib::network::{ConnError, Connection, DatagramSocket, tcp, udp};
use fictionet::stdlib::protocols::dns::dnssec::Ring;
use fictionet::stdlib::protocols::dns::{Framing, Parsed, Queries, Request, stream_framed};
use fictionet::stdlib::services::dns::authority::{Authority, AuthorityEngine, ServerConfig};
use fictionet::stdlib::services::dns::resolver::{Config, Resolver};
use fictionet::stdlib::services::dns::{
    Action, Client, Engine, Event, ExchangeFailure, Generation, Input, Looked, Lookup, Session,
    Token, Transmit, WallClock,
};
use fictionet::sync::Mutex;
use fictionet::time::Instant;
use fictionet::world::{Env, ProcId, Step};
use fictionet::{Charge, Cx, Outside};
use fictionet_buf::{Audit, Held};

use super::super::{Endpoints, Program};
use super::session::Namespace;
use super::upstream::Upstream;

/// The port DNS servers answer on (RFC 1035 §4.2).
const PORT: u16 = 53;

/// The first port a resolver's UDP exchanges may leave from: RFC 6056
/// §3.2 has ephemeral ports drawn from the whole range 1024 to 65535.
const FIRST_PORT: u16 = 1024;

/// How many bytes a DNS-over-TCP connection reads at a time.
const READ_BUFFER: usize = 4096;

/// A world's callback for an engine's events.
type OnEvent = Arc<dyn Fn(&Event) + Send + Sync>;

// ---------------------------------------------------------------------------
// Authoritative

/// A program that answers as an authoritative server: an
/// [`Authority`] in an [`AuthorityEngine`], on UDP and TCP port 53 of each
/// machine it runs on.
///
/// Each machine has its own engine, for its own address. The authority's
/// lookups, its questions to a server of a zone, go to the
/// [`upstream`](Self::upstream), and the engine files what
/// comes back; without one, no answer comes and the engine gives up on
/// them at its deadline. A TCP connection stays open after a
/// response until the client closes it or it is idle for
/// [`Limits::dns_tcp_idle`](super::super::Limits::dns_tcp_idle)
/// (RFC 7766 §6.2.3), and its queries may be pipelined. Its buffers are
/// charged to its sandbox's budget
/// ([`Limits::sandbox_budget`](super::super::Limits::sandbox_budget)), and
/// it counts toward the per-peer connection limit.
pub struct Authoritative<A: Authority> {
    authority: Arc<A>,
    server: ServerConfig,
    upstream: Option<Arc<dyn Upstream>>,
    namespace: Option<Namespace>,
    on_event: Option<OnEvent>,
}

impl<A: Authority> Authoritative<A> {
    /// A server answering as `authority`, with the front `server`.
    pub fn new(authority: A, server: ServerConfig) -> Authoritative<A> {
        Authoritative {
            authority: Arc::new(authority),
            server,
            upstream: None,
            namespace: None,
            on_event: None,
        }
    }

    /// Puts the authority's lookups to `upstream`.
    pub fn upstream(self, upstream: impl Upstream) -> Authoritative<A> {
        Authoritative {
            upstream: Some(Arc::new(upstream)),
            ..self
        }
    }

    /// Answers for the sessions of `namespace`: when it advances, the
    /// authority drops what its lookups filed, and the engine
    /// abandons its lookups and asks again in the new session.
    pub fn namespace(self, namespace: &Namespace) -> Authoritative<A> {
        Authoritative {
            namespace: Some(namespace.clone()),
            ..self
        }
    }

    /// Calls `f` with each event the engine reports, in order. It runs
    /// while the engine waits, so it must return quickly and must not put
    /// a query to this program.
    pub fn on_event(self, f: impl Fn(&Event) + Send + Sync + 'static) -> Authoritative<A> {
        Authoritative {
            on_event: Some(Arc::new(f)),
            ..self
        }
    }
}

impl<A: Authority> Program for Authoritative<A> {
    type Work = Serving<AuthorityEngine<Arc<A>>>;
    fn run(&self, fcx: Cx, machine: Endpoints) -> Self::Work {
        let (authority, server) = (self.authority.clone(), self.server.clone());
        let local = SocketAddr::new(machine.addr, PORT);
        let make = move |session: Session| {
            let mut engine = AuthorityEngine::new(authority.clone(), server.clone(), local);
            engine.advance(session);
            Ok(engine)
        };
        let driver = Arc::new(Driver {
            fcx: fcx.clone(),
            machine,
            make: Box::new(make),
            // An authority reads no dates, so its first session's clock is
            // never used.
            first: Session {
                generation: Generation(0),
                clock: WallClock {
                    start: SystemTime::UNIX_EPOCH,
                },
            },
            namespace: self.namespace.clone(),
            on_event: self.on_event.clone(),
            carrier: Carrier::Upstream(self.upstream.clone()),
            door: Mutex::new(Door::default()),
        });
        Serving(driver.start(Box::new(Whole)))
    }
}

// ---------------------------------------------------------------------------
// Recursive

/// A program that answers as a recursive resolver: a [`Resolver`] on UDP
/// and TCP port 53 of each machine it runs on.
///
/// The resolver's questions to other servers leave the machine as real
/// packets: over UDP from a port drawn from the run's entropy, or over TCP
/// with [`tcp::Endpoint::connect`]. A TCP reset or an ICMP error on connect
/// fails the exchange at once. UDP sockets do not report ICMP errors, so a
/// UDP exchange fails only when the resolver's deadline passes. A question
/// to an address of the family this machine lacks fails at once, as on a
/// machine with no route for that family. So the same resolver works
/// against authoritative programs on other hosts, against a real server
/// attached with [`Net::route`](super::super::Net::route), or against
/// nothing, and the network's dissector sees its exchanges.
///
/// Each machine has one engine, and so one cache, by default.
/// [`partition`](Self::partition) gives each machine one engine per key
/// instead. Each engine's cache is charged to a budget of its own, of
/// [`max_cache_bytes`](Config::max_cache_bytes), which the world's
/// resolver owns: no sandbox pays for what the cache holds. A budget with
/// no room for the cache's index ([`CacheTooSmall`]) fails the program
/// when its first engine is made, with that error, which ends the world's
/// run. TCP connections are kept open and pipelined as [`Authoritative`]
/// keeps them.
///
/// [`CacheTooSmall`]: fictionet::stdlib::services::dns::resolver::CacheTooSmall
pub struct Recursive {
    config: Config,
    clock: WallClock,
    partition: Arc<dyn Fn() -> Box<dyn Partition> + Send + Sync>,
    namespace: Option<Namespace>,
    on_event: Option<OnEvent>,
    drivers: Drivers,
}

/// The drivers of one [`Recursive`], for its [`ResolverHandle`]s.
type Drivers = Arc<Mutex<Vec<Weak<Driver<Resolver>>>>>;

impl Recursive {
    /// A resolver behaving as `config`, checking signatures against dates
    /// from `clock`.
    pub fn new(config: Config, clock: WallClock) -> Recursive {
        Recursive {
            config,
            clock,
            partition: Arc::new(|| Box::new(Whole) as Box<dyn Partition>),
            namespace: None,
            on_event: None,
            drivers: Arc::default(),
        }
    }

    /// One engine, with its own cache, for each value of `key` on each
    /// machine, instead of one per machine.
    pub fn partition<K, F>(self, key: F) -> Recursive
    where
        K: Hash + Eq + Send + 'static,
        F: Fn(&Client) -> K + Send + Sync + 'static,
    {
        let key: Arc<dyn Fn(&Client) -> K + Send + Sync> = Arc::new(key);
        Recursive {
            partition: Arc::new(move || {
                Box::new(ByKey {
                    key: key.clone(),
                    engines: HashMap::new(),
                }) as Box<dyn Partition>
            }),
            ..self
        }
    }

    /// One engine for each sandbox, by [`Client::sandbox`], and one for
    /// every client that is no sandbox: sandboxes can neither warm nor
    /// probe each other's caches, as with a public resolver.
    pub fn per_sandbox(self) -> Recursive {
        self.partition(|client: &Client| client.sandbox.as_ref().map(|sandbox| sandbox.id))
    }

    /// Answers for the sessions of `namespace`: when it advances, every
    /// engine abandons its exchanges, empties its cache, starts the queries
    /// still waiting again, and checks signatures against the new
    /// session's clock.
    pub fn namespace(self, namespace: &Namespace) -> Recursive {
        Recursive {
            namespace: Some(namespace.clone()),
            ..self
        }
    }

    /// Calls `f` with each event the engines report, in order. It runs
    /// while the engine waits, so it must return quickly and must not put
    /// a query to this program.
    pub fn on_event(self, f: impl Fn(&Event) + Send + Sync + 'static) -> Recursive {
        Recursive {
            on_event: Some(Arc::new(f)),
            ..self
        }
    }

    /// A handle that puts queries to this resolver's engines from other
    /// fronts, such as DNS over TLS or over HTTPS on the same host. It
    /// reaches the engines once the program runs.
    pub fn handle(&self) -> ResolverHandle {
        ResolverHandle {
            drivers: self.drivers.clone(),
        }
    }
}

impl Program for Recursive {
    type Work = Serving<Resolver>;
    fn run(&self, fcx: Cx, machine: Endpoints) -> Self::Work {
        let config = self.config.clone();
        let budgets = fcx.budgets().clone();
        let make = move |session: Session| {
            let mut engine = Resolver::new(config.clone(), Ring, session.clock, &budgets)?;
            engine.advance(session);
            Ok(engine)
        };
        let driver = Arc::new(Driver {
            fcx: fcx.clone(),
            machine,
            make: Box::new(make),
            first: Session {
                generation: Generation(0),
                clock: self.clock,
            },
            namespace: self.namespace.clone(),
            on_event: self.on_event.clone(),
            carrier: Carrier::Packets,
            door: Mutex::new(Door::default()),
        });
        let mut drivers = self.drivers.lock();
        drivers.retain(|driver| driver.strong_count() > 0);
        drivers.push(Arc::downgrade(&driver));
        let partition = (self.partition)();
        Serving(driver.start(partition))
    }
}

/// Puts queries to a running [`Recursive`]'s engines, as a DNS-over-TLS or
/// DNS-over-HTTPS front on the same host does. See [`Recursive::handle`].
#[derive(Clone)]
pub struct ResolverHandle {
    drivers: Drivers,
}

impl ResolverHandle {
    /// A step that gives the reply to the query `bytes` from `client`, in
    /// any world, as the resolver would
    /// send it over `client`'s transport: the same engine, cache, and
    /// rendering as for a query over UDP or TCP to the address
    /// `client.local` names.
    ///
    /// The answer is `None` when no machine of the resolver has that
    /// address, or not yet; when the resolver drops the query unanswered,
    /// as it does a message shorter than a header or a response
    /// ([`Request::parse`] gives silence); or when the resolver stops.
    /// Cancelling the step before it is done withdraws the query, as a
    /// client that disconnects does, and so does dropping it.
    pub fn query(&self, client: Client, bytes: Vec<u8>) -> Answering {
        if let Parsed::Silent = Request::parse(&bytes, client.transport) {
            return Answering(None);
        }
        let driver = self
            .drivers
            .lock()
            .iter()
            .filter_map(Weak::upgrade)
            .find(|driver| driver.machine.addr == client.local.ip());
        // Each query is a client of its own, so its answer comes back here
        // whatever else the front sends.
        Answering(driver.map(|driver| Asking {
            driver,
            query: Some((client, bytes)),
            waiting: None,
        }))
    }
}

/// The step [`ResolverHandle::query`] gives: it waits at the resolver's
/// door for the answer to one query.
pub struct Answering(Option<Asking<Resolver>>);

impl<S, P> Step<S, P> for Answering {
    type Output = Option<Vec<u8>>;

    fn step(&mut self, env: &mut Env<'_, S, P>) -> Poll<Option<Vec<u8>>> {
        match &mut self.0 {
            Some(asking) => asking.step(env),
            None => Poll::Ready(None),
        }
    }

    fn cancel(self, env: &mut Env<'_, S, P>) {
        if let Some(asking) = self.0 {
            asking.cancel(env);
        }
    }
}

// ---------------------------------------------------------------------------
// Partitions

/// Which of a machine's engines answers a client.
trait Partition: Send {
    /// The engine for `client`: an index below `engines`, or `engines`
    /// itself for a new one.
    fn engine(&mut self, client: &Client, engines: usize) -> usize;
    /// The engine `client` already has, if any.
    fn find(&self, client: &Client) -> Option<usize>;
}

/// One engine for every client.
struct Whole;

impl Partition for Whole {
    fn engine(&mut self, _client: &Client, _engines: usize) -> usize {
        0
    }

    fn find(&self, _client: &Client) -> Option<usize> {
        Some(0)
    }
}

/// One engine per value of a key.
struct ByKey<K> {
    key: Arc<dyn Fn(&Client) -> K + Send + Sync>,
    engines: HashMap<K, usize>,
}

impl<K: Hash + Eq + Send> Partition for ByKey<K> {
    fn engine(&mut self, client: &Client, engines: usize) -> usize {
        *self.engines.entry((self.key)(client)).or_insert(engines)
    }

    fn find(&self, client: &Client) -> Option<usize> {
        self.engines.get(&(self.key)(client)).copied()
    }
}

// ---------------------------------------------------------------------------
// Carrying exchanges

/// What an engine asks its driver to carry.
enum Outgoing {
    /// Bytes for a server, as a resolver sends them.
    Transmit(Transmit),
    /// A lookup for the upstream, as an authority makes it.
    Lookup { token: Token, lookup: Lookup },
}

/// How a program's exchanges travel.
enum Carrier {
    /// A resolver's: real packets from the machine. A resolver makes no
    /// lookups.
    Packets,
    /// An authority's: its lookups, put to its upstream if it has one,
    /// and what came of each handed to the engine, which files it. An
    /// authority sends no bytes of its own.
    Upstream(Option<Arc<dyn Upstream>>),
}

/// One exchange under way, kept by the driver under the engine and token
/// that started it until it ends or the engine stops it.
enum Exchange {
    /// A question over UDP, from a port of its own. Every datagram that
    /// comes back to the port goes to the engine, which alone decides when
    /// a reply completes the exchange and stops it.
    Datagram(udp::Socket),
    /// A question over a TCP connection of its own to `to`, and its one
    /// reply, advanced directly by the driver.
    Stream { to: SocketAddr, job: TcpExchange },
    /// A lookup carried outside the world, answered under its ask.
    Lookup(Outside<Looked>),
}

impl Exchange {
    /// Gives the exchange up: a job is cancelled, and a socket is closed.
    fn stop<S, P>(self, env: &mut Env<'_, S, P>)
    where
        tcp::Connect: Step<S, P, Output = Result<tcp::TcpConnection, ConnError>>,
        tcp::TcpConnection: Connection<S, P>,
        Outside<Looked>: Step<S, P, Output = Looked>,
    {
        match self {
            Exchange::Datagram(_) => {}
            Exchange::Stream { job, .. } => job.cancel(env),
            Exchange::Lookup(job) => job.cancel(env),
        }
    }
}

/// A UDP socket on a port drawn from `entropy` in the range 1024 to 65535
/// (RFC 6056 §3.2, RFC 5452 §9.2). While the port drawn is taken, the
/// next one is tried, wrapping around the range, as RFC 6056 §3.3.1
/// does. `None` only when every port of the range is taken.
fn bind_random(entropy: &mut fictionet::Stream, udp: &udp::Endpoint) -> Option<udp::Socket> {
    let ports = u64::from(u16::MAX - FIRST_PORT) + 1;
    let first = entropy.random_below(ports);
    (0..ports).find_map(|step| {
        let offset = u16::try_from((first + step) % ports).ok()?;
        udp.bind(FIRST_PORT + offset).ok()
    })
}

/// Sends `transmit` over a new TCP connection and reads one reply, each
/// after its two-octet length (RFC 1035 §4.2.2). The resolver closes the
/// connection once it has the reply.
struct TcpExchange {
    opening: Option<tcp::Connect>,
    conn: Option<tcp::TcpConnection>,
    request: Option<Vec<u8>>,
    written: usize,
    length: [u8; 2],
    length_read: usize,
    reply: Vec<u8>,
    read: usize,
}

impl TcpExchange {
    fn new(fcx: &Cx, machine: &Endpoints, transmit: &Transmit) -> Self {
        Self {
            opening: Some(machine.tcp.connect(fcx, transmit.to)),
            conn: None,
            request: stream_framed(&transmit.bytes),
            written: 0,
            length: [0; 2],
            length_read: 0,
            reply: Vec::new(),
            read: 0,
        }
    }
}

impl<S, P> Step<S, P> for TcpExchange
where
    tcp::Connect: Step<S, P, Output = Result<tcp::TcpConnection, ConnError>>,
    tcp::TcpConnection: Connection<S, P>,
{
    type Output = Result<Vec<u8>, ConnError>;

    fn step(&mut self, env: &mut Env<'_, S, P>) -> Poll<Self::Output> {
        let Some(request) = &self.request else {
            return Poll::Ready(Err(ConnError::Broken));
        };
        if let Some(opening) = &mut self.opening {
            let conn = std::task::ready!(opening.step(env))?;
            self.conn = Some(conn);
            self.opening = None;
        }
        let conn = self.conn.as_mut().expect("the connection is open");
        while self.written < request.len() {
            match std::task::ready!(conn.poll_write(env, &request[self.written..]))? {
                0 => return Poll::Ready(Err(ConnError::Closed)),
                written => self.written += written,
            }
        }
        std::task::ready!(conn.poll_flush(env))?;
        std::task::ready!(read_exact(
            env,
            conn,
            &mut self.length,
            &mut self.length_read
        ))?;
        if self.reply.is_empty() {
            self.reply
                .resize(usize::from(u16::from_be_bytes(self.length)), 0);
        }
        std::task::ready!(read_exact(env, conn, &mut self.reply, &mut self.read))?;
        Poll::Ready(Ok(std::mem::take(&mut self.reply)))
    }

    fn cancel(self, env: &mut Env<'_, S, P>) {
        if let Some(opening) = self.opening {
            opening.cancel(env);
        }
    }
}

/// Fills the rest of a response; an early end closes the exchange.
fn read_exact<S, P>(
    env: &mut Env<'_, S, P>,
    conn: &mut tcp::TcpConnection,
    buf: &mut [u8],
    filled: &mut usize,
) -> Poll<Result<(), ConnError>>
where
    tcp::TcpConnection: Connection<S, P>,
{
    while *filled < buf.len() {
        match std::task::ready!(conn.poll_read(env, &mut buf[*filled..]))? {
            0 => return Poll::Ready(Err(ConnError::Closed)),
            n => *filled += n,
        }
    }
    Poll::Ready(Ok(()))
}

/// What a connection error tells the engine. A timeout or a cancel tells
/// it nothing: the engine's own deadline decides.
fn failure(error: ConnError) -> Option<ExchangeFailure> {
    match error {
        ConnError::Refused | ConnError::Reset => Some(ExchangeFailure::Refused),
        ConnError::Unreachable(_) => Some(ExchangeFailure::Unreachable),
        ConnError::Closed | ConnError::Broken => Some(ExchangeFailure::Closed),
        ConnError::TimedOut | ConnError::Cancelled => None,
    }
}

// ---------------------------------------------------------------------------
// The driver

/// What a program's driver shares with the queries put to it from other
/// fronts ([`ResolverHandle`]): what it was made with, and its door.
struct Driver<E: Engine + Send + 'static> {
    /// The run that hosts the machine and its outside lookups.
    fcx: Cx,
    machine: Endpoints,
    /// Makes an engine in a session, or says why it cannot.
    make: Box<dyn Fn(Session) -> fictionet::Result<E> + Send + Sync>,
    /// The session without a namespace.
    first: Session,
    namespace: Option<Namespace>,
    on_event: Option<OnEvent>,
    carrier: Carrier,
    door: Mutex<Door>,
}

/// Where the driver's step meets the queries put to it from other procs.
/// A proc puts its query here and rings the driver. The driver puts the
/// answer here and rings the proc that asked.
#[derive(Default)]
struct Door {
    /// The driver, once its step has run.
    post: Option<ProcId>,
    /// What other procs asked, in order.
    asks: VecDeque<Asked>,
    /// Each client of another proc still waiting, by its number.
    askers: BTreeMap<u64, Asker>,
    /// The number of the next client, of another proc or of the driver's
    /// own TCP connections.
    next_client: u64,
    /// Whether the driver has stopped: no answer will come.
    closed: bool,
}

impl Door {
    fn enter(
        &mut self,
        mut client: Client,
        bytes: Vec<u8>,
        post: ProcId,
        budget: Option<fictionet::Budget>,
    ) -> Option<Client> {
        if self.closed {
            return None;
        }
        let charge = budget
            .map(|budget| {
                budget
                    .charge(
                        std::mem::size_of::<Asker>()
                            + std::mem::size_of::<Asked>().max(std::mem::size_of::<Work>())
                            + bytes.capacity(),
                    )
                    .ok_or(())
            })
            .transpose()
            .ok()?;
        let id = self.next_client;
        self.next_client += 1;
        client.connection = Some(id);
        self.askers.insert(
            id,
            Asker {
                answer: None,
                charge,
                post,
            },
        );
        self.asks.push_back(Asked::Query(client.clone(), bytes));
        Some(client)
    }

    fn leave(&mut self, client: &Client) -> Option<ProcId> {
        let id = client.connection?;
        let mut asker = self.askers.remove(&id)?;
        if self.askers.is_empty() {
            self.askers = BTreeMap::new();
        }
        let queued = self.asks.len();
        self.asks
            .retain(|ask| !matches!(ask, Asked::Query(client, _) if client.connection == Some(id)));
        if self.asks.is_empty() {
            self.asks = VecDeque::new();
        }
        if self.closed || asker.answer.is_some() || self.asks.len() < queued {
            return None;
        }
        if let Some(charge) = &mut asker.charge {
            charge.shrink_to(std::mem::size_of::<Asked>().max(std::mem::size_of::<Work>()));
        }
        self.asks
            .push_back(Asked::Gone(client.clone(), asker.charge));
        self.post
    }

    fn close(&mut self) -> Vec<ProcId> {
        self.closed = true;
        self.post = None;
        self.asks = VecDeque::new();
        std::mem::take(&mut self.askers)
            .into_values()
            .map(|asker| asker.post)
            .collect()
    }
}

/// What another proc asks the driver.
enum Asked {
    /// A query from a client.
    Query(Client, Vec<u8>),
    /// The client is gone.
    Gone(Client, Option<Charge>),
}

/// A client of another proc: its answer and the proc that asked.
struct Asker {
    answer: Option<Option<Vec<u8>>>,
    charge: Option<Charge>,
    post: ProcId,
}

impl Asker {
    fn answer(&mut self, bytes: Vec<u8>) {
        let need = std::mem::size_of::<Self>()
            + std::mem::size_of::<Asked>().max(std::mem::size_of::<Work>())
            + bytes.capacity();
        let fits = self.charge.as_mut().is_none_or(|charge| {
            if need < charge.bytes() {
                charge.shrink_to(need);
                true
            } else {
                charge.grow_to(need)
            }
        });
        self.answer = Some(fits.then_some(bytes));
    }
}

impl<E: Engine + Send + 'static> Driver<E> {
    fn start(self: Arc<Self>, partition: Box<dyn Partition>) -> fictionet::Result<Serve<E>> {
        let socket = self.machine.udp.bind(PORT)?;
        let listener = self.machine.tcp.listen(PORT)?;
        Ok(Serve::new(self, partition, socket, listener))
    }
}

/// A DNS program's engines and their network waits.
pub struct Serving<E: Engine + Send + 'static>(fictionet::Result<Serve<E>>);

impl<E: Engine + Audit + Send + 'static> Audit for Serving<E> {
    fn audit(&self, held: &mut Held) {
        let Ok(serve) = &self.0 else { return };
        if held.first(Arc::as_ptr(&serve.driver)) {
            let door = serve.driver.door.lock();
            for asker in door.askers.values() { asker.charge.audit(held); }
            for ask in &door.asks {
                if let Asked::Gone(_, charge) = ask { charge.audit(held); }
            }
            held.unseen::<Driver<E>>();
        }
        serve.engines.audit(held);
        serve.socket.audit(held);
        serve.accept.audit(held);
        for stream in serve.sessions.values() {
            stream.conn.audit(held);
            stream.charge.audit(held);
        }
        for exchange in serve.exchanges.values().chain(&serve.stopped) {
            match exchange {
                Exchange::Datagram(socket) => socket.audit(held),
                Exchange::Stream { job, .. } => {
                    job.opening.audit(held);
                    job.conn.audit(held);
                }
                Exchange::Lookup(_) => held.unseen::<Outside<Looked>>(),
            }
        }
        for work in &serve.work {
            if let Work::Gone(_, charge) = work { charge.audit(held); }
        }
        held.unseen::<dyn Partition>();
    }
}

impl<S, P, E> Step<S, P> for Serving<E>
where
    E: Engine + Send + 'static,
    tcp::Connect: Step<S, P, Output = Result<tcp::TcpConnection, ConnError>>,
    for<'a> tcp::Accept<'a>: Step<S, P, Output = Result<tcp::TcpConnection, ConnError>>,
    tcp::TcpConnection: Connection<S, P>,
    udp::Socket: DatagramSocket<S, P>,
    Outside<Looked>: Step<S, P, Output = Looked>,
{
    type Output = fictionet::Result;

    fn step(&mut self, env: &mut Env<'_, S, P>) -> Poll<Self::Output> {
        let serve = match &mut self.0 {
            Ok(serve) => serve,
            Err(_) => {
                return Poll::Ready(
                    std::mem::replace(&mut self.0, Err(fictionet::Error::msg("program ended")))
                        .map(|_| ()),
                );
            }
        };
        std::task::ready!(Gather(serve).step(env));
        if let Err(error) = serve.work(env.now()) {
            serve.shut(env);
            return Poll::Ready(Err(error));
        }
        env.again();
        Poll::Pending
    }

    fn cancel(mut self, env: &mut Env<'_, S, P>) {
        if let Ok(serve) = &mut self.0 {
            serve.shut(env);
        }
    }
}

impl<E: Engine + Send + 'static> Driver<E> {
    /// The session engines answer for now.
    fn session(&self) -> Session {
        self.namespace
            .as_ref()
            .map_or(self.first, Namespace::current)
    }

    /// A client at `peer` that asked the server at `local`.
    fn client(
        &self,
        peer: SocketAddr,
        local: SocketAddr,
        transport: Transport,
        connection: Option<u64>,
    ) -> Client {
        Client {
            peer,
            local,
            transport,
            connection,
            sandbox: self.machine.sandbox_of(peer.ip()),
        }
    }
}

/// What the driver holds for a program's engines on one machine: the
/// engines, UDP port 53, each TCP client on port 53, each exchange the
/// engines start, and the work its step gathered for the engines. Engine
/// actions and events leave in the order the engine queued them.
///
/// Network waits and engine work run in the same step. TCP exchanges
/// are steps themselves, and upstream lookups wait on outside asks.
struct Serve<E: Engine + Send + 'static> {
    driver: Arc<Driver<E>>,
    entropy: fictionet::Stream,
    engines: Vec<E>,
    partition: Box<dyn Partition>,
    /// UDP port 53, until it closes, and its address.
    socket: Option<udp::Socket>,
    local: SocketAddr,
    /// TCP port 53's next accept, while the port is open.
    accept: Option<tcp::Listener>,
    /// Each TCP client, by its number.
    sessions: BTreeMap<u64, Stream<tcp::TcpConnection>>,
    /// Each exchange under way, by engine and token.
    exchanges: BTreeMap<(usize, Token), Exchange>,
    /// What the step gathered for the engines, in order.
    work: VecDeque<Work>,
    /// What the engines' work left for the step: the procs whose answers
    /// are at the door, and the exchanges the engines
    /// stopped, to cancel.
    rings: Vec<ProcId>,
    stopped: Vec<Exchange>,
}

/// One piece of work for the engines.
enum Work {
    /// A query from a client.
    Query(Client, Vec<u8>),
    /// The client is gone.
    Gone(Client, Option<Charge>),
    /// What came of an exchange of engine `.0`.
    Input(usize, Input),
}

impl<E: Engine + Send + 'static> Serve<E> {
    fn new(
        driver: Arc<Driver<E>>,
        partition: Box<dyn Partition>,
        socket: udp::Socket,
        listener: tcp::Listener,
    ) -> Serve<E> {
        let local = socket.local_addr();
        let entropy = driver
            .fcx
            .stream(fictionet::Label::Host(driver.machine.addr))
            .child(fictionet::Label::Named("dns"));
        Serve {
            driver,
            entropy,
            engines: Vec::new(),
            partition,
            socket: Some(socket),
            local,
            accept: Some(listener),
            sessions: BTreeMap::new(),
            exchanges: BTreeMap::new(),
            work: VecDeque::new(),
            rings: Vec::new(),
            stopped: Vec::new(),
        }
    }

    /// Hands what the step gathered to the engines at `now`, then ticks
    /// every engine whose deadline has come. When a client needs a new
    /// engine and none can be made, its query is dropped and the program
    /// fails with that error.
    fn work(&mut self, now: Instant) -> fictionet::Result {
        while let Some(work) = self.work.pop_front() {
            match work {
                Work::Query(client, bytes) => self.query(now, client, bytes)?,
                Work::Gone(client, _charge) => {
                    if let Some(index) = self.partition.find(&client)
                        && index < self.engines.len()
                    {
                        self.handle(now, index, Input::Gone(client));
                    }
                }
                Work::Input(index, input) => self.handle(now, index, input),
            }
        }
        for index in 0..self.engines.len() {
            if self.engines[index]
                .next_deadline()
                .is_some_and(|deadline| deadline <= now)
            {
                self.handle(now, index, Input::Tick);
            }
        }
        Ok(())
    }

    /// Hands `bytes` from `client` to its engine, making the engine if the
    /// client needs a new one.
    fn query(&mut self, now: Instant, client: Client, bytes: Vec<u8>) -> fictionet::Result {
        let engines = self.engines.len();
        let index = self.partition.engine(&client, engines);
        if index == engines {
            let engine = (self.driver.make)(self.driver.session())?;
            self.engines.push(engine);
        }
        let budget = self.driver.machine.budget_of(client.peer.ip());
        let query = fictionet::stdlib::services::dns::ClientQuery {
            client,
            bytes,
            budget,
        };
        self.handle(now, index, Input::Query(query));
        Ok(())
    }

    /// Gives engine `index` `input`, after moving it to the namespace's
    /// session if that has advanced, and hands out what it asks for.
    fn handle(&mut self, now: Instant, index: usize, input: Input) {
        if let Some(namespace) = &self.driver.namespace {
            let session = namespace.current();
            if session.generation != self.engines[index].generation() {
                self.engines[index].advance(session);
                self.drain(index);
            }
        }
        self.engines[index].handle(input, now, &mut self.entropy);
        self.drain(index);
    }

    /// Hands out engine `index`'s actions and events, in order.
    fn drain(&mut self, index: usize) {
        while let Some(action) = self.engines[index].poll() {
            match action {
                Action::Send(transmit) => self.carry(index, Outgoing::Transmit(transmit)),
                Action::Lookup { token, lookup } => {
                    self.carry(index, Outgoing::Lookup { token, lookup });
                }
                Action::Answer(answer) => self.answer(answer.client, answer.bytes),
                Action::Stop(token) => {
                    if let Some(exchange) = self.exchanges.remove(&(index, token)) {
                        self.stopped.push(exchange);
                    }
                }
                Action::Event(event) => {
                    self.driver.machine.observe_dns(&event);
                    if let Some(on_event) = &self.driver.on_event {
                        on_event(&event);
                    }
                }
            }
        }
    }

    /// Sends `bytes` to `client`: over UDP from port 53, on its TCP
    /// connection, or to the proc that put its query. An answer for a
    /// client that is gone is dropped.
    fn answer(&mut self, client: Client, bytes: Vec<u8>) {
        let Some(id) = client.connection else {
            if let Some(socket) = &mut self.socket {
                socket.send_to(&bytes, client.peer);
            }
            return;
        };
        if let Some(stream) = self.sessions.get_mut(&id) {
            stream.answers.push_back(bytes);
            if !stream.charge() {
                self.sessions.remove(&id);
                self.work.push_back(Work::Gone(client, None));
            }
            return;
        }
        let mut door = self.driver.door.lock();
        if let Some(asker) = door.askers.get_mut(&id) {
            asker.answer(bytes);
            self.rings.push(asker.post);
        }
    }

    /// Starts carrying `outgoing` for engine `index`.
    fn carry(&mut self, index: usize, outgoing: Outgoing) {
        let machine = &self.driver.machine;
        match (outgoing, &self.driver.carrier) {
            (Outgoing::Transmit(transmit), Carrier::Packets) => {
                let token = transmit.token;
                let unreachable = Work::Input(
                    index,
                    Input::Failed {
                        token,
                        failure: ExchangeFailure::Unreachable,
                    },
                );
                // A kernel with no route for the family fails the send at
                // once.
                if transmit.to.is_ipv4() != machine.addr.is_ipv4() {
                    return self.work.push_back(unreachable);
                }
                let exchange = match transmit.transport {
                    Transport::Udp => {
                        let Some(mut socket) = bind_random(&mut self.entropy, &machine.udp) else {
                            return self.work.push_back(unreachable);
                        };
                        socket.send_to(&transmit.bytes, transmit.to);
                        Exchange::Datagram(socket)
                    }
                    Transport::Tcp => Exchange::Stream {
                        to: transmit.to,
                        job: TcpExchange::new(&self.driver.fcx, machine, &transmit),
                    },
                };
                self.exchanges.insert((index, token), exchange);
            }
            (Outgoing::Lookup { token, lookup }, Carrier::Upstream(Some(upstream))) => {
                let job = upstream.lookup(&self.driver.fcx, lookup);
                self.exchanges.insert((index, token), Exchange::Lookup(job));
            }
            // A resolver makes no lookups and an authority sends no bytes.
            // An authority with no upstream gets no answer, and its engine
            // gives up on the lookup at its deadline.
            _ => {}
        }
    }

    /// Steps each exchange, and gathers what came back for its engine.
    fn exchanges<S, P>(&mut self, env: &mut Env<'_, S, P>)
    where
        udp::Socket: DatagramSocket<S, P>,
        tcp::TcpConnection: Connection<S, P>,
        tcp::Connect: Step<S, P, Output = Result<tcp::TcpConnection, ConnError>>,
        Outside<Looked>: Step<S, P, Output = Looked>,
    {
        let mut ended = Vec::new();
        for (&(index, token), exchange) in &mut self.exchanges {
            match exchange {
                Exchange::Datagram(socket) => loop {
                    match socket.poll_recv(env) {
                        Poll::Ready(Ok((bytes, from))) => {
                            let reply = Input::Reply {
                                token,
                                from,
                                transport: Transport::Udp,
                                bytes,
                            };
                            self.work.push_back(Work::Input(index, reply));
                        }
                        Poll::Ready(Err(_)) => {
                            ended.push((index, token));
                            break;
                        }
                        Poll::Pending => break,
                    }
                },
                Exchange::Stream { to, job } => {
                    let Poll::Ready(done) = job.step(env) else {
                        continue;
                    };
                    ended.push((index, token));
                    let input = match done {
                        Ok(bytes) => Some(Input::Reply {
                            token,
                            from: *to,
                            transport: Transport::Tcp,
                            bytes,
                        }),
                        Err(error) => {
                            failure(error).map(|failure| Input::Failed { token, failure })
                        }
                    };
                    self.work
                        .extend(input.map(|input| Work::Input(index, input)));
                }
                Exchange::Lookup(job) => {
                    let Poll::Ready(done) = job.step(env) else {
                        continue;
                    };
                    ended.push((index, token));
                    self.work.push_back(Work::Input(
                        index,
                        Input::Looked {
                            token,
                            looked: done,
                        },
                    ));
                }
            }
        }
        for key in ended {
            self.exchanges.remove(&key);
        }
    }

    /// Gathers what other procs asked at the door.
    fn door<S, P>(&mut self, env: &mut Env<'_, S, P>) {
        let asks = {
            let mut door = self.driver.door.lock();
            door.post = Some(env.id());
            std::mem::take(&mut door.asks)
        };
        self.work.extend(asks.into_iter().map(|ask| match ask {
            Asked::Query(client, bytes) => Work::Query(client, bytes),
            Asked::Gone(client, charge) => Work::Gone(client, charge),
        }));
    }

    /// Gathers the queries waiting on UDP port 53.
    fn datagrams<S, P>(&mut self, env: &mut Env<'_, S, P>)
    where
        udp::Socket: DatagramSocket<S, P>,
    {
        while let Some(socket) = &mut self.socket {
            match socket.poll_recv(env) {
                Poll::Ready(Ok((bytes, peer))) => {
                    let client = self.driver.client(peer, self.local, Transport::Udp, None);
                    self.work.push_back(Work::Query(client, bytes));
                }
                // The port is closed: queries over UDP end, and so do
                // answers to them.
                Poll::Ready(Err(_)) => self.socket = None,
                Poll::Pending => break,
            }
        }
    }

    /// Steps TCP port 53's accept, and takes the connection it gives.
    fn accept<S, P>(&mut self, env: &mut Env<'_, S, P>)
    where
        for<'a> tcp::Accept<'a>: Step<S, P, Output = Result<tcp::TcpConnection, ConnError>>,
    {
        let Some(listener) = &mut self.accept else {
            return;
        };
        match listener.accept(&self.driver.fcx).step(env) {
            Poll::Ready(Ok(conn)) => {
                if let Some(conn) = self.driver.machine.admit(conn) {
                    self.open(env.now(), conn);
                }
                env.again();
            }
            Poll::Ready(Err(ConnError::Cancelled | ConnError::Closed)) => self.accept = None,
            Poll::Ready(Err(_)) => env.again(),
            Poll::Pending => {}
        }
    }

    /// Starts serving the TCP client on `conn`, quiet since `now`. Its
    /// read buffer and the bytes read but not yet framed are charged to its
    /// sandbox's budget, as the stack runner charges them; one that does
    /// not fit is closed.
    fn open(&mut self, now: Instant, conn: tcp::TcpConnection) {
        let charge = match self.driver.machine.budget_of(conn.peer_addr().ip()) {
            Some(budget) => match budget.charge(READ_BUFFER) {
                Some(charge) => Some(charge),
                None => return,
            },
            None => None,
        };
        let id = {
            let mut door = self.driver.door.lock();
            door.next_client += 1;
            door.next_client - 1
        };
        let client = self.driver.client(
            conn.peer_addr(),
            conn.local_addr(),
            Transport::Tcp,
            Some(id),
        );
        let stream = Stream {
            conn,
            client,
            charge,
            buf: vec![0; READ_BUFFER],
            queries: Queries::new(Framing::Stream),
            input: Vec::new(),
            quiet_since: now,
            answers: VecDeque::new(),
            out: Vec::new(),
            written: 0,
        };
        self.sessions.insert(id, stream);
    }

    /// Steps each TCP client, gathers its queries, and ends the ones that
    /// are done: their engines hear that they are gone.
    fn streams<S, P>(&mut self, env: &mut Env<'_, S, P>)
    where
        tcp::TcpConnection: Connection<S, P>,
    {
        let idle = self.driver.machine.limits().dns_tcp_idle;
        let mut ended = Vec::new();
        for (&id, stream) in &mut self.sessions {
            let end = match stream.step(env, idle) {
                Turn::Wait => false,
                Turn::Read { queries, end } => {
                    let client = &stream.client;
                    self.work.extend(
                        queries
                            .into_iter()
                            .map(|query| Work::Query(client.clone(), query)),
                    );
                    end
                }
                Turn::Done => true,
            };
            if end {
                ended.push(id);
            }
        }
        for id in ended {
            if let Some(stream) = self.sessions.remove(&id) {
                self.work.push_back(Work::Gone(stream.client, None));
            }
        }
    }

    /// Whether the engines have work: something gathered, or a deadline
    /// that has come.
    fn has_work(&self, now: Instant) -> bool {
        !self.work.is_empty()
            || self
                .engines
                .iter()
                .any(|engine| engine.next_deadline().is_some_and(|at| at <= now))
    }

    /// Ends what the driver holds: its exchanges and its accept are
    /// cancelled, its ports and connections close, and every proc still
    /// waiting at its door hears that no answer will come.
    fn shut<S, P>(&mut self, env: &mut Env<'_, S, P>)
    where
        tcp::TcpConnection: Connection<S, P>,
        tcp::Connect: Step<S, P, Output = Result<tcp::TcpConnection, ConnError>>,
        Outside<Looked>: Step<S, P, Output = Looked>,
    {
        let exchanges = std::mem::take(&mut self.exchanges).into_values();
        for exchange in exchanges.chain(std::mem::take(&mut self.stopped)) {
            exchange.stop(env);
        }
        self.accept = None;
        self.sessions.clear();
        self.socket = None;
        self.work.clear();
        self.rings.clear();
        let posts = self.driver.door.lock().close();
        for post in posts {
            env.ring(post);
        }
    }
}

/// The driver's waits, as one step: it carries out what the engines'
/// work left (rings and stopped exchanges), then writes, reads, and
/// accepts until it has gathered work for the engines, or waits for any
/// of that or for the engines' next deadline.
struct Gather<'a, E: Engine + Send + 'static>(&'a mut Serve<E>);

impl<S, P, E> Step<S, P> for Gather<'_, E>
where
    tcp::Connect: Step<S, P, Output = Result<tcp::TcpConnection, ConnError>>,
    for<'a> tcp::Accept<'a>: Step<S, P, Output = Result<tcp::TcpConnection, ConnError>>,
    Outside<Looked>: Step<S, P, Output = Looked>,
    E: Engine + Send + 'static,
    tcp::TcpConnection: Connection<S, P>,
    udp::Socket: DatagramSocket<S, P>,
{
    type Output = ();

    fn step(&mut self, env: &mut Env<'_, S, P>) -> Poll<()> {
        let serve = &mut *self.0;
        for post in std::mem::take(&mut serve.rings) {
            env.ring(post);
        }
        for exchange in std::mem::take(&mut serve.stopped) {
            exchange.stop(env);
        }
        serve.door(env);
        serve.datagrams(env);
        serve.exchanges(env);
        serve.accept(env);
        serve.streams(env);
        let now = env.now();
        if serve.has_work(now) {
            return Poll::Ready(());
        }
        if let Some(deadline) = serve.engines.iter().filter_map(Engine::next_deadline).min() {
            env.wake_at(deadline)
                .expect("no engine's deadline has come, so the earliest is later than now");
        }
        Poll::Pending
    }
}

/// One TCP client of port 53: queries after their two-octet lengths, which
/// may be pipelined, and answers in the order they are ready. The
/// connection stays open after an answer, until the client closes it or
/// it has been quiet for the network's DNS idle time (RFC 7766 §6.2.3).
struct Stream<C> {
    conn: C,
    client: Client,
    /// What its buffers and queued answers hold, charged to its sandbox.
    charge: Option<Charge>,
    buf: Vec<u8>,
    queries: Queries,
    /// Bytes read and not yet framed.
    input: Vec<u8>,
    quiet_since: Instant,
    /// Answers the engine gave, not yet framed.
    answers: VecDeque<Vec<u8>>,
    /// The one answer being written, framed, and how much of it is
    /// written. It is dropped once written, so the stream keeps no memory
    /// for answers it has sent.
    out: Vec<u8>,
    written: usize,
}

/// What one step of a [`Stream`] came to.
enum Turn {
    /// It waits: to write, to read, or for its idle time.
    Wait,
    /// It read these queries. When `end`, the connection has no room for
    /// what it holds, and ends once its engine has them.
    Read { queries: Vec<Vec<u8>>, end: bool },
    /// It is done.
    Done,
}

impl<C> Stream<C> {
    fn charge(&mut self) -> bool {
        let need = self.buf.capacity()
            + self.input.capacity()
            + self.out.capacity()
            + self.answers.capacity() * std::mem::size_of::<Vec<u8>>()
            + self.answers.iter().map(Vec::capacity).sum::<usize>();
        self.charge.as_mut().is_none_or(|charge| {
            if need < charge.bytes() {
                charge.shrink_to(need);
                true
            } else {
                charge.grow_to(need)
            }
        })
    }

    /// Writes its answers, then reads, then waits for its idle time.
    fn step<S, P>(&mut self, env: &mut Env<'_, S, P>, idle: Duration) -> Turn
    where
        C: Connection<S, P>,
    {
        loop {
            if self.written < self.out.len() {
                match self.conn.poll_write(env, &self.out[self.written..]) {
                    Poll::Ready(Ok(0)) => return Turn::Done,
                    Poll::Ready(Ok(n)) => self.written += n,
                    Poll::Ready(Err(_)) => return Turn::Done,
                    Poll::Pending => return Turn::Wait,
                }
                continue;
            }
            if !self.out.is_empty() {
                match self.conn.poll_flush(env) {
                    Poll::Ready(Ok(())) => {}
                    Poll::Ready(Err(_)) => return Turn::Done,
                    Poll::Pending => return Turn::Wait,
                }
                self.out = Vec::new();
                self.written = 0;
                self.quiet_since = env.now();
                self.charge();
            }
            if let Some(answer) = self.answers.pop_front() {
                // Engines fit stream answers to 65535 octets (RFC 1035
                // §4.2.2): one that does not fit ends the connection.
                match stream_framed(&answer) {
                    Some(framed) => self.out = framed,
                    None => return Turn::Done,
                }
                if self.answers.is_empty() {
                    self.answers = VecDeque::new();
                }
                if !self.charge() {
                    return Turn::Done;
                }
                continue;
            }
            return match self.conn.poll_read(env, &mut self.buf) {
                Poll::Ready(Ok(n)) if n > 0 => {
                    self.input.extend_from_slice(&self.buf[..n]);
                    let mut queries = Vec::new();
                    while let Ok(Decoded::Item(query, used)) =
                        self.queries.decode(&self.input, false)
                    {
                        self.input.drain(..used);
                        queries.push(query);
                    }
                    let end = !self.charge();
                    self.quiet_since = env.now();
                    Turn::Read { queries, end }
                }
                Poll::Ready(_) => Turn::Done,
                Poll::Pending => {
                    let quiet = self.quiet_since + idle;
                    if env.now() >= quiet {
                        Turn::Done
                    } else {
                        env.wake_at(quiet)
                            .expect("the idle time ends later than now");
                        Turn::Wait
                    }
                }
            };
        }
    }
}

// ---------------------------------------------------------------------------
// Queries from other fronts

/// A query put to a driver from another proc, such as a DNS-over-TLS
/// front's: it waits at the driver's door until its answer comes, or the
/// driver stops.
struct Asking<E: Engine + Send + 'static> {
    driver: Arc<Driver<E>>,
    /// The query, until it is put.
    query: Option<(Client, Vec<u8>)>,
    /// The client waiting, once the query is put.
    waiting: Option<Waiting<E>>,
}

/// A client of another proc waiting at a driver's door: once it leaves,
/// its engine hears that it is gone. It leaves when its answer comes or
/// its query is cancelled, and when it is dropped.
struct Waiting<E: Engine + Send + 'static> {
    driver: Arc<Driver<E>>,
    client: Client,
    /// Its number.
    id: u64,
    left: bool,
}

impl<E: Engine + Send + 'static> Waiting<E> {
    /// Leaves the door, once, and gives the driver to ring if it is still
    /// there to hear it.
    fn leave(&mut self) -> Option<ProcId> {
        if std::mem::replace(&mut self.left, true) {
            return None;
        }
        self.driver.door.lock().leave(&self.client)
    }

    /// Leaves the door from the proc `env` steps, and rings the driver.
    fn leave_now<S, P>(&mut self, env: &mut Env<'_, S, P>) {
        if let Some(post) = self.leave() {
            env.ring(post);
        }
    }
}

/// A query dropped outside a step still releases its slot and wakes the
/// driver to cancel the engine's outstanding work.
impl<E: Engine + Send + 'static> Drop for Waiting<E> {
    fn drop(&mut self) {
        if let Some(post) = self.leave() {
            self.driver
                .fcx
                .run
                .release(fictionet::run::Release::Proc(post));
        }
    }
}

impl<S, P, E: Engine + Send + 'static> Step<S, P> for Asking<E> {
    type Output = Option<Vec<u8>>;

    fn step(&mut self, env: &mut Env<'_, S, P>) -> Poll<Option<Vec<u8>>> {
        if let Some((client, bytes)) = self.query.take() {
            let budget = self.driver.machine.budget_of(client.peer.ip());
            let (id, client, door_post) = {
                let mut door = self.driver.door.lock();
                let Some(client) = door.enter(client, bytes, env.id(), budget) else {
                    return Poll::Ready(None);
                };
                (client.connection.unwrap(), client, door.post)
            };
            self.waiting = Some(Waiting {
                driver: self.driver.clone(),
                client,
                id,
                left: false,
            });
            if let Some(post) = door_post {
                env.ring(post);
            }
        }
        let Some(waiting) = &mut self.waiting else {
            return Poll::Ready(None);
        };
        let answer = {
            let mut door = self.driver.door.lock();
            let closed = door.closed;
            match door.askers.get_mut(&waiting.id) {
                Some(asker) if asker.answer.is_some() => {
                    let answer = asker.answer.take();
                    door.askers.remove(&waiting.id);
                    if door.askers.is_empty() {
                        door.askers = BTreeMap::new();
                    }
                    waiting.left = true;
                    answer
                }
                _ if closed => Some(None),
                _ => None,
            }
        };
        match answer {
            Some(answer) => {
                waiting.leave_now(env);
                Poll::Ready(answer)
            }
            None => Poll::Pending,
        }
    }

    fn cancel(mut self, env: &mut Env<'_, S, P>) {
        if let Some(waiting) = &mut self.waiting {
            waiting.leave_now(env);
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use fictionet::Seed;
    use fictionet::time::ms;

    struct Idle;

    impl Step<(), Self> for Idle {
        type Output = ();

        fn step(&mut self, _: &mut Env<'_, (), Self>) -> Poll<()> {
            Poll::Pending
        }
    }

    #[test]
    fn answers_at_the_door_keep_their_payment_until_taken() {
        let mut world = fictionet::world::World::<(), Idle>::new(());
        let post = world.spawn(None, Idle);
        let base = std::mem::size_of::<Asker>()
            + std::mem::size_of::<Asked>().max(std::mem::size_of::<Work>());
        let budget = fictionet::Budget::new(base + 64);
        let mut asker = Asker {
            answer: None,
            charge: budget.charge(base + 16),
            post,
        };
        asker.answer(vec![1; 64]);
        assert_eq!(asker.answer.as_ref().unwrap().as_ref().unwrap().len(), 64);
        assert_eq!(budget.used(), budget.limit());
        asker.answer(vec![2; 8]);
        assert_eq!(budget.used(), base + 8);
        asker.answer(vec![3; 65]);
        assert!(asker.answer.as_ref().unwrap().is_none());
        drop(asker);
        assert_eq!(budget.used(), 0);
    }

    #[test]
    fn a_cancelled_query_pays_for_its_notice_until_the_driver_takes_it() {
        let mut world = fictionet::world::World::<(), Idle>::new(());
        let post = world.spawn(None, Idle);
        let budget = fictionet::Budget::unlimited();
        let mut door = Door::default();
        door.post = Some(post);
        let client = Client {
            peer: "192.0.2.1:1234".parse().unwrap(),
            local: "192.0.2.53:53".parse().unwrap(),
            transport: Transport::Tcp,
            connection: None,
            sandbox: None,
        };
        let client = door
            .enter(client, vec![0; 32], post, Some(budget.clone()))
            .unwrap();
        drop(door.asks.pop_front().unwrap());
        assert_eq!(door.leave(&client), Some(post));
        assert!(door.askers.is_empty());
        assert!(budget.used() >= std::mem::size_of::<Asked>());
        let Asked::Gone(client, charge) = door.asks.pop_front().unwrap() else {
            panic!("a cancelled query leaves a cancellation notice");
        };
        let work = Work::Gone(client, charge);
        assert!(budget.used() >= std::mem::size_of::<Work>());
        drop(work);
        assert_eq!(budget.used(), 0);
    }

    /// Takes at most 1000 bytes a write, and has nothing to read.
    struct Taking {
        taken: Vec<u8>,
    }

    impl<S: 'static, P: 'static> Connection<S, P> for Taking {
        fn poll_read(
            &mut self,
            _: &mut Env<'_, S, P>,
            _: &mut [u8],
        ) -> Poll<Result<usize, ConnError>> {
            Poll::Pending
        }

        fn poll_write(
            &mut self,
            _: &mut Env<'_, S, P>,
            data: &[u8],
        ) -> Poll<Result<usize, ConnError>> {
            let n = data.len().min(1000);
            self.taken.extend_from_slice(&data[..n]);
            Poll::Ready(Ok(n))
        }

        fn poll_shutdown(&mut self, _: &mut Env<'_, S, P>) -> Poll<Result<(), ConnError>> {
            Poll::Ready(Ok(()))
        }
    }

    /// Steps a stream once, and hands it back.
    struct Once(Option<Stream<Taking>>);

    impl<S: 'static, P: 'static> Step<S, P> for Once {
        type Output = Stream<Taking>;

        fn step(&mut self, env: &mut Env<'_, S, P>) -> Poll<Stream<Taking>> {
            let mut stream = self.0.take().expect("stepped once");
            let _ = stream.step(env, ms(1000));
            Poll::Ready(stream)
        }
    }

    /// Pipelined answers are written in order, and once they are written
    /// the stream keeps no memory for them: what it holds stays what its
    /// charge covers, its read buffer and its unframed input.
    #[test]
    fn pipelined_large_answers_leave_no_memory_held_once_written() {
        fictionet::block_on(fictionet::lab(Seed::from_u64(1), |fcx| async move {
            let peer: SocketAddr = "192.0.2.1:5353".parse()?;
            let local: SocketAddr = "192.0.2.53:53".parse()?;
            let answers: Vec<Vec<u8>> = (0..4u8).map(|n| vec![n; 30_000]).collect();
            let mut stream = Stream {
                conn: Taking { taken: Vec::new() },
                client: Client {
                    peer,
                    local,
                    transport: Transport::Tcp,
                    connection: Some(0),
                    sandbox: None,
                },
                charge: None,
                buf: vec![0; READ_BUFFER],
                queries: Queries::new(Framing::Stream),
                input: Vec::new(),
                quiet_since: fcx.now(),
                answers: Default::default(),
                out: Vec::new(),
                written: 0,
            };
            stream.answers.extend(answers.iter().cloned());
            let stream = fcx.run(Once(Some(stream))).await;
            let mut sent = &stream.conn.taken[..];
            for answer in &answers {
                let (len, rest) = sent.split_at(2);
                assert_eq!(usize::from(u16::from_be_bytes([len[0], len[1]])), answer.len());
                let (body, rest) = rest.split_at(answer.len());
                assert_eq!(body, &answer[..]);
                sent = rest;
            }
            assert!(sent.is_empty(), "nothing but the answers was sent");
            let held = stream.buf.capacity()
                + stream.input.capacity()
                + stream.out.capacity()
                + stream.answers.iter().map(Vec::capacity).sum::<usize>();
            let covered = stream.buf.len() + stream.input.len();
            assert!(
                held <= covered,
                "the stream holds {held} bytes once its answers are written, past the {covered} its charge covers"
            );
            Ok(())
        }))
        .unwrap();
    }
}
