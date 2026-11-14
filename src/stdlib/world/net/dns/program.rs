//! Programs that run DNS engines on a machine: the engine decides, and the
//! driver here carries its queries, answers, and exchanges as packets.
//!
//! A driver runs on one machine, in a task of its own. It holds the
//! machine's engines, UDP port 53, each TCP client on port 53, and each
//! exchange the engines start. One step does all its waits, and the
//! task's own code hands what the step gathered to the engines (see
//! [`Serve`]). Engine actions and events leave in the order the engine
//! queued them. Another proc puts a query to the driver at its door: it
//! puts the query in the driver's shared door and rings the driver's
//! inbox, and the driver puts the answer there and rings the proc's.
//!
//! Locks are taken in one order: a zone's own lock (a
//! [`Lazy`](fictionet::stdlib::services::dns::zone::Lazy) zone asking its
//! provider, or zone data an authority learns from real servers
//! filing a lookup's response), then the network's lock (a provider
//! placing a host). Nothing that holds the network's lock calls into an
//! engine. A lookup runs in a job of its own, with no lock held.

use std::collections::{BTreeMap, HashMap, VecDeque};
use std::future::Future;
use std::hash::Hash;
use std::net::SocketAddr;
use std::pin::Pin;
use std::sync::{Arc, Weak};
use std::task::Poll;
use std::time::{Duration, SystemTime};

use fictionet::stdlib::codec::{Decode, Step as Decoded};
use fictionet::stdlib::network::Transport;
use fictionet::stdlib::network::{ConnError, Connection, ConnectionExt, DatagramSocket, tcp, udp};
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
use fictionet::world::{Env, LinkEnd, Step};
use fictionet::{Charge, Cx, Entropy, Packet, Spawn, Spawned};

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
    fn run(
        &self,
        fcx: Cx,
        machine: Endpoints,
    ) -> Pin<Box<dyn Future<Output = fictionet::Result> + Send>> {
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
        Box::pin(async move { driver.start(&fcx, Box::new(Whole)) })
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
    fn run(
        &self,
        fcx: Cx,
        machine: Endpoints,
    ) -> Pin<Box<dyn Future<Output = fictionet::Result> + Send>> {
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
        Box::pin(async move { driver.start(&fcx, partition) })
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
    /// reply. The old TCP engine's connect is async, so the exchange runs
    /// as a job until EndHost's connect lands (M5.N).
    Stream {
        to: SocketAddr,
        job: Spawned<Result<Vec<u8>, ConnError>>,
    },
    /// A lookup put to the upstream, which may wait on the internet. It
    /// runs as a job until the upstream is an ask of the world's owner
    /// (M5.F).
    Lookup(Spawned<Looked>),
}

impl Exchange {
    /// Gives the exchange up: a job is cancelled, and a socket is closed.
    fn stop<S: Spawn, P>(self, env: &mut Env<'_, S, P>) {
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
fn bind_random(entropy: &dyn Entropy, udp: &udp::Endpoint) -> Option<udp::Socket> {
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
async fn exchange_tcp(
    fcx: &Cx,
    machine: &Endpoints,
    transmit: &Transmit,
) -> Result<Vec<u8>, ConnError> {
    let mut conn = machine.tcp.connect(fcx, transmit.to).await?;
    let framed = stream_framed(&transmit.bytes).ok_or(ConnError::Broken)?;
    fcx.until_cancelled(conn.write_all(&framed)).await?;
    let mut len = [0; 2];
    read_exact(fcx, &mut conn, &mut len).await?;
    let mut reply = vec![0; usize::from(u16::from_be_bytes(len))];
    read_exact(fcx, &mut conn, &mut reply).await?;
    Ok(reply)
}

/// Fills `buf` from `conn`. The other side closing first is
/// [`ConnError::Closed`].
async fn read_exact(
    fcx: &Cx,
    conn: &mut tcp::TcpConnection,
    buf: &mut [u8],
) -> Result<(), ConnError> {
    let mut filled = 0;
    while filled < buf.len() {
        match fcx.until_cancelled(conn.read(&mut buf[filled..])).await? {
            0 => return Err(ConnError::Closed),
            n => filled += n,
        }
    }
    Ok(())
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
    /// The run's entropy, which the engines draw on.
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
/// A proc puts its query here and rings the door's inbox with an empty
/// packet: the packet carries nothing, and what was asked is here. The
/// driver puts each answer for that proc here and rings the proc's own
/// inbox.
#[derive(Default)]
struct Door {
    /// The post end of the driver's inbox, once its step has made it.
    post: Option<LinkEnd>,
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

/// What another proc asks the driver.
enum Asked {
    /// A query from a client.
    Query(Client, Vec<u8>),
    /// The client is gone.
    Gone(Client),
}

/// A client of another proc: the answers for it, and the post end of the
/// inbox its proc waits on.
struct Asker {
    answers: Vec<Vec<u8>>,
    post: LinkEnd,
}

/// Rings the inbox whose post end is `post`, from the proc `env` steps,
/// with an empty packet. An inbox has no limit here, so the ring is never
/// refused.
fn ring<S, P>(env: &mut Env<'_, S, P>, post: LinkEnd) {
    let _ = env.send(post, Packet::new(Vec::new()));
}

impl<E: Engine + Send + Unpin + 'static> Driver<E> {
    /// Listens on port 53 and starts the driver's task, which gathers
    /// work and hands it to the engines until the program's region is
    /// cancelled or an engine cannot be made. Fails if port 53 is taken on
    /// the machine.
    fn start(self: Arc<Self>, fcx: &Cx, partition: Box<dyn Partition>) -> fictionet::Result {
        let socket = self.machine.udp.bind(PORT)?;
        let listener = self.machine.tcp.listen(PORT)?;
        let mut serve = Serve::new(self, partition, socket, listener);
        fcx.spawn(move |fcx| async move {
            // A cancel does not end a step run in a task, so the task races
            // each gathering with the cancel of its region.
            let mut result = Ok(());
            while fcx.race(None, fcx.run(Gather(&mut serve))).await.is_ok() {
                result = serve.work(fcx.now());
                if result.is_err() {
                    break;
                }
            }
            fcx.run(Shut(&mut serve)).await;
            result
        });
        Ok(())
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
/// Its task alternates two halves. The step [`Gather`] does every wait:
/// it writes what the engines answered, reads what came in, and wakes at
/// the engines' next deadline. Then [`work`](Self::work) hands what it
/// gathered to the engines, in the task's own code, outside any step. The
/// engines run there because answering may place a host in the world's
/// network, which a lazy zone's provider does through the run's fabric
/// from the task being polled, and a step cannot reach that while it is
/// stepped. They move into the step when the world's hosts are on
/// EndHost (M5.N), where placing a host is a change to the world's state.
///
/// Three waits are still async code run as jobs the step holds, until the
/// world's hosts are on EndHost (M5.N): a TCP accept on port 53 and a
/// resolver's TCP exchange, which both wait on the old TCP engine, and an
/// authority's lookups, which wait on the internet (lane M5.F).
struct Serve<E: Engine + Send + 'static> {
    driver: Arc<Driver<E>>,
    engines: Vec<E>,
    partition: Box<dyn Partition>,
    /// UDP port 53, until it closes, and its address.
    socket: Option<udp::Socket>,
    local: SocketAddr,
    /// TCP port 53's next accept, while the port is open.
    accept: Option<Spawned<(tcp::Listener, Result<tcp::TcpConnection, ConnError>)>>,
    /// Each TCP client, by its number.
    sessions: BTreeMap<u64, Stream<tcp::TcpConnection>>,
    /// Each exchange under way, by engine and token.
    exchanges: BTreeMap<(usize, Token), Exchange>,
    /// What the step gathered for the engines, in order.
    work: VecDeque<Work>,
    /// What the engines' work left for the step: the inboxes of the procs
    /// whose answers are at the door, and the exchanges the engines
    /// stopped, to cancel.
    rings: Vec<LinkEnd>,
    stopped: Vec<Exchange>,
    /// The read end of the driver's inbox, once the step has made it.
    door: Option<LinkEnd>,
}

/// One piece of work for the engines.
enum Work {
    /// A query from a client.
    Query(Client, Vec<u8>),
    /// The client is gone.
    Gone(Client),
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
        Serve {
            driver,
            engines: Vec::new(),
            partition,
            socket: Some(socket),
            local,
            accept: Some(accepting(listener)),
            sessions: BTreeMap::new(),
            exchanges: BTreeMap::new(),
            work: VecDeque::new(),
            rings: Vec::new(),
            stopped: Vec::new(),
            door: None,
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
                Work::Gone(client) => {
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
        self.engines[index].handle(input, now, &self.driver.fcx);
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
            return;
        }
        let mut door = self.driver.door.lock();
        if let Some(asker) = door.askers.get_mut(&id) {
            asker.answers.push(bytes);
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
                        let Some(mut socket) = bind_random(&self.driver.fcx, &machine.udp) else {
                            return self.work.push_back(unreachable);
                        };
                        socket.send_to(&transmit.bytes, transmit.to);
                        Exchange::Datagram(socket)
                    }
                    Transport::Tcp => {
                        let machine = machine.clone();
                        Exchange::Stream {
                            to: transmit.to,
                            job: Spawned::new(move |fcx| async move {
                                exchange_tcp(&fcx, &machine, &transmit).await
                            }),
                        }
                    }
                };
                self.exchanges.insert((index, token), exchange);
            }
            (Outgoing::Lookup { token, lookup }, Carrier::Upstream(Some(upstream))) => {
                let upstream = upstream.clone();
                let job =
                    Spawned::new(move |fcx| async move { upstream.lookup(&fcx, lookup).await });
                self.exchanges.insert((index, token), Exchange::Lookup(job));
            }
            // A resolver makes no lookups and an authority sends no bytes.
            // An authority with no upstream gets no answer, and its engine
            // gives up on the lookup at its deadline.
            _ => {}
        }
    }

    /// Steps each exchange, and gathers what came back for its engine.
    fn exchanges<S: Spawn, P>(&mut self, env: &mut Env<'_, S, P>)
    where
        udp::Socket: DatagramSocket<S, P>,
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
                        Ok(Ok(bytes)) => Some(Input::Reply {
                            token,
                            from: *to,
                            transport: Transport::Tcp,
                            bytes,
                        }),
                        Ok(Err(error)) => {
                            failure(error).map(|failure| Input::Failed { token, failure })
                        }
                        Err(_) => None,
                    };
                    self.work
                        .extend(input.map(|input| Work::Input(index, input)));
                }
                Exchange::Lookup(job) => {
                    let Poll::Ready(done) = job.step(env) else {
                        continue;
                    };
                    ended.push((index, token));
                    if let Ok(looked) = done {
                        let looked = Input::Looked { token, looked };
                        self.work.push_back(Work::Input(index, looked));
                    }
                }
            }
        }
        for key in ended {
            self.exchanges.remove(&key);
        }
    }

    /// Gathers what other procs asked at the door.
    fn door<S, P>(&mut self, env: &mut Env<'_, S, P>) {
        let read = match self.door {
            Some(read) => read,
            None => {
                let (read, post) = env.inbox(None);
                self.door = Some(read);
                self.driver.door.lock().post = Some(post);
                read
            }
        };
        // The rings carry nothing; emptying the inbox waits for the next.
        while let Ok(Some(_)) = env.recv(read) {}
        let asks = std::mem::take(&mut self.driver.door.lock().asks);
        self.work.extend(asks.into_iter().map(|ask| match ask {
            Asked::Query(client, bytes) => Work::Query(client, bytes),
            Asked::Gone(client) => Work::Gone(client),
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
    fn accept<S: Spawn, P>(&mut self, env: &mut Env<'_, S, P>) {
        let Some(job) = &mut self.accept else {
            return;
        };
        let Poll::Ready(done) = job.step(env) else {
            return;
        };
        self.accept = match done {
            Ok((listener, Ok(conn))) => {
                if let Some(conn) = self.driver.machine.admit(conn) {
                    self.open(env.now(), conn);
                }
                Some(accepting(listener))
            }
            Ok((_, Err(ConnError::Cancelled | ConnError::Closed))) | Err(_) => None,
            Ok((listener, Err(_))) => Some(accepting(listener)),
        };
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
                self.work.push_back(Work::Gone(stream.client));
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
    fn shut<S: Spawn, P>(&mut self, env: &mut Env<'_, S, P>) {
        let exchanges = std::mem::take(&mut self.exchanges).into_values();
        for exchange in exchanges.chain(std::mem::take(&mut self.stopped)) {
            exchange.stop(env);
        }
        if let Some(job) = self.accept.take() {
            job.cancel(env);
        }
        self.sessions.clear();
        self.socket = None;
        self.work.clear();
        let posts: Vec<LinkEnd> = {
            let mut door = self.driver.door.lock();
            door.closed = true;
            door.asks.clear();
            door.askers.values().map(|asker| asker.post).collect()
        };
        for post in posts {
            ring(env, post);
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
    S: Spawn,
    E: Engine + Send + 'static,
    tcp::TcpConnection: Connection<S, P>,
    udp::Socket: DatagramSocket<S, P>,
{
    type Output = ();

    fn step(&mut self, env: &mut Env<'_, S, P>) -> Poll<()> {
        let serve = &mut *self.0;
        for post in std::mem::take(&mut serve.rings) {
            ring(env, post);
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

/// The step that ends what a driver holds ([`Serve::shut`]).
struct Shut<'a, E: Engine + Send + 'static>(&'a mut Serve<E>);

impl<S: Spawn, P, E: Engine + Send + 'static> Step<S, P> for Shut<'_, E> {
    type Output = ();

    fn step(&mut self, env: &mut Env<'_, S, P>) -> Poll<()> {
        self.0.shut(env);
        Poll::Ready(())
    }
}

/// The accept of TCP port 53's next connection, as a job that hands the
/// listener back with it. It waits on the old TCP engine, and goes when
/// the world's hosts listen on EndHost (M5.N).
fn accepting(
    mut listener: tcp::Listener,
) -> Spawned<(tcp::Listener, Result<tcp::TcpConnection, ConnError>)> {
    Spawned::new(move |fcx| async move {
        let accepted = listener.accept(&fcx).await;
        (listener, accepted)
    })
}

/// One TCP client of port 53: queries after their two-octet lengths, which
/// may be pipelined, and answers in the order they are ready. The
/// connection stays open after an answer, until the client closes it or
/// it has been quiet for the network's DNS idle time (RFC 7766 §6.2.3).
struct Stream<C> {
    conn: C,
    client: Client,
    /// What its read buffer and its bytes not yet framed hold, charged to
    /// its sandbox's budget.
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
    /// Writes its answers, then reads, then waits for its idle time.
    fn step<S, P>(&mut self, env: &mut Env<'_, S, P>, idle: Duration) -> Turn
    where
        C: Connection<S, P>,
    {
        loop {
            if self.written < self.out.len() {
                match self.conn.poll_write(env, &self.out[self.written..]) {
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
            }
            if let Some(answer) = self.answers.pop_front() {
                // Engines fit stream answers to 65535 octets (RFC 1035
                // §4.2.2): one that does not fit ends the connection.
                match stream_framed(&answer) {
                    Some(framed) => self.out = framed,
                    None => return Turn::Done,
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
                    let mut end = false;
                    if let Some(charge) = &mut self.charge {
                        let need = self.buf.len() + self.input.len();
                        if need < charge.bytes() {
                            charge.shrink_to(need);
                        } else if !charge.grow_to(need) {
                            end = true;
                        }
                    }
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
    /// Its number, and the read end of the inbox its proc waits on.
    id: u64,
    read: LinkEnd,
    left: bool,
}

impl<E: Engine + Send + 'static> Waiting<E> {
    /// Leaves the door, once, and gives the post end of the driver's inbox
    /// to ring, if the driver is still there to hear it.
    fn leave(&mut self) -> Option<LinkEnd> {
        if std::mem::replace(&mut self.left, true) {
            return None;
        }
        let mut door = self.driver.door.lock();
        door.askers.remove(&self.id);
        if door.closed {
            return None;
        }
        door.asks.push_back(Asked::Gone(self.client.clone()));
        door.post
    }

    /// Leaves the door from the proc `env` steps, and rings the driver.
    fn leave_now<S, P>(&mut self, env: &mut Env<'_, S, P>) {
        if let Some(post) = self.leave() {
            ring(env, post);
        }
        env.close(self.read);
    }
}

/// A query dropped where no proc is stepped still leaves: the driver hears
/// of it at its next step.
impl<E: Engine + Send + 'static> Drop for Waiting<E> {
    fn drop(&mut self) {
        self.leave();
    }
}

impl<S, P, E: Engine + Send + 'static> Step<S, P> for Asking<E> {
    type Output = Option<Vec<u8>>;

    fn step(&mut self, env: &mut Env<'_, S, P>) -> Poll<Option<Vec<u8>>> {
        if let Some((client, bytes)) = self.query.take() {
            if self.driver.door.lock().closed {
                return Poll::Ready(None);
            }
            let (read, post) = env.inbox(None);
            let (id, client, door_post) = {
                let mut door = self.driver.door.lock();
                let id = door.next_client;
                door.next_client += 1;
                door.askers.insert(
                    id,
                    Asker {
                        answers: Vec::new(),
                        post,
                    },
                );
                let client = Client {
                    connection: Some(id),
                    ..client
                };
                door.asks.push_back(Asked::Query(client.clone(), bytes));
                (id, client, door.post)
            };
            self.waiting = Some(Waiting {
                driver: self.driver.clone(),
                client,
                id,
                read,
                left: false,
            });
            if let Some(post) = door_post {
                ring(env, post);
            }
        }
        let Some(waiting) = &mut self.waiting else {
            return Poll::Ready(None);
        };
        // The rings carry nothing; emptying the inbox waits for the next.
        while let Ok(Some(_)) = env.recv(waiting.read) {}
        let answer = {
            let mut door = self.driver.door.lock();
            let closed = door.closed;
            match door.askers.get_mut(&waiting.id) {
                Some(asker) if !asker.answers.is_empty() => Some(Some(asker.answers.remove(0))),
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
