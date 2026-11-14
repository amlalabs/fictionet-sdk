use super::addresses::{Allocator, Placed, Subnet, Subnet6, may_serve_v4, may_serve_v6};
use super::dns::HOST_TTL;
use super::{Hooks, LanSeg, Limits, normalize};
use fictionet::stdlib::layer::{
    Admit, Budget, ByteStream, CommandOf, Datagrams, Env, EventOf, Layer, Observe, Top,
};
use fictionet::stdlib::network::net as graph;
use fictionet::stdlib::network::route::Prefix;
use fictionet::stdlib::network::transport::Retirement;
use fictionet::stdlib::network::{ConnError, icmp, tcp, udp};
use fictionet::stdlib::network::{ConnInfo, Transport};
use fictionet::stdlib::protocols::dns::label_count;
use fictionet::stdlib::protocols::dns::op::Query;
use fictionet::stdlib::protocols::dns::rr::{LowerName, Name, RecordSet};
use fictionet::stdlib::services::dns::resolver::{Config, LocalZone};
use fictionet::stdlib::services::dns::zone::{
    Denied, EmptyApex, Fact, Node, Revision, Transparent, View, ZoneData, additional_targets,
};
use fictionet::stdlib::services::stack::{self, StreamEnd, StreamLimits};
use fictionet::stdlib::services::tls::{self, CertifiedKey, HandshakeError};
use fictionet::sync::Mutex;
use fictionet::{BoxedConnection, Cx};
use fictionet::{RunBoxed, RunPickStep, RunStep, RunWork};
#[cfg(test)]
use std::any::Any;
use std::collections::{BTreeMap, HashMap, HashSet, hash_map::Entry};
use std::future::Future;
use std::net::{IpAddr, Ipv4Addr, Ipv6Addr, SocketAddr};
use std::sync::{Arc, RwLock, Weak};
use std::task::{Poll, Waker};
use std::time::Duration;

#[cfg(doc)]
use super::{Net, NetHandle};

#[cfg(doc)]
use fictionet::stdlib::web::httpd;
use fictionet_buf::Audit;

// ---------------------------------------------------------------------------
// Hosts

/// Which address families a host has.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Family {
    Both,
    V4,
    V6,
}

/// Picks the certificate for one handshake, with randomness from the `Cx`,
/// at once or after a step ([`tls::Pick`]). A step may take time (a check of
/// the real host, say): only that handshake waits, up to its deadline,
/// while the world goes on.
pub type CertificateFor =
    Arc<dyn Fn(&Cx) -> tls::Pick<Arc<CertifiedKey>, RunPickStep<Arc<CertifiedKey>>> + Send + Sync>;

/// One connection, accepted on a port of a machine, as a [`Port`] gets
/// it.
pub struct Arrival {
    /// The connection: after the TLS handshake, on a TLS port.
    pub conn: BoxedConnection,
    /// Who it is from, and where it arrived.
    pub info: ConnInfo,
    /// The TCP socket underneath, to keep a count until it is gone
    /// ([`Retirement::hold_until_gone`]) or to reset it.
    pub socket: Arc<dyn Retirement>,
    /// The budget of the sandbox it came from. `None` if it came from no
    /// attached sandbox, such as a route ([`Net::route`]).
    pub budget: Option<Budget>,
    /// The network's limits and timers ([`Net::limits`]), such as
    /// [`Limits::handshake`], how long a client has to send its first
    /// bytes, and [`Limits::dns_tcp_idle`] for a port that serves DNS.
    pub limits: Limits,
}

/// A plain or negotiated TLS stream before its application is constructed.
/// [`Application::stack`] receives this context without a connection adapter.
pub struct Opening {
    /// Who it is from, where it arrived, and the name and protocol TLS
    /// settled ([`ConnInfo::sni`], [`ConnInfo::alpn`]).
    pub info: ConnInfo,
    /// The TCP socket underneath.
    pub socket: Arc<dyn Retirement>,
    /// The budget of the sandbox it came from, which the whole stack is
    /// charged to.
    pub budget: Option<Budget>,
    /// The network's limits and timers.
    pub limits: Limits,
}

impl Opening {
    /// The arrival of `conn`, which carries this opening's stream.
    pub fn arrive(self, conn: BoxedConnection) -> Arrival {
        Arrival {
            conn,
            info: self.info,
            socket: self.socket,
            budget: self.budget,
            limits: self.limits,
        }
    }
}

/// The application served on a plain or negotiated TLS stream.
/// Transport policy and sharing belong to the containing [`Port`].
pub trait Application: Send + Sync + 'static {
    /// Serves a stream as a step of the run.
    fn serve_connection(&self, fcx: Cx, arrival: Arrival) -> RunPickStep<()>;

    /// Constructs the application directly on the transport child.
    fn stack(&self, fcx: &Cx, opening: &Opening) -> PortStack {
        let _ = (fcx, opening);
        PortStack::UseConnection
    }
}

/// Constructs a listener's handshake policy when its socket opens.
#[derive(Clone)]
pub struct AnswerFor {
    make: Arc<dyn Fn() -> Box<tcp::DynAnswer> + Send + Sync>,
    shareable: bool,
}

impl AnswerFor {
    /// A handshake policy tied to this port's application, such as one
    /// that keeps per-connection state. A port with one is never shared
    /// with another host.
    pub fn exclusive(make: impl Fn() -> Box<tcp::DynAnswer> + Send + Sync + 'static) -> Self {
        Self {
            make: Arc::new(make),
            shareable: false,
        }
    }

    /// A handshake policy of the machine rather than of one application,
    /// such as an operating system's SYN options. When it is the first
    /// on a port, it answers for every host that shares the port.
    pub fn shared(make: impl Fn() -> Box<tcp::DynAnswer> + Send + Sync + 'static) -> Self {
        Self {
            make: Arc::new(make),
            shareable: true,
        }
    }

    /// Whether the policy may answer for other hosts on its port.
    pub fn shareable(&self) -> bool {
        self.shareable
    }

    /// Constructs the policy for a newly opened socket.
    pub fn make(&self) -> Box<tcp::DynAnswer> {
        (self.make)()
    }
}

/// Prepares an endpoint's registrations without changing either port.
/// The returned token commits without failure; dropping it changes nothing.
pub type ShareFor =
    Arc<dyn Fn(SocketAddr, &[String], &Port) -> Option<PreparedShare> + Send + Sync>;

/// All parts of a TCP service. Wrappers replace the parts they own and
/// carry the rest of this record through unchanged.
#[derive(Clone)]
pub struct Port {
    /// The application, including its native stack or connection adapter.
    pub application: Arc<dyn Application>,
    /// Handshake policy; absence uses the endpoint's plain handshake.
    pub answer: Option<AnswerFor>,
    /// TLS implementation. The first port on a listener chooses it.
    pub tls_factory: fictionet::run::TlsFactory,
    /// Protocols advertised for this port's TLS names.
    pub alpn: Vec<Vec<u8>>,
    /// Pending connection limit. The first port on a listener chooses it.
    pub backlog: Option<usize>,
    /// Endpoint registration policy. Absence permits only application identity.
    pub sharing: Option<ShareFor>,
    /// Typed HTTP sites available to the registration policy.
    pub sites: Option<fictionet::stdlib::web::httpd::Sites>,
}

impl Port {
    /// A plain service with the default TLS implementation and TCP policy.
    pub fn new(application: impl Application) -> Self {
        Self {
            application: Arc::new(application),
            answer: None,
            tls_factory: fictionet::run::TlsFactory::default(),
            alpn: Vec::new(),
            backlog: None,
            sharing: None,
            sites: None,
        }
    }

    /// Prepares another port's names at this endpoint. Several tokens may
    /// be prepared before any commit, and commit in declaration order.
    pub fn prepare_share(
        &self,
        local: SocketAddr,
        names: &[String],
        other: &Port,
    ) -> Option<PreparedShare> {
        match &self.sharing {
            Some(share) => share(local, names, other),
            None => Arc::ptr_eq(&self.application, &other.application)
                .then(|| PreparedShare::new(|| {})),
        }
    }

    /// Serves an existing connection with this application's selected stack.
    /// Application wrappers can use this when they must control its future.
    pub fn serve_connection(&self, fcx: Cx, arrival: Arrival) -> RunPickStep<()> {
        let opening = Opening {
            info: arrival.info.clone(),
            socket: arrival.socket.clone(),
            budget: arrival.budget.clone(),
            limits: arrival.limits,
        };
        match self.application.stack(&fcx, &opening) {
            PortStack::UseConnection => self.application.serve_connection(fcx, arrival),
            PortStack::Refused => {
                arrival.socket.reset();
                tls::BoxedStep::new(())
            }
            PortStack::Stack(application) => {
                let limits = StreamLimits {
                    idle: None,
                    write_timeout: Some(arrival.limits.write_timeout),
                };
                let budget = arrival.budget.unwrap_or_else(|| fcx.unlimited_budget());
                serve_stack(
                    &fcx,
                    arrival.conn,
                    &arrival.info,
                    arrival.socket,
                    application,
                    budget,
                    limits,
                )
            }
        }
    }
}

/// How a port serves one accepted stream.
pub enum PortStack {
    /// Attach this application directly to the stream.
    Stack(RunBoxed),
    /// Refuse the stream and close its transport child.
    Refused,
    /// Call [`Application::serve_connection`] through a connection adapter.
    UseConnection,
}

/// A side-effect-free sharing decision from [`Port::prepare_share`].
/// Dropping it cancels the registration. Only [`commit`](Self::commit)
/// changes the server.
pub struct PreparedShare {
    commit: Box<dyn FnOnce() + Send>,
    tls_server: Option<Arc<Port>>,
}

impl PreparedShare {
    /// Captures an infallible commit, including its local endpoint and
    /// the prepared registration. The closure runs only on commit.
    pub fn new(commit: impl FnOnce() + Send + 'static) -> PreparedShare {
        PreparedShare {
            commit: Box::new(commit),
            tls_server: None,
        }
    }

    /// Chooses the application server for these TLS names after sharing.
    /// This server can retain shared routing while choosing its own ALPN
    /// protocols and application. Plain connections still use the first
    /// server; the TLS implementation also remains the listener's first.
    pub fn tls_server(mut self, server: Arc<Port>) -> Self {
        self.tls_server = Some(server);
        self
    }

    /// Applies the prepared registration. This must not fail or reject it.
    pub fn commit(self) {
        (self.commit)();
    }
}

/// The connections a port served with [`Host::tcp_stack`] serves at once
/// to each sandbox.
pub const DEFAULT_MAX_CONNS: usize = 64;

/// Sends typed application reports to their sink before transport erasure.
#[derive(Audit)]
struct Observing<L, O> {
    layer: L,
    #[audit(skip)]
    observer: Arc<Mutex<O>>,
}

struct SharedObserver<'a, O>(&'a Mutex<O>);

impl<E, O: Observe<E>> Observe<E> for SharedObserver<'_, O> {
    fn observe(&mut self, event: E) {
        self.0.lock().observe(event);
    }

    fn interested(&self) -> bool {
        self.0.lock().interested()
    }
}

impl<L: Layer, O: Observe<L::Report>> Layer for Observing<L, O> {
    type Lower = L::Lower;
    type Upper = L::Upper;
    type Report = std::convert::Infallible;
    type Timer = L::Timer;
    type Work = L::Work;
    type Done = L::Done;
    type Error = L::Error;

    fn depth(&self) -> usize {
        1 + self.layer.depth()
    }
    fn is_terminal(&self) -> bool {
        self.layer.is_terminal()
    }
    fn on_event(
        &mut self,
        env: &mut Env<'_, Self::Report, Self::Timer>,
        event: EventOf<Self::Lower>,
    ) -> Result<Admit<EventOf<Self::Lower>>, Self::Error> {
        env.observed(&mut SharedObserver(&self.observer), |env| {
            self.layer.on_event(env, event)
        })
    }
    fn on_command(
        &mut self,
        env: &mut Env<'_, Self::Report, Self::Timer>,
        command: CommandOf<Self::Upper>,
    ) -> Result<Admit<CommandOf<Self::Upper>>, Self::Error> {
        env.observed(&mut SharedObserver(&self.observer), |env| {
            self.layer.on_command(env, command)
        })
    }
    fn on_timer(
        &mut self,
        env: &mut Env<'_, Self::Report, Self::Timer>,
        timer: Self::Timer,
    ) -> Result<(), Self::Error> {
        env.observed(&mut SharedObserver(&self.observer), |env| {
            self.layer.on_timer(env, timer)
        })
    }
    fn on_done(
        &mut self,
        env: &mut Env<'_, Self::Report, Self::Timer>,
        done: Self::Done,
    ) -> Result<(), Self::Error> {
        env.observed(&mut SharedObserver(&self.observer), |env| {
            self.layer.on_done(env, done)
        })
    }
    fn advance(
        &mut self,
        env: &mut Env<'_, Self::Report, Self::Timer>,
    ) -> Result<bool, Self::Error> {
        env.observed(&mut SharedObserver(&self.observer), |env| {
            self.layer.advance(env)
        })
    }
    fn take_command(
        &mut self,
        env: &mut Env<'_, Self::Report, Self::Timer>,
    ) -> Option<CommandOf<Self::Lower>> {
        env.observed(&mut SharedObserver(&self.observer), |env| {
            self.layer.take_command(env)
        })
    }
    fn take_event(&mut self, env: &mut Env<'_, Self::Report, Self::Timer>) -> Option<EventOf<Self::Upper>> {
        env.observed(&mut SharedObserver(&self.observer), |env| self.layer.take_event(env))
    }
    fn take_urgent(&mut self, env: &mut Env<'_, Self::Report, Self::Timer>) -> Option<EventOf<Self::Upper>> {
        env.observed(&mut SharedObserver(&self.observer), |env| self.layer.take_urgent(env))
    }
    fn take_work(&mut self, env: &mut Env<'_, Self::Report, Self::Timer>) -> Option<Self::Work> {
        env.observed(&mut SharedObserver(&self.observer), |env| self.layer.take_work(env))
    }
    fn cancel(&mut self, env: &mut Env<'_, Self::Report, Self::Timer>) {
        env.observed(&mut SharedObserver(&self.observer), |env| self.layer.cancel(env))
    }
}

/// Serves a layer stack made fresh for each connection.
struct StackAccept<M, O> {
    make: M,
    observer: Arc<Mutex<O>>,
    max_conns: usize,
    limits: StreamLimits,
    open: Shares,
}

/// The connections a port serves at once, counted for each sandbox apart,
/// by its id: one that holds all it may, for as long as it likes, leaves
/// every other sandbox its own. Peers that are no sandbox, such as a
/// route's, count together.
#[derive(Clone, Default)]
struct Shares(Arc<Mutex<HashMap<u64, usize>>>);

impl Shares {
    /// Counts one more connection from `info`'s sandbox, unless it already
    /// has `max` open. The count lasts as long as the guard.
    fn enter(&self, info: &ConnInfo, max: usize) -> Option<Share> {
        let sandbox = info.sandbox.as_ref().map_or(0, |sandbox| sandbox.id);
        let mut open = self.0.lock();
        let count = open.entry(sandbox).or_default();
        if *count >= max {
            return None;
        }
        *count += 1;
        Some(Share {
            shares: self.clone(),
            sandbox,
        })
    }
}

/// One connection counted in its sandbox's share until it is dropped.
struct Share {
    shares: Shares,
    sandbox: u64,
}

impl Drop for Share {
    fn drop(&mut self) {
        let mut open = self.shares.0.lock();
        if let Entry::Occupied(mut count) = open.entry(self.sandbox) {
            *count.get_mut() -= 1;
            if *count.get() == 0 {
                count.remove();
            }
        }
    }
}

impl<L, M, O> Application for StackAccept<M, O>
where
    L: Layer<Lower = ByteStream, Upper = Top> + Audit + Send + 'static,
    L: Audit,
    L::Work: RunWork<Output = L::Done> + Audit,
    L::Done: Audit + Send,
    L::Error: Into<stack::BoxError> + Send + Sync,
    M: Fn(&ConnInfo) -> L + Send + Sync + 'static,
    O: Observe<L::Report> + Send + 'static,
{
    fn stack(&self, fcx: &Cx, opening: &Opening) -> PortStack {
        let Some(guard) = self.open.enter(&opening.info, self.max_conns) else {
            return PortStack::Refused;
        };
        opening.socket.hold_until_gone(Box::new(guard));
        PortStack::Stack(RunBoxed::new(stack::Session::new(
            Observing {
                layer: (self.make)(&opening.info),
                observer: self.observer.clone(),
            },
            self.limits,
            fcx.now(),
        )))
    }

    fn serve_connection(&self, fcx: Cx, arrival: Arrival) -> RunPickStep<()> {
        let Some(guard) = self.open.enter(&arrival.info, self.max_conns) else {
            arrival.socket.reset();
            return tls::BoxedStep::new(());
        };
        arrival.socket.hold_until_gone(Box::new(guard));
        let layer = Observing {
            layer: (self.make)(&arrival.info),
            observer: self.observer.clone(),
        };
        let budget = arrival.budget.unwrap_or_else(|| fcx.unlimited_budget());
        let (conn, info, socket, limits) =
            (arrival.conn, arrival.info, arrival.socket, self.limits);
        serve_stack(&fcx, conn, &info, socket, layer, budget, limits)
    }
}

fn serve_stack<L>(
    fcx: &Cx,
    conn: BoxedConnection,
    info: &ConnInfo,
    socket: Arc<dyn Retirement>,
    layer: L,
    budget: Budget,
    limits: StreamLimits,
) -> RunPickStep<()>
where
    L: Layer<Lower = ByteStream, Upper = Top> + Audit + Send + 'static,
    L::Work: RunWork<Output = L::Done> + Send,
    L::Done: Audit + Send,
    L::Error: Into<stack::BoxError> + Send + Sync,
    L::Report: Audit + Send,
{
    tls::BoxedStep::new(fictionet::run::stream(
        fcx, conn, info, layer, budget, limits, drop,
    ))
    .map(move |result| {
        if let Ok(StreamEnd::Reset) = result {
            socket.reset();
        }
    })
}

/// Serves one UDP port of a host with one layer stack on the port's socket,
/// which gets every datagram with its sender's address. [`Host::udp_stack`]
/// makes one from a factory; [`httpd::Server`] serves HTTP/3 with one.
pub trait DatagramServer: Send + Sync + 'static {
    /// Runs the service on its bound socket. Connection protocols place
    /// their application stacks in their own connection procs.
    fn serve(
        &self,
        fcx: &Cx,
        info: &ConnInfo,
        socket: udp::Socket,
    ) -> RunPickStep<fictionet::Result>;
}

/// Prepares names on a shared UDP endpoint without publishing them.
pub type DatagramShareFor =
    Arc<dyn Fn(SocketAddr, &[String], &DatagramPort) -> Option<PreparedShare> + Send + Sync>;

/// A UDP service and its endpoint registration policy. Wrappers replace
/// the server while retaining the registration data and sharing policy.
#[derive(Clone)]
pub struct DatagramPort {
    /// The stack or connection listener serving the socket.
    pub server: Arc<dyn DatagramServer>,
    /// Absence permits sharing only with the same server instance.
    pub sharing: Option<DatagramShareFor>,
    /// HTTP/3 registration data, independent of the server's wrapper type.
    pub site: Option<fictionet::stdlib::web::httpd::Http3Site>,
}

impl<T: DatagramServer> From<T> for DatagramPort {
    fn from(server: T) -> Self {
        Self {
            server: Arc::new(server),
            sharing: None,
            site: None,
        }
    }
}

impl DatagramPort {
    /// Prepares a registration; only committing the result publishes it.
    pub fn prepare_share(
        &self,
        local: SocketAddr,
        names: &[String],
        other: &Self,
    ) -> Option<PreparedShare> {
        match &self.sharing {
            Some(share) => share(local, names, other),
            None => Arc::ptr_eq(&self.server, &other.server).then(|| PreparedShare::new(|| {})),
        }
    }
}

/// Serves a UDP port with one layer stack made by `make`.
struct StackDatagrams<M, O> {
    make: M,
    observer: Arc<Mutex<O>>,
    budget: Budget,
}

impl<L, M, O> DatagramServer for StackDatagrams<M, O>
where
    L: Layer<Lower = Datagrams<SocketAddr>, Upper = Top> + Send + 'static,
    L: Audit,
    L::Work: RunWork<Output = L::Done> + Audit,
    L::Done: Audit + Send,
    L::Error: core::error::Error + Send + Sync + 'static,
    M: Fn(&ConnInfo) -> L + Send + Sync + 'static,
    O: Observe<L::Report> + Send + 'static,
{
    fn serve(
        &self,
        _: &Cx,
        info: &ConnInfo,
        socket: udp::Socket,
    ) -> RunPickStep<fictionet::Result> {
        RunPickStep::new(socket.attach(
            RunBoxed::new(Observing {
                layer: (self.make)(info),
                observer: self.observer.clone(),
            }),
            self.budget.clone(),
        ))
    }
}

/// Which names a TLS service on a port answers to, by the SNI the client
/// sends.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Sni {
    /// Every name, and none: the port's fallback.
    Any,
    /// Each of the host's DNS names ([`Host::dns_name`]).
    Names,
    /// This name.
    Name(String),
}

impl From<&str> for Sni {
    fn from(name: &str) -> Sni {
        Sni::Name(normalize(name))
    }
}

/// What a host serves on one port.
#[derive(Clone)]
pub(super) enum PortSpec {
    Tcp(Arc<Port>),
    Tls {
        sni: Sni,
        config: CertificateFor,
        accept: Arc<Port>,
    },
    Udp(Arc<DatagramPort>),
}

/// One host: its addresses, DNS names, services and programs. See
/// [`Net::host`] and [`NetHandle::add_host`].
#[derive(Clone)]
pub struct Host {
    pub(super) label: String,
    pub(super) names: Vec<String>,
    at: Option<Ipv4Addr>,
    at_v6: Option<Ipv6Addr>,
    family: Family,
    pub(super) ports: Vec<(u16, PortSpec)>,
    lan: Option<super::Lan>,
    tcp_options: tcp::Options,
    tcp_factory: tcp::Factory,
    ip_factory: fictionet::stdlib::network::packet::Factory,
    programs: Vec<Arc<dyn RunProgram>>,
    delay: Option<Duration>,
    icmp_options: icmp::Options,
    udp_settings: udp::Settings,
}

impl Host {
    /// A host called `label`, with no names or services.
    pub fn new(label: &str) -> Host {
        Host {
            label: label.to_owned(),
            names: Vec::new(),
            at: None,
            at_v6: None,
            family: Family::Both,
            ports: Vec::new(),
            lan: None,
            tcp_options: tcp::Options::default(),
            tcp_factory: tcp::Factory::default(),
            ip_factory: fictionet::stdlib::network::packet::Factory::default(),
            programs: Vec::new(),
            delay: None,
            icmp_options: icmp::Options::default(),
            udp_settings: udp::Settings::default(),
        }
    }

    /// Replaces the IP layer shared by this machine's TCP and UDP services.
    /// The first host installed at an address selects its packet stack.
    pub fn ip_factory(mut self, factory: fictionet::stdlib::network::packet::Factory) -> Self {
        self.ip_factory = factory;
        self
    }

    /// Replaces TCP beneath this machine's application stacks and programs.
    /// The first host installed at an address selects its transport.
    pub fn tcp_factory(mut self, factory: tcp::Factory) -> Self {
        self.tcp_factory = factory;
        self
    }

    /// Sets transport choices for this host's TCP endpoints.
    pub fn tcp_options(mut self, options: tcp::Options) -> Self {
        self.tcp_options = options;
        self
    }

    /// Sets this host's echo and UDP error reply choices.
    pub fn icmp_options(mut self, options: icmp::Options) -> Self {
        self.icmp_options = options;
        self
    }

    /// Sets the choices for this host's UDP endpoints.
    pub fn udp_settings(mut self, settings: udp::Settings) -> Self {
        self.udp_settings = settings;
        self
    }

    /// Serves the host at `addr`, IPv4 or IPv6, which sets its address of
    /// that family. Two calls give it both. A family without `at` gets a
    /// free address from that family's range.
    ///
    /// The address must be one a host can have, outside the sandboxes'
    /// subnet: not unspecified, broadcast, multicast or loopback, and for
    /// IPv6 not link-local or IPv4-mapped. If it is not, [`Net::start`]
    /// fails, and so does [`NetHandle::add_host`].
    pub fn at(self, addr: impl Into<IpAddr>) -> Host {
        match addr.into() {
            IpAddr::V4(a) => Host {
                at: Some(a),
                ..self
            },
            IpAddr::V6(a) => Host {
                at_v6: Some(a),
                ..self
            },
        }
    }

    /// Places the host on the LAN called `lan` ([`Net::lan`]): it has one
    /// address, of the LAN's family, inside the LAN's prefix (the one given
    /// with [`at`](Self::at), or a free one), and shares the subnet with
    /// the LAN's other hosts and members.
    pub fn on(self, lan: &super::Lan) -> Host {
        Host {
            lan: Some(lan.clone()),
            ..self
        }
    }

    /// Gives the host only an IPv4 address.
    pub fn ipv4_only(self) -> Host {
        Host {
            family: Family::V4,
            ..self
        }
    }

    /// Gives the host only an IPv6 address.
    pub fn ipv6_only(self) -> Host {
        Host {
            family: Family::V6,
            ..self
        }
    }

    /// Declares `name` for the host: the gateway's resolver answers it with
    /// the host's addresses (see [`Declared`]). A host can have many names;
    /// its HTTP sites and TLS services for [`Sni::Names`] are served under
    /// each.
    pub fn dns_name(mut self, name: &str) -> Host {
        self.names.push(normalize(name));
        self
    }

    /// Serves TCP `port` with `accept`.
    pub fn port_server(mut self, port: u16, accept: impl Into<Port>) -> Host {
        self.ports
            .push((port, PortSpec::Tcp(Arc::new(accept.into()))));
        self
    }

    /// Serves TCP `port` with TLS for the names `sni` gives, with the
    /// certificate `certificate_for` returns for each handshake, then `accept`.
    /// The default composition is `Chain<TlsLayer, Later<RunBoxed>>` through
    /// `Secure`; `accept.stack` constructs the application in the box.
    /// The first TLS server at an address and port supplies the listener's
    /// [`Port::tls_factory`], including for names installed later.
    pub fn tls_accept(
        self,
        port: u16,
        sni: impl Into<Sni>,
        certificate_for: impl Fn(&Cx) -> Arc<CertifiedKey> + Send + Sync + 'static,
        accept: impl Into<Port>,
    ) -> Host {
        self.tls_for(
            port,
            sni,
            Arc::new(move |fcx| tls::Pick::Now(certificate_for(fcx))),
            accept,
        )
    }

    /// [`tls_accept`](Self::tls_accept) with a certificate picked at once or
    /// after a step of type `W` ([`tls::Pick`]): each handshake waits for
    /// its own, up to its deadline.
    /// Uses the same `Chain<TlsLayer, Later<RunBoxed>>` default composition
    /// and listener-level factory rule as [`tls_accept`](Self::tls_accept).
    pub fn tls_accept_when<W>(
        self,
        port: u16,
        sni: impl Into<Sni>,
        certificate_for: impl Fn(&Cx) -> tls::Pick<Arc<CertifiedKey>, W> + Send + Sync + 'static,
        accept: impl Into<Port>,
    ) -> Host
    where
        W: RunStep<Output = Arc<CertifiedKey>> + fictionet_buf::Audit + Send + 'static,
    {
        self.tls_for(
            port,
            sni,
            Arc::new(move |fcx| certificate_for(fcx).boxed()),
            accept,
        )
    }

    /// Serves TCP `port` with TLS for the names `sni` gives, with the
    /// certificate `config` picks for each handshake, then `accept`.
    pub(crate) fn tls_for(
        mut self,
        port: u16,
        sni: impl Into<Sni>,
        config: CertificateFor,
        accept: impl Into<Port>,
    ) -> Host {
        let spec = PortSpec::Tls {
            sni: sni.into(),
            config,
            accept: Arc::new(accept.into()),
        };
        self.ports.push((port, spec));
        self
    }

    /// Serves the literal TCP `port`, including zero, with a layer stack
    /// made by `make` for each connection, from the connection's
    /// [`ConnInfo`], which numbers it and names its sandbox.
    /// It attaches to the transport child with the default [`StreamLimits`],
    /// charging the sandbox's budget, at most [`DEFAULT_MAX_CONNS`] at
    /// once from each sandbox, so a sandbox that holds all of its own
    /// leaves the others theirs; peers that are no sandbox share one count.
    /// Past that, a new connection is reset as soon as it is accepted, and
    /// each counts until its socket is gone. A connection the stack resets
    /// is reset.
    /// Across all services, a machine's native TCP application router holds
    /// at most 4096 live children, the bound of
    /// [`fictionet::stdlib::layer::Children`]. Closing transport sockets
    /// continue to count against admission after their application leaves.
    /// Reports reach `observer` in their original type before boxing. Use
    /// [`fictionet::stdlib::layer::Discard`] to skip making reports.
    pub fn tcp_stack<L, M, O>(self, port: u16, observer: O, make: M) -> Host
    where
        L: Layer<Lower = ByteStream, Upper = Top> + Audit + Send + 'static,
        L: Audit,
        L::Work: RunWork<Output = L::Done> + Audit,
        L::Done: Audit + Send,
        L::Error: Into<stack::BoxError> + Send + Sync,
        M: Fn(&ConnInfo) -> L + Send + Sync + 'static,
        O: Observe<L::Report> + Send + 'static,
    {
        self.tcp_stack_with(
            port,
            StreamLimits::default(),
            DEFAULT_MAX_CONNS,
            observer,
            make,
        )
    }

    /// The same with these limits and at most `max_conns` connections at
    /// once from each sandbox, subject to the machine's application-router
    /// bound documented on [`Host::tcp_stack`].
    pub fn tcp_stack_with<L, M, O>(
        self,
        port: u16,
        limits: StreamLimits,
        max_conns: usize,
        observer: O,
        make: M,
    ) -> Host
    where
        L: Layer<Lower = ByteStream, Upper = Top> + Audit + Send + 'static,
        L: Audit,
        L::Work: RunWork<Output = L::Done> + Audit,
        L::Done: Audit + Send,
        L::Error: Into<stack::BoxError> + Send + Sync,
        M: Fn(&ConnInfo) -> L + Send + Sync + 'static,
        O: Observe<L::Report> + Send + 'static,
    {
        self.port_server(
            port,
            Port::new(StackAccept {
                make,
                observer: Arc::new(Mutex::new(observer)),
                max_conns,
                limits,
                open: Shares::default(),
            }),
        )
    }

    /// Serves TCP `port` with TLS for the names `sni` gives, with the
    /// certificate `certificate_for` returns for each handshake, then a layer stack
    /// made by `make` for each connection over the decrypted stream, as
    /// [`tcp_stack`](Self::tcp_stack) does over TCP. Its [`ConnInfo`] has
    /// the name and protocol TLS settled. Several TLS servers on one port
    /// route by SNI; a name with no entry is rejected with
    /// `unrecognized_name`.
    pub fn tls_stack<L, M, O>(
        self,
        port: u16,
        sni: impl Into<Sni>,
        certificate_for: impl Fn(&Cx) -> Arc<CertifiedKey> + Send + Sync + 'static,
        observer: O,
        make: M,
    ) -> Host
    where
        L: Layer<Lower = ByteStream, Upper = Top> + Audit + Send + 'static,
        L: Audit,
        L::Work: RunWork<Output = L::Done> + Audit,
        L::Done: Audit + Send,
        L::Error: Into<stack::BoxError> + Send + Sync,
        M: Fn(&ConnInfo) -> L + Send + Sync + 'static,
        O: Observe<L::Report> + Send + 'static,
    {
        let accept = StackAccept {
            make,
            observer: Arc::new(Mutex::new(observer)),
            max_conns: DEFAULT_MAX_CONNS,
            limits: StreamLimits::default(),
            open: Shares::default(),
        };
        self.tls_accept(port, sni, certificate_for, Port::new(accept))
    }

    /// Serves UDP `port` with one layer stack made by `make` from the
    /// socket's [`ConnInfo`]: its address, which says the port the
    /// endpoint chose for port zero, and [`Transport::Udp`]. The stack
    /// holds the conversation for the socket's whole life and gets every
    /// datagram with its sender's address directly from its UDP child. Port
    /// zero asks the endpoint to choose a free port
    /// ([`udp::Endpoint::bind`]). Retained datagrams and layer state share
    /// `budget` across every sender and every instance of this host.
    /// A machine's native UDP application router holds at most 4096 socket
    /// children, the bound of [`fictionet::stdlib::layer::Children`].
    /// Reports reach `observer` before boxing; [`fictionet::stdlib::layer::Discard`]
    /// explicitly disables them.
    pub fn udp_stack<L, M, O>(self, port: u16, budget: Budget, observer: O, make: M) -> Host
    where
        L: Layer<Lower = Datagrams<SocketAddr>, Upper = Top> + Send + 'static,
        L: Audit,
        L::Work: RunWork<Output = L::Done> + Audit,
        L::Done: Audit + Send,
        L::Error: core::error::Error + Send + Sync + 'static,
        M: Fn(&ConnInfo) -> L + Send + Sync + 'static,
        O: Observe<L::Report> + Send + 'static,
    {
        self.udp_server(
            port,
            StackDatagrams {
                make,
                observer: Arc::new(Mutex::new(observer)),
                budget,
            },
        )
    }

    /// Serves UDP `port` with `server`. Hosts at one address that serve the
    /// same port share its one socket when the first host's server agrees
    /// ([`DatagramPort::prepare_share`]), as sites share a TCP port.
    pub fn udp_server(mut self, port: u16, server: impl Into<DatagramPort>) -> Host {
        self.ports
            .push((port, PortSpec::Udp(Arc::new(server.into()))));
        self
    }

    /// Runs `program` on each of this host's machines once the host is
    /// placed, with that machine's [`Endpoints`]. A host with an IPv4 and
    /// an IPv6 address has two machines, so the program runs twice. On a
    /// machine that another host made first, the program starts at once
    /// and shares the machine's endpoints with every other program there.
    ///
    /// An error from the program fails the network's region, as an error
    /// from any of the world's tasks does. A program that may fail without
    /// ending the world handles its own errors and returns `Ok(())`.
    pub fn program(mut self, program: impl Program) -> Host {
        self.programs.push(Arc::new(program));
        self
    }

    /// Delays every packet between each of this host's machines and the
    /// network by `by`, in each direction ([`Shaper::delay`](fictionet::stdlib::network::Shaper::delay)),
    /// so a round trip to the host takes `2 * by` longer. The delay is
    /// set when a machine is made: a host placed at an address that
    /// already has a machine keeps that machine's link as it is.
    pub fn delay(self, by: Duration) -> Host {
        Host {
            delay: Some(by),
            ..self
        }
    }
}

// ---------------------------------------------------------------------------
// Programs

/// A machine's side of the network, for a [`Program`] that runs on it.
///
/// The endpoints are the machine's own: a connection from
/// [`tcp::Endpoint::connect`] or a datagram from a socket of
/// [`udp::Endpoint::bind`] leaves from [`addr`](Self::addr) through the
/// network's router, as a packet from any host does. Listeners and sockets
/// a program opens share the machine's ports with the host's services, so
/// a port either has is taken for the other.
#[derive(Clone)]
pub struct Endpoints {
    /// The machine's address.
    pub addr: IpAddr,
    /// The machine's TCP endpoint.
    pub tcp: tcp::Endpoint,
    /// The machine's UDP endpoint.
    pub udp: udp::Endpoint,
    admission: Admission,
    limits: Limits,
}

impl Endpoints {
    pub(super) fn observe_dns(&self, event: &fictionet::stdlib::services::dns::Event) {
        if let Some(observe) = &self.admission.hooks.dns_observe {
            observe(event);
        }
    }

    /// The network's limits and timers ([`Net::limits`]), for a program
    /// that serves what the network's own services serve, such as DNS over
    /// TCP with [`Limits::dns_tcp_idle`].
    pub fn limits(&self) -> Limits {
        self.limits
    }

    /// The sandbox that `peer` belongs to, or `None` for a peer that is no
    /// sandbox.
    pub fn sandbox_of(&self, peer: IpAddr) -> Option<super::Sandbox> {
        self.admission.hooks.sandbox_of(peer)
    }

    /// The service budget of the sandbox that `peer` belongs to
    /// ([`Limits::sandbox_budget`]), for a program that charges what it
    /// holds for that sandbox's connections, as [`Arrival::budget`] is for
    /// a port's server. `None` for a peer that is no attached sandbox, or
    /// a trusted one.
    pub fn budget_of(&self, peer: IpAddr) -> Option<Budget> {
        let hooks = &self.admission.hooks;
        hooks.budget(hooks.sandbox_at(peer).id)
    }

    /// Applies the network's per-peer connection limit
    /// ([`Limits::connections_per_peer`]) to a connection the program
    /// accepted, as the host's services have it applied for them. Returns
    /// the connection, counted until it is gone, or `None` after resetting
    /// it when its peer already has as many open as it may.
    pub fn admit(&self, conn: tcp::TcpConnection) -> Option<tcp::TcpConnection> {
        self.admission.peers.admit(conn)
    }

    /// Applies the same peer limit to a replacement transport. The transport
    /// owns the admission count until retirement, including after its
    /// application ends. A refusal resets the connection.
    pub fn admit_transport(&self, peer: IpAddr, socket: &dyn Retirement) -> bool {
        self.admission.peers.admit_transport(peer, socket)
    }
}

/// Code that runs on a machine, as a resolver, a mail relay or a bot would
/// on a real one. [`Host::program`] runs it. Any
/// `Fn(Cx, Endpoints) -> impl Future<Output = fictionet::Result>` is one:
///
/// ```
/// # use fictionet::stdlib::world::net::{Endpoints, Host};
/// # use fictionet::Cx;
/// let greeter = Host::new("greeter").program(|_fcx: Cx, machine: Endpoints| async move {
///     let mut socket = machine.udp.bind(0)?;
///     socket.send_to(b"hello", "203.0.113.7:7".parse()?);
///     Ok(())
/// });
/// ```
pub trait Program: Send + Sync + 'static {
    /// The program's work in the run's world.
    type Work: RunStep<Output = fictionet::Result> + Audit + Send + Unpin + 'static;

    /// Starts the program on the machine in the network's region.
    fn run(&self, fcx: Cx, machine: Endpoints) -> Self::Work;
}

impl<F, Fut> Program for F
where
    F: Fn(Cx, Endpoints) -> Fut + Send + Sync + 'static,
    Fut: Future<Output = fictionet::Result> + Send + 'static,
{
    type Work = fictionet::world::Map<
        fictionet::AsyncState,
        fictionet::RunProc,
        fictionet::Spawned<fictionet::Result>,
        (),
        fictionet::Result,
    >;

    fn run(&self, fcx: Cx, machine: Endpoints) -> Self::Work {
        let future = self(fcx.clone(), machine);
        fictionet::world::map(
            fictionet::Spawned::new(move |_| future).within(fcx.job_region()),
            (),
            |(), result| result.unwrap_or_else(|error| Err(error.into())),
        )
    }
}

/// Programs selected at run time share one boundary representation.
trait RunProgram: Send + Sync {
    fn run(&self, fcx: Cx, machine: Endpoints) -> RunPickStep<fictionet::Result>;
}

impl<T: Program> RunProgram for T {
    fn run(&self, fcx: Cx, machine: Endpoints) -> RunPickStep<fictionet::Result> {
        tls::BoxedStep::new(Program::run(self, fcx, machine))
    }
}

// ---------------------------------------------------------------------------
// Names and machines

/// Machines, their addresses, and the names hosts declare.
pub(super) struct World {
    /// Each declared name, with the addresses of the host that has it.
    pub(super) declared: BTreeMap<LowerName, Placed>,
    /// Counts the changes to `declared`: the revision of its zones.
    revision: u64,
    /// Machines in address order for aborting a detached peer.
    pub(super) machines: BTreeMap<IpAddr, Arc<Machine>>,
    pub(super) addresses: Allocator,
    pending: Vec<Publication>,
    publisher: Option<Waker>,
}

impl World {
    pub(super) fn new(pools: super::Pools) -> World {
        World {
            declared: BTreeMap::new(),
            revision: 0,
            machines: BTreeMap::new(),
            addresses: Allocator::new(pools),
            pending: Vec::new(),
            publisher: None,
        }
    }

    pub(super) fn free_auto(&mut self, subnet: &Subnet) -> Option<Ipv4Addr> {
        self.addresses.free_auto(subnet, &self.machines)
    }

    pub(super) fn free_auto6(&mut self, subnet: &Subnet6) -> Option<Ipv6Addr> {
        self.addresses.free_auto6(subnet, &self.machines)
    }

    /// Declares `names` for a host placed at `placed`. A name declared
    /// before now answers with these addresses. A name that is not a DNS
    /// name, or is the root, cannot be asked for and is left out.
    pub(super) fn declare(&mut self, names: &[String], placed: Placed) {
        for name in names {
            let Ok(name) = Name::from_ascii(format!("{name}.")) else {
                continue;
            };
            if !name.is_root() {
                self.declared.insert(LowerName::new(&name), placed);
            }
        }
        self.revision += 1;
    }

    /// Whether a declared name is at or below `name`.
    fn declares_below(&self, name: &LowerName) -> bool {
        // The names below a name follow it directly in canonical order.
        self.declared
            .range(name.clone()..)
            .next()
            .is_some_and(|(other, _)| name.zone_of(other))
    }

    /// Whether a declared name is at or below `name` and inside none of
    /// `zones`.
    fn declares_outside(&self, name: &LowerName, zones: &[LowerName]) -> bool {
        // The names below a name follow it directly in canonical order.
        self.declared
            .range(name.clone()..)
            .take_while(|(other, _)| name.zone_of(other))
            .any(|(other, _)| !zones.iter().any(|zone| zone.zone_of(other)))
    }

    /// What a zone of the declared names holds at `name`, with `apex_sets`
    /// at `apex` beside them.
    fn fact(&self, apex: &LowerName, apex_sets: &[RecordSet], name: &LowerName) -> Fact<Node> {
        let mut sets = BTreeMap::new();
        if name == apex {
            for set in apex_sets {
                sets.insert(set.record_type(), set.clone());
            }
        }
        if let Some(placed) = self.declared.get(name) {
            for set in placed.rrsets(&Name::from(name.clone()), HOST_TTL) {
                sets.insert(set.record_type(), set);
            }
        }
        if !sets.is_empty() {
            Fact::Present(Node::Data(sets))
        } else if self.declares_below(name) {
            Fact::Present(Node::Empty)
        } else {
            Fact::Absent
        }
    }

    /// A view of the declared names as a zone at `apex` with the SOA
    /// `soa` and the RRsets `apex_sets` at its apex, holding the facts an
    /// answer for `qname` reads: each name from `qname` up to the apex,
    /// the wildcard below each, and each name from an NS, MX, or SRV
    /// target in the zone up to the apex, for the additional section.
    pub(super) fn view(
        &self,
        apex: LowerName,
        soa: RecordSet,
        apex_sets: &[RecordSet],
        qname: &LowerName,
    ) -> Facts {
        let mut facts = BTreeMap::new();
        let mut name = qname.clone();
        loop {
            facts.insert(name.clone(), self.fact(&apex, apex_sets, &name));
            if let Ok(wildcard) = name.prepend_label("*") {
                let wildcard = LowerName::new(&wildcard);
                let fact = self.fact(&apex, apex_sets, &wildcard);
                facts.insert(wildcard, fact);
            }
            if name == apex {
                break;
            }
            name = name.base_name();
        }
        let wanted: Vec<LowerName> = facts
            .values()
            .filter_map(|fact| match fact {
                Fact::Present(Node::Data(sets)) => Some(sets.values()),
                _ => None,
            })
            .flatten()
            .flat_map(additional_targets)
            .filter(|target| apex.zone_of(target))
            .collect();
        for mut name in wanted {
            while !facts.contains_key(&name) {
                facts.insert(name.clone(), self.fact(&apex, apex_sets, &name));
                if name == apex {
                    break;
                }
                name = name.base_name();
            }
        }
        Facts {
            apex,
            soa,
            revision: Revision(self.revision),
            facts,
        }
    }
}

/// The names the network's hosts declare with [`Host::dns_name`], or that
/// hosts placed with [`NetHandle::add_host`] declare, as zone data for a
/// resolver's local zones.
///
/// It is one static local zone per top-level domain those names use:
/// each holds the declared names under it, and denies the rest. In it
/// each declared name has its host's A and AAAA records, a name with
/// declared names below it is an empty non-terminal, and every other name
/// under that top-level domain does not exist. A name inside one of the
/// resolver's other local zones, such as `home.arpa`, is in a zone at that
/// zone's apex instead ([`Declared::over`]). Each zone has the SOA and NS
/// records of [`EmptyApex::rfc6303`]. Under a top-level domain no
/// declared name uses, it knows nothing, so a resolver goes on to its
/// other zones and to iteration. The zones grow as hosts are placed.
///
/// A static zone denies every undeclared name under its top-level domain.
/// A world whose resolver also iterates to real servers, and whose hosts
/// declare names under real top-level domains, passes
/// [`Declared::transparent`] instead, so the declared names answer and the
/// rest are asked of the internet. [`Net::gateway`] hands it to the code
/// that builds the gateway.
#[derive(Clone)]
pub struct Declared {
    world: Arc<Mutex<World>>,
    root: LowerName,
    /// The apexes of the resolver's other local zones, which
    /// [`over`](Declared::over) makes give way to the declared names.
    zones: Arc<[LowerName]>,
    /// Whether each zone has the SOA and NS records of
    /// [`EmptyApex::rfc6303`] at its apex. The zones of [`Declared::transparent`] have
    /// none.
    apex_records: bool,
}

impl Declared {
    pub(super) fn new(world: Arc<Mutex<World>>) -> Declared {
        Declared {
            world,
            root: LowerName::new(&Name::root()),
            zones: Arc::new([]),
            apex_records: true,
        }
    }

    /// The declared names in an implicit transparent zone, as a resolver
    /// serves local data that no local zone contains, with no SOA
    /// or NS records of its own. A declared name answers with its host's
    /// addresses, and NODATA for other types. Every other name, a
    /// top-level domain's apex and a name above a declared name among
    /// them, is unknown, so a resolver asks its next local zone or
    /// iterates for it.
    pub fn transparent(&self) -> Transparent<Declared> {
        Transparent(Declared {
            apex_records: false,
            ..self.clone()
        })
    }

    /// `config` with the declared names served before anything else: these
    /// zones are added as a local zone whose answers keep AA, and each of
    /// `config`'s local zones with a declared name at or below its apex
    /// gives way to them. The declared names then answer inside a zone at
    /// that apex, with the apex records of [`EmptyApex::rfc6303`]. So a
    /// world that declares `dc01.corp.test` or `nas.home.arpa` gets its
    /// address, where a default `test` zone (RFC 6761 §6.2) or `home.arpa`
    /// zone (RFC 8375) would deny it, and the other names in that zone
    /// still do not exist.
    pub fn over(&self, mut config: Config) -> Config {
        let declared = Declared {
            zones: config
                .local
                .iter()
                .map(|zone| zone.data.apex().clone())
                .filter(|apex| !apex.is_root())
                .collect(),
            ..self.clone()
        };
        config.local = config
            .local
            .into_iter()
            .map(|zone| {
                if zone.data.apex().is_root() {
                    zone
                } else {
                    LocalZone {
                        data: Arc::new(GivesWay {
                            zone: zone.data,
                            declared: declared.clone(),
                        }),
                        ..zone
                    }
                }
            })
            .collect();
        config.local(LocalZone::new(Arc::new(declared)))
    }

    /// Whether a declared name is at or below `apex`.
    fn declares_below(&self, apex: &LowerName) -> bool {
        self.world.lock().declares_below(apex)
    }
}

impl ZoneData for Declared {
    /// The root: the zones cover every top-level domain a declared name
    /// will ever use. Each view's apex is the deepest of the local zones
    /// that gave way above its question's name, or else the name's
    /// top-level domain.
    fn apex(&self) -> &LowerName {
        &self.root
    }

    fn view(&self, question: &Query) -> Arc<dyn View + Send + Sync> {
        let qname = LowerName::new(question.name());
        if qname.is_root() {
            return Arc::new(Facts::unknown(self.root.clone()));
        }
        let world = self.world.lock();
        let zone = self
            .zones
            .iter()
            .filter(|zone| zone.zone_of(&qname) && world.declares_below(zone))
            .max_by_key(|zone| label_count(zone))
            .cloned();
        let apex = match zone {
            Some(zone) => zone,
            None => {
                // A declared name inside another local zone is in that
                // zone, so only the others make a zone of their top-level
                // domain.
                let tld = LowerName::new(&qname.trim_to(1));
                if !world.declares_outside(&tld, &self.zones) {
                    return Arc::new(Facts::unknown(tld));
                }
                tld
            }
        };
        let (soa, ns) = EmptyApex::rfc6303().records(&Name::from(apex.clone()));
        let apex_sets = if self.apex_records {
            vec![soa.clone(), ns]
        } else {
            Vec::new()
        };
        Arc::new(world.view(apex, soa, &apex_sets, &qname))
    }
}

/// A local zone that gives way to the declared zones when a declared name
/// uses its apex: its views then know nothing, so the resolver asks the
/// next local zone, the declared ones.
struct GivesWay {
    zone: Arc<dyn ZoneData>,
    declared: Declared,
}

impl ZoneData for GivesWay {
    fn apex(&self) -> &LowerName {
        self.zone.apex()
    }

    fn view(&self, question: &Query) -> Arc<dyn View + Send + Sync> {
        if self.declared.declares_below(self.zone.apex()) {
            return Arc::new(Facts::unknown(self.zone.apex().clone()));
        }
        self.zone.view(question)
    }
}

/// The facts of a zone of the declared names that one question reads, at
/// one revision. Every other name is unknown.
pub(super) struct Facts {
    apex: LowerName,
    soa: RecordSet,
    revision: Revision,
    facts: BTreeMap<LowerName, Fact<Node>>,
}

impl Facts {
    /// A view of the zone at `apex` that knows nothing.
    pub(super) fn unknown(apex: LowerName) -> Facts {
        Facts {
            soa: EmptyApex::rfc6303().records(&Name::from(apex.clone())).0,
            apex,
            revision: Revision(0),
            facts: BTreeMap::new(),
        }
    }
}

impl View for Facts {
    fn apex(&self) -> &LowerName {
        &self.apex
    }

    fn revision(&self) -> Revision {
        self.revision
    }

    fn soa(&self) -> &RecordSet {
        &self.soa
    }

    fn node(&self, name: &LowerName) -> Fact<&Node> {
        match self.facts.get(name) {
            Some(Fact::Present(node)) => Fact::Present(node),
            Some(Fact::Absent) => Fact::Absent,
            Some(Fact::Unknown) | None => Fact::Unknown,
        }
    }

    /// Declared zones are unsigned.
    fn denial(&self, _name: &LowerName, _kind: Denied) -> Fact<Vec<RecordSet>> {
        Fact::Present(Vec::new())
    }
}

/// The capabilities needed to prepare and publish a host's routes and services.
pub(super) struct Installation<'a> {
    pub(super) fcx: &'a Cx,
    pub(super) subnet: Subnet,
    pub(super) subnet6: Option<Subnet6>,
    pub(super) wires: super::Wires,
    pub(super) lans: &'a BTreeMap<String, LanSeg>,
    pub(super) admission: Admission,
    pub(super) limits: Limits,
}

impl Installation<'_> {
    /// Gives `host` its addresses and machines, and adds its services.
    /// Fails if an address given with `at` cannot be served, it ends up
    /// with no address, or a service cannot be added.
    pub(super) fn place(&self, world: &mut World, host: Host) -> Result<Placed, String> {
        let automatic = (world.addresses.next_auto, world.addresses.next_auto6);
        let result = self.place_inner(world, host);
        if result.is_err() {
            (world.addresses.next_auto, world.addresses.next_auto6) = automatic;
        }
        result
    }

    /// Prepares `host` at every address, then commits it. A failure
    /// leaves no machine, route, port or task, but may have taken
    /// automatic addresses, which `place` gives back.
    fn place_inner(&self, world: &mut World, host: Host) -> Result<Placed, String> {
        if let Some(name) = &host.lan {
            return self.place_on_lan(world, name, &host);
        }
        for a in host
            .at
            .map(IpAddr::V4)
            .into_iter()
            .chain(host.at_v6.map(IpAddr::V6))
        {
            if let Some((name, _)) = self.lans.iter().find(|(_, l)| l.prefix.contains(a)) {
                return Err(format!(
                    "{a} is on LAN {name}: place the host there with Host::on"
                ));
            }
        }
        let wants_v4 = host.family != Family::V6;
        let subnet6 = self.subnet6.filter(|_| host.family != Family::V4);
        let mut placed = Placed::default();
        if wants_v4 {
            placed.v4 = match host.at {
                Some(a) if may_serve_v4(a, &self.subnet) => Some(a),
                Some(a) => return Err(format!("{a} is not an address a host can have here")),
                None => world.free_auto(&self.subnet),
            };
        }
        if let Some(subnet6) = subnet6 {
            placed.v6 = match host.at_v6 {
                Some(a) if may_serve_v6(a, &subnet6) => Some(a),
                Some(a) => return Err(format!("{a} is not an address a host can have here")),
                None => world.free_auto6(&subnet6),
            };
        }
        if placed == Placed::default() {
            return Err("no address is left for it".into());
        }
        let addrs = placed
            .v4
            .map(IpAddr::V4)
            .into_iter()
            .chain(placed.v6.map(IpAddr::V6));
        let prepared = addrs
            .map(|addr| {
                let machine = Machine::stage(self, addr, world.machines.get(&addr), &host);
                let ports = machine.machine.prepare(&host)?;
                Ok((machine, ports))
            })
            .collect::<Result<Vec<_>, String>>()?;
        for (machine, ports) in prepared {
            let route = graph::Role::Route(vec![host_prefix(machine.machine.addr)]);
            machine.commit(
                world,
                ports,
                &host.programs,
                (self.wires.net, self.wires.router, route, host.delay),
            );
        }
        Ok(placed)
    }

    /// Places `host` on the LAN `name`, at its `at` address of the LAN's
    /// family or the first free one from the LAN's second address up.
    fn place_on_lan(
        &self,
        world: &mut World,
        lan: &super::Lan,
        host: &Host,
    ) -> Result<Placed, String> {
        let name = &lan.name;
        let seg = self
            .lans
            .get(name)
            .filter(|seg| seg.prefix == lan.prefix)
            .ok_or_else(|| format!("LAN {name} is not configured in this network"))?;
        let v4 = seg.prefix.addr.is_ipv4();
        let given = if v4 {
            host.at.map(IpAddr::V4)
        } else {
            host.at_v6.map(IpAddr::V6)
        };
        let free = |a: IpAddr| a != seg.dns && !seg.members.contains(&a);
        let addr = match given {
            Some(a)
                if seg.prefix.contains(a)
                    && a != seg.prefix.addr
                    && free(a)
                    && !a.is_multicast() =>
            {
                a
            }
            Some(a) => return Err(format!("{a} is not a free address on LAN {name}")),
            None => (2..1u128 << 16)
                .map_while(|n| seg.prefix.nth(n))
                .filter(|a| seg.prefix.contains(*a))
                .find(|a| free(*a) && !world.machines.contains_key(a))
                .ok_or_else(|| format!("LAN {name} has no free address left"))?,
        };
        if !graph::Lan::takes(seg.prefix, addr) {
            return Err(format!("{addr} is not a member address of LAN {name}"));
        }
        let machine = Machine::stage(self, addr, world.machines.get(&addr), host);
        let ports = machine.machine.prepare(host)?;
        machine.commit(
            world,
            ports,
            &host.programs,
            (
                self.wires.net,
                seg.lan,
                graph::Role::Member(addr),
                host.delay,
            ),
        );
        Ok(match addr {
            IpAddr::V4(a) => Placed {
                v4: Some(a),
                v6: None,
            },
            IpAddr::V6(a) => Placed {
                v4: None,
                v6: Some(a),
            },
        })
    }

    /// Makes a gateway machine with its services, then publishes it in
    /// the fabric. Its address and routing come from the gateway.
    pub(super) fn gateway(
        &self,
        addr: IpAddr,
        host: &Host,
        join: graph::ElementId,
        role: graph::Role,
    ) -> Result<tcp::Endpoint, String> {
        let prepared = Machine::stage(self, addr, None, host);
        let ports = prepared.machine.prepare(host)?;
        prepared.machine.add(ports);
        self.fcx
            .run
            .lend
            .borrow(|env| {
                prepared
                    .machine
                    .attach(env, (self.wires.net, join, role, host.delay));
            })
            .expect("a gateway starts in the run's task");
        prepared.machine.run(&host.programs);
        Ok(prepared.machine.tcp.clone())
    }
}

// ---------------------------------------------------------------------------
// Machines

/// Read-only host routing queries and transport cleanup for attachments.
///
/// It reaches the world weakly. The world's machines hold the hooks this
/// lives in, through their transports' callbacks, so a strong reference
/// would make a cycle that keeps the whole world, and every byte charged
/// in it, alive after the run ends. The network's own task keeps the world
/// while it runs; once it is gone there are no machines to ask about.
#[derive(Clone)]
pub(super) struct Machines {
    world: Weak<Mutex<World>>,
}

impl Machines {
    pub(super) fn new(world: &Arc<Mutex<World>>) -> Self {
        Self {
            world: Arc::downgrade(world),
        }
    }

    pub(super) fn contains(&self, addr: IpAddr) -> bool {
        self.world
            .upgrade()
            .is_some_and(|world| world.lock().machines.contains_key(&addr))
    }

    /// The machines' addresses now.
    pub(super) fn addresses(&self) -> HashSet<IpAddr> {
        self.world
            .upgrade()
            .map(|world| world.lock().machines.keys().copied().collect())
            .unwrap_or_default()
    }

    pub(super) fn abort_peers(&self, which: &dyn Fn(IpAddr) -> bool) {
        let Some(world) = self.world.upgrade() else {
            return;
        };
        let machines: Vec<_> = world.lock().machines.values().cloned().collect();
        for machine in machines {
            machine.tcp.abort_peers(which);
        }
    }
}

/// Peer admission and sandbox identity shared by ordinary services and DNS.
#[derive(Clone)]
pub(super) struct Admission {
    pub(super) peers: Arc<Peers>,
    pub(super) hooks: Arc<Hooks>,
}

/// Open connections by peer address, for
/// [`Limits::connections_per_peer`].
pub(super) struct Peers {
    open: Mutex<HashMap<IpAddr, usize>>,
    max: usize,
}

impl Peers {
    pub(super) fn new(max: usize) -> Arc<Peers> {
        Arc::new(Peers {
            open: Mutex::default(),
            max,
        })
    }

    /// How many peer addresses have connections open.
    #[cfg(test)]
    pub(super) fn peers(&self) -> usize {
        self.open.lock().len()
    }

    /// Counts `conn` against its peer until it is gone, or resets it if
    /// its peer already has as many open as it may.
    fn admit(self: &Arc<Self>, conn: tcp::TcpConnection) -> Option<tcp::TcpConnection> {
        self.admit_transport(conn.peer_addr().ip(), &conn.gone_watch())
            .then_some(conn)
    }

    fn admit_transport(self: &Arc<Self>, peer: IpAddr, socket: &dyn Retirement) -> bool {
        let Some(guard) = self.enter(peer) else {
            socket.reset();
            return false;
        };
        socket.hold_until_gone(Box::new(guard));
        true
    }

    /// Counts one more connection for `peer`, unless it has `max` counted.
    /// The map holds exactly the peers with connections counted: a refusal
    /// adds no entry.
    pub(super) fn enter(self: &Arc<Self>, peer: IpAddr) -> Option<PeerGuard> {
        let mut map = self.open.lock();
        let n = map.get(&peer).copied().unwrap_or(0);
        if n >= self.max {
            return None;
        }
        map.insert(peer, n + 1);
        Some(PeerGuard {
            peers: self.clone(),
            peer,
        })
    }
}

pub(super) struct PeerGuard {
    peers: Arc<Peers>,
    peer: IpAddr,
}

impl Drop for PeerGuard {
    fn drop(&mut self) {
        let mut map = self.peers.open.lock();
        if let Some(n) = map.get_mut(&self.peer) {
            *n -= 1;
            if *n == 0 {
                map.remove(&self.peer);
            }
        }
    }
}

/// A TLS name on a port, its certificate selection and application.
struct TlsName {
    config: CertificateFor,
    accept: Arc<Port>,
    alpn: Vec<Vec<u8>>,
}

impl TlsName {
    fn select(
        &self,
        fcx: &Cx,
    ) -> tls::Pick<tls::Selected, impl RunStep<Output = tls::Selected> + Audit + Send + use<>> {
        let alpn = self.alpn.clone();
        (self.config)(fcx).map(move |certificate| tls::Selected { certificate, alpn })
    }
}

/// What one TCP port of a machine serves.
#[derive(Default)]
struct BoundPort {
    listener: Mutex<Option<tcp::Listener>>,
    plain: RwLock<Option<Arc<Port>>>,
    /// TLS by SNI; the empty name is "any name".
    tls: RwLock<TlsNames>,
}

/// TLS names and the first installed handler offered subsequent services.
#[derive(Default)]
struct TlsNames {
    by_name: HashMap<String, Arc<TlsName>>,
    first: Option<Arc<Port>>,
    factory: Option<fictionet::run::TlsFactory>,
}

fn tls_names(sni: &Sni, names: &[String], port: u16) -> Result<Vec<String>, String> {
    match sni {
        Sni::Any => Ok(vec![String::new()]),
        Sni::Name(n) => Ok(vec![n.clone()]),
        Sni::Names if names.is_empty() => Err(format!(
            "TLS on port {port} is for the host's names, and it has none"
        )),
        Sni::Names => Ok(names.to_vec()),
    }
}

/// One TCP port as this preparation leaves it: the installed or new port,
/// the listener staged for a new one, and the handlers and names reserved.
struct PortPlan {
    port: Arc<BoundPort>,
    listener: Option<tcp::Listener>,
    plain: Option<Arc<Port>>,
    first_tls: Option<Arc<Port>>,
    names: HashSet<String>,
}

/// One service with its socket and sharing decision ready to commit.
enum PreparedPort {
    Udp {
        socket: udp::Socket,
        server: Arc<DatagramPort>,
        share: Option<PreparedShare>,
    },
    /// Another host's names on a UDP port this address already serves.
    UdpShare(PreparedShare),
    Tcp {
        number: u16,
        port: Arc<BoundPort>,
        listener: Option<tcp::Listener>,
        service: PreparedTcp,
        share: Option<PreparedShare>,
    },
}

enum PreparedTcp {
    Plain(Arc<Port>),
    Tls {
        accept: Arc<Port>,
        entries: Vec<(String, Arc<TlsName>)>,
    },
}

/// A new machine has no published route or running tasks until commit.
struct PreparedMachine {
    machine: Arc<Machine>,
    fresh: bool,
}

type Route = (
    graph::FabricId,
    graph::ElementId,
    graph::Role,
    Option<Duration>,
);

impl PreparedMachine {
    /// Reserves the machine and its services now. Publishing the route and
    /// starting its programs waits for the publisher's environment.
    fn commit(
        self,
        world: &mut World,
        ports: Vec<PreparedPort>,
        programs: &[Arc<dyn RunProgram>],
        route: Route,
    ) {
        if self.fresh {
            world
                .machines
                .insert(self.machine.addr, self.machine.clone());
        }
        self.machine.add(ports);
        world.pending.push(Publication {
            machine: self.machine,
            route: self.fresh.then_some(route),
            programs: programs.to_vec(),
        });
        if let Some(waker) = world.publisher.take() {
            waker.wake();
        }
    }
}

struct Publication {
    machine: Arc<Machine>,
    route: Option<Route>,
    programs: Vec<Arc<dyn RunProgram>>,
}

/// Applies host declarations after the code that declared them releases
/// its environment, including declarations made by a DNS zone provider.
pub(super) struct Publish(pub(super) Arc<Mutex<World>>);

impl fictionet::world::Step<fictionet::AsyncState, fictionet::RunProc> for Publish {
    type Output = fictionet::Result;

    fn step(
        &mut self,
        env: &mut fictionet::world::Env<'_, fictionet::AsyncState, fictionet::RunProc>,
    ) -> Poll<Self::Output> {
        let pending = {
            let mut world = self.0.lock();
            world.publisher = Some(env.task_waker());
            std::mem::take(&mut world.pending)
        };
        for publication in pending {
            let fcx = &publication.machine.fcx;
            if let Some(route) = publication.route {
                publication.machine.attach(env, route);
            }
            for program in publication.programs {
                let machine = publication.machine.endpoints();
                fcx.spawn_step_in(env, program.run(fcx.clone(), machine));
            }
        }
        Poll::Pending
    }
}

/// One address with its services.
pub(super) struct Machine {
    fcx: Cx,
    handle: fictionet::fabric::MachineHandle,
    addr: IpAddr,
    tcp: tcp::Endpoint,
    udp: udp::Endpoint,
    ports: Mutex<HashMap<u16, Arc<BoundPort>>>,
    /// The server of each UDP port a host serves here, which later hosts
    /// share the port through.
    udp_ports: Mutex<HashMap<u16, Arc<DatagramPort>>>,
    admission: Admission,
    limits: Limits,
}

impl Machine {
    /// Whether a TCP service has been committed on this machine.
    pub(super) fn tcp_served(&self, port: u16) -> bool {
        self.ports.lock().contains_key(&port)
    }

    /// Whether a socket is open on UDP port `port`.
    pub(super) fn udp_bound(&self, port: u16) -> bool {
        self.udp.is_bound(port)
    }

    /// Builds a machine without publishing its route or starting its tasks.
    fn stage(
        installation: &Installation<'_>,
        addr: IpAddr,
        existing: Option<&Arc<Machine>>,
        host: &Host,
    ) -> PreparedMachine {
        if let Some(machine) = existing {
            return PreparedMachine {
                machine: machine.clone(),
                fresh: false,
            };
        }
        let fcx = installation.fcx.clone();
        let handle = fictionet::fabric::MachineHandle::new(&fcx, addr);
        handle.configure_ip(&fcx, host.icmp_options.clone(), &host.ip_factory);
        let tcp = tcp::Endpoint::staged(&fcx, handle.clone(), host.tcp_options, &host.tcp_factory);
        let udp = udp::Endpoint::staged(&fcx, handle.clone());
        let hooks = installation.admission.hooks.clone();
        tcp.limit_isolated_peers(move |addr| hooks.by_addr.lock().contains_key(&addr));
        if installation.admission.hooks.refused_observe.is_some() {
            for protocol in [6, 17] {
                let hooks = installation.admission.hooks.clone();
                let fcx = fcx.clone();
                let observe = Arc::new(move |peer: SocketAddr, local: SocketAddr| {
                    if let Some(observe) = &hooks.refused_observe {
                        let conn = ConnInfo {
                            local: Some(local),
                            peer: Some(peer),
                            sandbox: hooks.sandbox_of(peer.ip()),
                            transport: if protocol == 17 {
                                Transport::Udp
                            } else {
                                Transport::Tcp
                            },
                            ..Default::default()
                        };
                        observe(&super::RefusedPacket {
                            at: fcx.now(),
                            conn,
                            from: peer.ip(),
                            to: local.ip(),
                            protocol,
                            reason: super::Refusal::ClosedPort,
                        });
                    }
                });
                if protocol == 6 {
                    tcp.on_refused(observe);
                } else {
                    udp.on_refused(observe);
                }
            }
        }
        udp.icmp_options(host.icmp_options.clone());
        udp.settings(host.udp_settings);
        let machine = Arc::new(Machine {
            fcx: fcx.clone(),
            handle,
            addr,
            tcp,
            udp,
            ports: Mutex::new(HashMap::new()),
            udp_ports: Mutex::new(HashMap::new()),
            admission: installation.admission.clone(),
            limits: installation.limits,
        });
        PreparedMachine {
            machine,
            fresh: true,
        }
    }

    fn attach(
        &self,
        env: &mut fictionet::world::Env<'_, fictionet::AsyncState, fictionet::RunProc>,
        route: Route,
    ) {
        let (fabric, join, role, delay) = route;
        let machine = self.handle.install_in(env, fabric);
        let through = delay.map(|by| fictionet::stdlib::network::Shaper::delay(by).into());
        fictionet::fabric::attach_in(env, fabric, machine, join, role, through);
    }

    /// Checks services against installed ports and earlier preparations.
    fn prepare(&self, host: &Host) -> Result<Vec<PreparedPort>, String> {
        let addr = self.addr;
        let mut ports = HashMap::<u16, PortPlan>::new();
        let mut udp_ports = HashMap::<u16, Arc<DatagramPort>>::new();
        let mut prepared = Vec::new();
        for (number, spec) in &host.ports {
            let local = SocketAddr::new(addr, *number);
            if let PortSpec::Udp(server) = spec {
                // Port zero asks for a port of its own, which no host shares.
                let front = (*number != 0)
                    .then(|| {
                        udp_ports
                            .get(number)
                            .cloned()
                            .or_else(|| self.udp_ports.lock().get(number).cloned())
                    })
                    .flatten();
                if let Some(front) = front {
                    let share =
                        front
                            .prepare_share(local, &host.names, server)
                            .ok_or_else(|| {
                                format!(
                                    "UDP port {number} at {addr} is already served by another host"
                                )
                            })?;
                    prepared.push(PreparedPort::UdpShare(share));
                    continue;
                }
                let socket = self
                    .udp
                    .bind(*number)
                    .map_err(|e| format!("UDP port {number} at {addr}: {e}"))?;
                let share = server.prepare_share(socket.local_addr(), &host.names, server);
                if *number != 0 {
                    udp_ports.insert(*number, server.clone());
                }
                prepared.push(PreparedPort::Udp {
                    socket,
                    server: server.clone(),
                    share,
                });
                continue;
            }
            let port = match ports.entry(*number) {
                Entry::Occupied(entry) => entry.into_mut(),
                Entry::Vacant(entry) => {
                    let existing = self.ports.lock().get(number).cloned();
                    let listener = if existing.is_none() {
                        let mut listener = self
                            .tcp
                            .listen(*number)
                            .map_err(|e| format!("TCP port {number} at {addr}: {e}"))?;
                        let opener = match spec {
                            PortSpec::Tcp(accept) | PortSpec::Tls { accept, .. } => accept,
                            PortSpec::Udp(_) => unreachable!(),
                        };
                        if let Some(backlog) = opener.backlog {
                            listener.backlog(backlog);
                        }
                        if let Some(answer) = opener.answer.as_ref().map(AnswerFor::make) {
                            listener.answer(answer);
                        }
                        Some(listener)
                    } else {
                        None
                    };
                    let port = existing.unwrap_or_default();
                    let plain = port.plain.read().unwrap_or_else(|e| e.into_inner()).clone();
                    let first_tls = port
                        .tls
                        .read()
                        .unwrap_or_else(|e| e.into_inner())
                        .first
                        .clone();
                    entry.insert(PortPlan {
                        port,
                        listener,
                        plain,
                        first_tls,
                        names: HashSet::new(),
                    })
                }
            };
            let tls = port.port.tls.read().unwrap_or_else(|e| e.into_inner());
            let accept = match spec {
                PortSpec::Tcp(accept) | PortSpec::Tls { accept, .. } => accept,
                PortSpec::Udp(_) => unreachable!(),
            };
            if let Some(front) = port.plain.as_ref().or(port.first_tls.as_ref())
                && !Arc::ptr_eq(front, accept)
                && (front
                    .answer
                    .as_ref()
                    .is_some_and(|answer| !answer.shareable())
                    || accept
                        .answer
                        .as_ref()
                        .is_some_and(|answer| !answer.shareable()))
            {
                return Err(format!(
                    "TCP port {number} at {addr} answers handshakes for one server, and cannot be shared"
                ));
            }
            let (service, share) = match spec {
                PortSpec::Udp(_) => unreachable!(),
                PortSpec::Tcp(accept) => {
                    if !port.names.is_empty() || !tls.by_name.is_empty() {
                        return Err(format!(
                            "TCP port {number} at {addr} serves TLS, and cannot serve without it too"
                        ));
                    }
                    let (served_by, share) = match &port.plain {
                        None => (
                            accept.clone(),
                            accept.prepare_share(local, &host.names, accept),
                        ),
                        Some(front) => {
                            let share = front.prepare_share(local, &host.names, accept)
                                .ok_or_else(|| format!(
                                    "TCP port {number} at {addr} is already served by another host"
                                ))?;
                            (front.clone(), Some(share))
                        }
                    };
                    port.plain = Some(served_by.clone());
                    (PreparedTcp::Plain(served_by), share)
                }
                PortSpec::Tls {
                    sni,
                    config,
                    accept,
                } => {
                    if port.plain.is_some() {
                        return Err(format!(
                            "TCP port {number} at {addr} serves without TLS, and cannot serve TLS too"
                        ));
                    }
                    let names = tls_names(sni, &host.names, *number)?;
                    if let Some(taken) = names
                        .iter()
                        .find(|n| port.names.contains(*n) || tls.by_name.contains_key(*n))
                    {
                        let name = if taken.is_empty() {
                            "any name"
                        } else {
                            taken.as_str()
                        };
                        return Err(format!("TLS port {number} at {addr} already serves {name}"));
                    }
                    let shared = port.first_tls.as_ref().and_then(|front| {
                        front
                            .prepare_share(local, &host.names, accept)
                            .map(|share| (front.clone(), Some(share)))
                    });
                    let (served_by, share) = shared.unwrap_or_else(|| {
                        (
                            accept.clone(),
                            accept.prepare_share(local, &host.names, accept),
                        )
                    });
                    port.first_tls.get_or_insert_with(|| served_by.clone());
                    let application = share
                        .as_ref()
                        .and_then(|share| share.tls_server.clone())
                        .unwrap_or_else(|| served_by.clone());
                    port.names.extend(names.iter().cloned());
                    let entries = names
                        .into_iter()
                        .map(|name| {
                            let entry = TlsName {
                                config: config.clone(),
                                accept: application.clone(),
                                alpn: application.alpn.clone(),
                            };
                            (name, Arc::new(entry))
                        })
                        .collect();
                    (
                        PreparedTcp::Tls {
                            accept: served_by,
                            entries,
                        },
                        share,
                    )
                }
            };
            prepared.push(PreparedPort::Tcp {
                number: *number,
                port: port.port.clone(),
                listener: port.listener.take(),
                service,
                share,
            });
        }
        Ok(prepared)
    }

    /// Installs the prepared services in declaration order without failure.
    fn add(self: &Arc<Self>, prepared: Vec<PreparedPort>) {
        for prepared in prepared {
            match prepared {
                PreparedPort::Udp {
                    socket,
                    server,
                    share,
                } => {
                    if let Some(share) = share {
                        share.commit();
                    }
                    let local = socket.local_addr();
                    self.udp_ports.lock().insert(local.port(), server.clone());
                    let info = ConnInfo {
                        local: Some(local),
                        transport: Transport::Udp,
                        ..ConnInfo::default()
                    };
                    let serving = server.server.serve(&self.fcx, &info, socket);
                    let serving = fictionet::run::RegionWork::new(self.fcx.job_region(), serving);
                    self.fcx.spawn_step(move |_| serving);
                }
                PreparedPort::UdpShare(share) => share.commit(),
                PreparedPort::Tcp {
                    number,
                    port,
                    listener,
                    service,
                    share,
                } => {
                    if let Some(share) = share {
                        share.commit();
                    }
                    match service {
                        PreparedTcp::Plain(accept) => {
                            *port.plain.write().unwrap_or_else(|e| e.into_inner()) = Some(accept);
                        }
                        PreparedTcp::Tls { accept, entries } => {
                            let mut tls = port.tls.write().unwrap_or_else(|e| e.into_inner());
                            tls.factory
                                .get_or_insert_with(|| accept.tls_factory.clone());
                            tls.first.get_or_insert(accept);
                            tls.by_name.extend(entries);
                        }
                    }
                    if let Some(mut listener) = listener {
                        self.ports.lock().insert(number, port.clone());
                        let names = Arc::downgrade(&port);
                        let admission = self.admission.clone();
                        let peer_admission = admission.clone();
                        let fcx = self.fcx.clone();
                        let budgets = self.fcx.clone();
                        let limits = self.limits;
                        listener.attach(tcp::Application {
                            region: fcx.job_region(),
                            budget: Arc::new(move |opening, socket| {
                                if !peer_admission
                                    .peers
                                    .admit_transport(opening.remote.ip(), socket)
                                {
                                    return budgets.budget(0);
                                }
                                let hooks = &peer_admission.hooks;
                                let sandbox = hooks.sandbox_at(opening.remote.ip());
                                hooks
                                    .budget(sandbox.id)
                                    .unwrap_or_else(|| budgets.unlimited_budget())
                            }),
                            make: Arc::new(move |transport, socket, budget| {
                                let socket: Arc<dyn Retirement> = Arc::new(socket);
                                let hooks = &admission.hooks;
                                let mut info = ConnInfo::new(
                                    hooks.next_conn(),
                                    transport.local,
                                    transport.remote,
                                )
                                .from_sandbox(Some(hooks.sandbox_at(transport.remote.ip())));
                                let fictionet::stdlib::network::transport::TcpOrigin::Accepted(
                                    handshake,
                                ) = transport.origin;
                                info.handshake = Some(handshake);
                                let opening = Opening {
                                    info,
                                    socket,
                                    budget: Some(budget.clone()),
                                    limits,
                                };
                                let port = names.upgrade()?;
                                let application = if port
                                    .tls
                                    .read()
                                    .unwrap_or_else(|e| e.into_inner())
                                    .by_name
                                    .is_empty()
                                {
                                    let accept = port
                                        .plain
                                        .read()
                                        .unwrap_or_else(|e| e.into_inner())
                                        .clone();
                                    let accept = accept?;
                                    application(&fcx, opening, accept)?
                                } else {
                                    secure(&fcx, opening, port, admission.hooks.clone())
                                };
                                Some(RunBoxed::new(stack::Session::new(
                                    application,
                                    StreamLimits {
                                        idle: None,
                                        write_timeout: Some(limits.write_timeout),
                                    },
                                    fcx.now(),
                                )))
                            }),
                        });
                        *port.listener.lock() = Some(listener);
                    }
                }
            }
        }
    }

    fn endpoints(&self) -> Endpoints {
        Endpoints {
            addr: self.addr,
            tcp: self.tcp.clone(),
            udp: self.udp.clone(),
            admission: self.admission.clone(),
            limits: self.limits,
        }
    }

    /// Starts each program on this machine, with its endpoints.
    fn run(&self, programs: &[Arc<dyn RunProgram>]) {
        for program in programs {
            let program = program.clone();
            let machine = self.endpoints();
            // The program is called in its own task, not inside this call,
            // which runs under the network's lock, so it may use the
            // network's handle from its first line.
            self.fcx.spawn_step(move |fcx| program.run(fcx, machine));
        }
    }
}

/// The route to one address: `/32` or `/128`.
pub(super) fn host_prefix(addr: IpAddr) -> Prefix {
    Prefix {
        addr,
        len: if addr.is_ipv4() { 32 } else { 128 },
    }
}

fn application(fcx: &Cx, opening: Opening, accept: Arc<Port>) -> Option<RunBoxed> {
    match accept.application.stack(fcx, &opening) {
        PortStack::Stack(stack) => Some(stack),
        PortStack::Refused => {
            opening.socket.reset();
            None
        }
        PortStack::UseConnection => {
            let fcx = fcx.clone();
            Some(RunBoxed::new(fictionet::run::tunnel_step(move |conn| {
                accept
                    .application
                    .serve_connection(fcx, opening.arrive(conn))
            })))
        }
    }
}

/// Builds TLS and its selected application directly on the transport child.
fn secure(fcx: &Cx, opening: Opening, port: Arc<BoundPort>, hooks: Arc<Hooks>) -> RunBoxed {
    let Opening {
        info,
        socket,
        budget,
        limits,
        ..
    } = opening;
    let accepted = fcx.now();
    // The name the client asked for, as the port knows its names.
    let requested: Arc<Mutex<Option<Arc<str>>>> = Arc::default();
    let select = {
        let (names, requested, fcx) = (port.clone(), requested.clone(), fcx.clone());
        move |server_name: Option<&str>| {
            let sni =
                server_name.map(|n| Arc::<str>::from(n.trim_end_matches('.').to_ascii_lowercase()));
            let name = {
                let tls = names.tls.read().unwrap_or_else(|e| e.into_inner());
                sni.as_deref()
                    .and_then(|n| tls.by_name.get(n))
                    .or_else(|| tls.by_name.get(""))
                    .cloned()
            };
            *requested.lock() = sni;
            match name {
                Some(name) => name.select(&fcx).map(Some).boxed(),
                None => tls::Pick::Now(None),
            }
        }
    };
    let handshook = Arc::new(std::sync::atomic::AtomicBool::new(false));
    let serve = {
        let (fcx, info, budget) = (fcx.clone(), info.clone(), budget.clone());
        let handshook = handshook.clone();
        let names = port.clone();
        let tls_observe = hooks.tls_observe.clone();
        move |state: tls::Handshake<'_>| -> Option<RunBoxed> {
            handshook.store(true, std::sync::atomic::Ordering::Relaxed);
            let tls::Handshake::Established { server_name, alpn } = state else {
                unreachable!("Secure constructs applications only after negotiation")
            };
            let server_name = server_name.map(normalize);
            let info = info.over_tls(server_name.as_deref(), alpn);
            if let Some(observe) = &tls_observe {
                observe(&super::TlsObservation {
                    at: fcx.now(),
                    conn: info.clone(),
                    result: Ok(()),
                });
            }
            let opening = Opening {
                info,
                socket,
                budget,
                limits,
            };
            // Application routing follows the replacement's negotiated name.
            let name = {
                let tls = names.tls.read().unwrap_or_else(|e| e.into_inner());
                server_name
                    .as_deref()
                    .and_then(|name| tls.by_name.get(name))
                    .or_else(|| tls.by_name.get(""))
                    .cloned()
            };
            let name = name?;
            application(&fcx, opening, name.accept.clone())
        }
    };
    let factory = port
        .tls
        .read()
        .unwrap_or_else(|e| e.into_inner())
        .factory
        .clone()
        .expect("TLS listener has a factory");
    let budget = budget.unwrap_or_else(|| fcx.unlimited_budget());
    let secure = factory.build(
        fictionet::run::TlsOpening {
            context: fcx.clone(),
            info: info.clone(),
            budget: budget.clone(),
            deadline: accepted + limits.handshake,
            select: Arc::new(select),
        },
        serve,
    );
    RunBoxed::new(ObservedTls {
        stack: secure,
        factory,
        fcx: fcx.clone(),
        info,
        requested,
        handshook,
        observe: hooks.tls_observe.clone(),
        reported: false,
    })
}

/// Keeps failed handshakes observable even when their child is cancelled.
#[derive(Audit)]
struct ObservedTls {
    stack: RunBoxed,
    #[audit(skip)]
    factory: fictionet::run::TlsFactory,
    fcx: Cx,
    #[audit(skip)]
    info: ConnInfo,
    requested: Arc<Mutex<Option<Arc<str>>>>,
    handshook: Arc<std::sync::atomic::AtomicBool>,
    #[audit(skip)]
    observe: Option<super::OnTls>,
    reported: bool,
}

impl ObservedTls {
    fn failed(&mut self, error: HandshakeError) {
        if self.reported || self.handshook.load(std::sync::atomic::Ordering::Relaxed) {
            return;
        }
        self.reported = true;
        if let Some(observe) = &self.observe {
            let mut info = self.info.clone();
            info.tls = true;
            info.sni = self.requested.lock().clone();
            observe(&super::TlsObservation {
                at: self.fcx.now(),
                conn: info,
                result: Err(error),
            });
        }
    }

    fn result<T>(&mut self, result: Result<T, stack::BoxError>) -> Result<T, stack::BoxError> {
        result.map_err(|error| {
            let message = error.to_string();
            let error = self.factory.handshake_error(error);
            self.failed(error);
            std::io::Error::other(message).into()
        })
    }
}

impl Drop for ObservedTls {
    fn drop(&mut self) {
        self.failed(if self.fcx.is_cancelled() {
            HandshakeError::Cancelled
        } else {
            HandshakeError::Closed
        });
    }
}

impl Layer for ObservedTls {
    type Lower = ByteStream;
    type Upper = Top;
    type Report = <RunBoxed as Layer>::Report;
    type Timer = <RunBoxed as Layer>::Timer;
    type Work = <RunBoxed as Layer>::Work;
    type Done = <RunBoxed as Layer>::Done;
    type Error = stack::BoxError;
    fn report_bytes(report: &Self::Report) -> Option<usize> {
        <RunBoxed as Layer>::report_bytes(report)
    }
    fn depth(&self) -> usize {
        1 + self.stack.depth()
    }
    fn is_terminal(&self) -> bool {
        self.stack.is_terminal()
    }
    fn on_event(
        &mut self,
        env: &mut fictionet::stdlib::layer::Env<'_, Self::Report>,
        event: fictionet::stdlib::layer::StreamEvent,
    ) -> Result<fictionet::stdlib::layer::Admit<fictionet::stdlib::layer::StreamEvent>, Self::Error>
    {
        let reset = matches!(event, fictionet::stdlib::layer::StreamEvent::Reset);
        let result = env.part(|env| self.stack.on_event(env, event));
        let result = self.result(result);
        if reset {
            self.failed(HandshakeError::Conn(ConnError::Reset));
        }
        result
    }
    fn on_command(
        &mut self,
        _: &mut fictionet::stdlib::layer::Env<'_, Self::Report>,
        command: std::convert::Infallible,
    ) -> Result<fictionet::stdlib::layer::Admit<std::convert::Infallible>, Self::Error> {
        match command {}
    }
    fn on_timer(
        &mut self,
        env: &mut fictionet::stdlib::layer::Env<'_, Self::Report>,
        timer: Self::Timer,
    ) -> Result<(), Self::Error> {
        let result = env.part(|env| self.stack.on_timer(env, timer));
        self.result(result)
    }
    fn on_done(
        &mut self,
        env: &mut fictionet::stdlib::layer::Env<'_, Self::Report>,
        done: Self::Done,
    ) -> Result<(), Self::Error> {
        let result = env.part(|env| self.stack.on_done(env, done));
        self.result(result)
    }
    fn advance(
        &mut self,
        env: &mut fictionet::stdlib::layer::Env<'_, Self::Report>,
    ) -> Result<bool, Self::Error> {
        let result = env.part(|env| self.stack.advance(env));
        self.result(result)
    }
    fn take_command(
        &mut self,
        env: &mut fictionet::stdlib::layer::Env<'_, Self::Report>,
    ) -> Option<fictionet::stdlib::layer::StreamCommand> {
        env.part(|env| self.stack.take_command(env))
    }
    fn take_event(&mut self, _: &mut Env<'_, Self::Report, Self::Timer>) -> Option<std::convert::Infallible> {
        None
    }
    fn take_work(&mut self, env: &mut Env<'_, Self::Report, Self::Timer>) -> Option<Self::Work> {
        env.part(|env| self.stack.take_work(env))
    }
    fn cancel(&mut self, env: &mut Env<'_, Self::Report, Self::Timer>) {
        env.part(|env| self.stack.cancel(env))
    }
}

#[cfg(test)]
mod tests {
    use super::super::{Net, TEST_POOLS};
    use super::*;
    use fictionet::stdlib::network::Connection;
    use std::sync::atomic::AtomicUsize;

    struct ApplicationReport {
        number: usize,
        delivered: bool,
        lost: Arc<AtomicUsize>,
    }

    impl Drop for ApplicationReport {
        fn drop(&mut self) {
            if !self.delivered {
                self.lost.fetch_add(1, std::sync::atomic::Ordering::Relaxed);
            }
        }
    }

    #[derive(fictionet_buf::Audit, Clone, Default)]
    struct ReportState {
        interested: Arc<std::sync::atomic::AtomicBool>,
        built: Arc<AtomicUsize>,
        lost: Arc<AtomicUsize>,
        delivered: Arc<Mutex<Vec<usize>>>,
    }

    impl Observe<ApplicationReport> for ReportState {
        fn observe(&mut self, mut event: ApplicationReport) {
            event.delivered = true;
            self.delivered.lock().push(event.number);
        }
    }

    impl ReportState {
        fn assert_delivered(&self) {
            use std::sync::atomic::Ordering;
            assert!(
                self.interested.load(Ordering::Relaxed),
                "host stack disabled the application's reports"
            );
            assert_eq!(self.built.load(Ordering::Relaxed), 1);
            assert_eq!(*self.delivered.lock(), [1]);
            assert_eq!(
                self.lost.load(Ordering::Relaxed),
                0,
                "connection adapter dropped the application's report without observing it"
            );
        }

        fn assert_discarded(&self) {
            use std::sync::atomic::Ordering;
            assert!(!self.interested.load(Ordering::Relaxed));
            assert_eq!(self.built.load(Ordering::Relaxed), 0);
            assert_eq!(self.lost.load(Ordering::Relaxed), 0);
            assert!(self.delivered.lock().is_empty());
        }
    }

    #[derive(fictionet_buf::Audit)]
    struct Reporting<P: fictionet::stdlib::layer::Port> {
        reports: ReportState,
        done: bool,
        end: Option<CommandOf<P>>,
        port: std::marker::PhantomData<fn() -> P>,
    }

    impl<P: fictionet::stdlib::layer::Port> Reporting<P> {
        fn new(reports: ReportState, end: CommandOf<P>) -> Self {
            Self {
                reports,
                done: false,
                end: Some(end),
                port: std::marker::PhantomData,
            }
        }
    }

    impl<P: fictionet::stdlib::layer::Port> Layer for Reporting<P> {
        type Lower = P;
        type Upper = Top;
        type Report = ApplicationReport;
        type Timer = ();
        type Work = std::convert::Infallible;
        type Done = ();
        type Error = std::convert::Infallible;

        fn is_terminal(&self) -> bool {
            self.done
        }
        fn on_event(
            &mut self,
            env: &mut Env<'_, Self::Report>,
            _: EventOf<P>,
        ) -> Result<Admit<EventOf<P>>, Self::Error> {
            use std::sync::atomic::Ordering;
            self.reports
                .interested
                .store(env.observing(), Ordering::Relaxed);
            if env.observing() {
                let number = self.reports.built.fetch_add(1, Ordering::Relaxed) + 1;
                env.report(ApplicationReport {
                    number,
                    delivered: false,
                    lost: self.reports.lost.clone(),
                });
            }
            self.done = true;
            Ok(Admit::Taken)
        }
        fn on_command(
            &mut self,
            _: &mut Env<'_, Self::Report>,
            command: std::convert::Infallible,
        ) -> Result<Admit<std::convert::Infallible>, Self::Error> {
            match command {}
        }
        fn take_command(&mut self, _: &mut Env<'_, Self::Report>) -> Option<CommandOf<P>> {
            if self.done { self.end.take() } else { None }
        }
        fn take_event(&mut self, _: &mut Env<'_, Self::Report, Self::Timer>) -> Option<std::convert::Infallible> {
            None
        }
    }

    fn reporting_host(tls: bool, reports: &ReportState) -> Host {
        let made = reports.clone();
        let make = move |_: &ConnInfo| {
            Reporting::<ByteStream>::new(made.clone(), fictionet::stdlib::layer::StreamCommand::End)
        };
        let mut sink = reports.clone();
        let observe = move |report| sink.observe(report);
        if tls {
            Host::new("reports").tls_stack(
                7,
                "reports.test",
                |_| panic!("the application is already negotiated"),
                observe,
                make,
            )
        } else {
            Host::new("reports").tcp_stack(7, observe, make)
        }
    }

    fn report_opening() -> Opening {
        Opening {
            info: ConnInfo::default(),
            socket: Arc::new(Custom::default()),
            budget: None,
            limits: Limits::default(),
        }
    }

    fn report_port(host: &Host) -> &Port {
        match &host.ports[0].1 {
            PortSpec::Tcp(port) | PortSpec::Tls { accept: port, .. } => port,
            PortSpec::Udp(_) => panic!("stream port"),
        }
    }

    #[test]
    fn host_stack_preserves_application_report_interest() {
        fictionet::block_on(fictionet::lab(
            fictionet::Seed::from_u64(17),
            |cx| async move {
                for tls in [false, true] {
                    let reports = ReportState::default();
                    let host = reporting_host(tls, &reports);
                    let PortStack::Stack(layer) =
                        report_port(&host).application.stack(&cx, &report_opening())
                    else {
                        panic!("application stack")
                    };
                    let mut driver = fictionet::stdlib::layer::Driver::new(
                        layer,
                        cx.stream(fictionet::Label::Named("report")),
                        Budget::unlimited(),
                        cx.now(),
                    );
                    driver.keep_observations(0);
                    let _ = driver
                        .deliver(fictionet::stdlib::layer::StreamEvent::Ended)
                        .map_err(fictionet::Error::boxed)?;
                    reports.assert_delivered();
                }
                Ok(())
            },
        ))
        .unwrap();
    }

    struct EndedConnection;

    impl<S: 'static, P: 'static> Connection<S, P> for EndedConnection {
        fn poll_read(
            &mut self,
            _: &mut fictionet::world::Env<'_, S, P>,
            _: &mut [u8],
        ) -> std::task::Poll<Result<usize, ConnError>> {
            std::task::Poll::Ready(Ok(0))
        }
        fn poll_write(
            &mut self,
            _: &mut fictionet::world::Env<'_, S, P>,
            data: &[u8],
        ) -> std::task::Poll<Result<usize, ConnError>> {
            std::task::Poll::Ready(Ok(data.len()))
        }
        fn poll_shutdown(
            &mut self,
            _: &mut fictionet::world::Env<'_, S, P>,
        ) -> std::task::Poll<Result<(), ConnError>> {
            std::task::Poll::Ready(Ok(()))
        }
    }

    #[test]
    fn host_connection_preserves_application_reports() {
        fictionet::block_on(fictionet::lab(
            fictionet::Seed::from_u64(17),
            |cx| async move {
                for tls in [false, true] {
                    let reports = ReportState::default();
                    let host = reporting_host(tls, &reports);
                    cx.run(report_port(&host).application.serve_connection(
                        cx.clone(),
                        report_opening().arrive(Box::new(EndedConnection)),
                    ))
                    .await;
                    reports.assert_delivered();
                }
                Ok(())
            },
        ))
        .unwrap();
    }

    async fn run_datagram_report(cx: &Cx, server: &dyn DatagramServer) -> fictionet::Result {
        let (wire, peer_wire) = fictionet::pair();
        let endpoint = udp::endpoint(cx, wire, "192.0.2.1".parse().unwrap());
        let peer = udp::endpoint(cx, peer_wire, "192.0.2.2".parse().unwrap());
        let socket = endpoint.bind(7)?;
        let mut sender = peer.bind(0)?;
        let info = ConnInfo {
            local: Some(socket.local_addr()),
            transport: Transport::Udp,
            ..ConnInfo::default()
        };
        sender.send_to(b"report", socket.local_addr());
        cx.run(server.serve(cx, &info, socket)).await
    }

    #[test]
    fn host_datagram_stack_delivers_typed_reports() {
        fictionet::block_on(fictionet::lab(
            fictionet::Seed::from_u64(17),
            |cx| async move {
                let reports = ReportState::default();
                let made = reports.clone();
                let host = Host::new("reports").udp_stack(
                    7,
                    Budget::unlimited(),
                    reports.clone(),
                    move |_| {
                        Reporting::<Datagrams<SocketAddr>>::new(
                            made.clone(),
                            fictionet::stdlib::layer::DatagramCommand::End,
                        )
                    },
                );
                let PortSpec::Udp(server) = &host.ports[0].1 else {
                    panic!("datagram port")
                };
                run_datagram_report(&cx, &*server.server).await?;
                reports.assert_delivered();
                Ok(())
            },
        ))
        .unwrap();
    }

    #[test]
    fn host_discard_sink_does_not_build_reports() {
        fictionet::block_on(fictionet::lab(
            fictionet::Seed::from_u64(17),
            |cx| async move {
                let reports = ReportState::default();
                let made = reports.clone();
                let host = Host::new("reports").tcp_stack(
                    7,
                    fictionet::stdlib::layer::Discard,
                    move |_| {
                        Reporting::<ByteStream>::new(
                            made.clone(),
                            fictionet::stdlib::layer::StreamCommand::End,
                        )
                    },
                );
                let port = report_port(&host);
                let PortStack::Stack(layer) = port.application.stack(&cx, &report_opening()) else {
                    panic!("application stack")
                };
                let mut driver = fictionet::stdlib::layer::Driver::new(
                    layer,
                    cx.stream(fictionet::Label::Named("report")),
                    Budget::unlimited(),
                    cx.now(),
                );
                let _ = driver
                    .deliver(fictionet::stdlib::layer::StreamEvent::Ended)
                    .map_err(fictionet::Error::boxed)?;
                cx.run(port.application.serve_connection(
                    cx.clone(),
                    report_opening().arrive(Box::new(EndedConnection)),
                ))
                .await;
                reports.assert_discarded();

                let made = reports.clone();
                let host = Host::new("reports").udp_stack(
                    7,
                    Budget::unlimited(),
                    fictionet::stdlib::layer::Discard,
                    move |_| {
                        Reporting::<Datagrams<SocketAddr>>::new(
                            made.clone(),
                            fictionet::stdlib::layer::DatagramCommand::End,
                        )
                    },
                );
                let PortSpec::Udp(server) = &host.ports[0].1 else {
                    panic!("datagram port")
                };
                run_datagram_report(&cx, &*server.server).await?;
                reports.assert_discarded();
                Ok(())
            },
        ))
        .unwrap();
    }

    #[test]
    fn observed_applications_keep_their_scoped_depth_and_waker() {
        use fictionet::stdlib::layer::probe::{Call, Probe, Task};
        use fictionet::stdlib::layer::{Chunk, Discard, Driver, MAX_DEPTH, StreamEvent};
        fictionet::block_on(fictionet::lab(
            fictionet::Seed::from_u64(19),
            |cx| async move {
                let (layer, notes) = Probe::<ByteStream, Top>::new();
                let layer = Observing {
                    layer,
                    observer: Arc::new(Mutex::new(Discard)),
                };
                let mut driver = Driver::new(
                    layer,
                    cx.stream(fictionet::Label::Named("report")),
                    Budget::unlimited(),
                    cx.now(),
                );
                let (task, waker) = Task::new();
                driver.set_waker(&waker);
                let _ = driver
                    .deliver(StreamEvent::Data(Chunk::unpaid(b"hello".to_vec())))
                    .unwrap();
                driver.run().unwrap();
                // The probe's timer, armed in its first advance, fires once
                // time reaches it.
                driver.set_now(driver.deadline().expect("the probe's timer"));
                driver.run().unwrap();
                assert!(driver.take_command().is_none());
                // The probe's work is done at once.
                driver.take_work().expect("the probe's work");
                driver.complete(()).unwrap();
                notes.assert_lent(
                    &[
                        Call::Event,
                        Call::Timer,
                        Call::Advance,
                        Call::TakeCommand,
                        Call::Done,
                    ],
                    MAX_DEPTH - 1,
                    &task,
                );
                Ok(())
            },
        ))
        .unwrap();
    }

    /// The TLS stack inside the observer runs one level below it, with the
    /// stack's own waker, in every call that reaches it.
    #[test]
    fn the_observed_tls_stack_is_lent_one_level_less_and_the_stacks_waker() {
        use fictionet::stdlib::layer::probe::{Call, Probe, Task};
        use fictionet::stdlib::layer::{Chunk, Driver, MAX_DEPTH, StreamEvent};
        fictionet::block_on(fictionet::lab(
            fictionet::Seed::from_u64(1),
            |fcx| async move {
                let (probe, notes) = Probe::<ByteStream, Top>::new();
                let local: SocketAddr = "10.0.0.1:443".parse()?;
                let peer: SocketAddr = "10.0.0.2:5000".parse()?;
                let observed = ObservedTls {
                    stack: RunBoxed::new(probe),
                    factory: fictionet::run::TlsFactory::default(),
                    fcx: fcx.clone(),
                    info: ConnInfo::new(1, local, peer),
                    requested: Arc::default(),
                    handshook: Arc::default(),
                    observe: None,
                    reported: false,
                };
                let mut driver = Driver::new(
                    observed,
                    fictionet::Stream::new(fictionet::Seed::from_u64(2)),
                    Budget::unlimited(),
                    fcx.now(),
                );
                let (task, waker) = Task::new();
                driver.set_waker(&waker);
                let _ = driver
                    .deliver(StreamEvent::Data(Chunk::unpaid(b"hello".to_vec())))
                    .map_err(fictionet::Error::boxed)?;
                driver
                    .run()
                    .map_err(|e| fictionet::Error::msg(e.to_string()))?;
                // The probe's timer, armed in its first advance, fires once
                // time reaches it.
                driver.set_now(driver.deadline().expect("the probe's timer"));
                driver
                    .run()
                    .map_err(|e| fictionet::Error::msg(e.to_string()))?;
                assert!(driver.take_command().is_none());
                let work = driver.take_work().expect("the probe's work");
                let done = fcx.run(work).await;
                driver.complete(done).map_err(fictionet::Error::boxed)?;
                // The probe sits below the observer and the box it is in.
                let room = MAX_DEPTH - (driver.layer().depth() - 1);
                notes.assert_lent(
                    &[
                        Call::Event,
                        Call::Timer,
                        Call::Advance,
                        Call::TakeCommand,
                        Call::Done,
                    ],
                    room,
                    &task,
                );
                Ok(())
            },
        ))
        .unwrap();
    }

    /// A peer refused under a limit of zero is not left in the count, so a
    /// limit that refuses everyone keeps nothing for each address it meets.
    #[test]
    fn a_refused_peer_leaves_nothing_counted() {
        let peers = Peers::new(0);
        for n in 1..=3 {
            let peer = IpAddr::V4(std::net::Ipv4Addr::new(192, 0, 2, n));
            assert!(peers.enter(peer).is_none());
        }
        assert_eq!(peers.peers(), 0);
    }

    #[derive(Default)]
    struct Custom {
        held: Mutex<Vec<Box<dyn Any + Send>>>,
        retired: std::sync::atomic::AtomicBool,
    }

    impl Retirement for Custom {
        fn poll_gone(&self, _: &mut std::task::Context<'_>) -> std::task::Poll<()> {
            if self.retired.load(std::sync::atomic::Ordering::Acquire) {
                std::task::Poll::Ready(())
            } else {
                std::task::Poll::Pending
            }
        }

        fn reset(&self) {
            let mut held = self.held.lock();
            self.retired
                .store(true, std::sync::atomic::Ordering::Release);
            held.clear();
        }

        fn hold_until_gone(&self, item: Box<dyn Any + Send>) {
            let mut held = self.held.lock();
            if !self.retired.load(std::sync::atomic::Ordering::Acquire) {
                held.push(item);
            }
        }

        fn set_keep_alive(&self, _: Option<Duration>) {}
    }

    #[test]
    fn refused_stacks_never_construct_an_application_or_connection_adapter() {
        fictionet::block_on(fictionet::lab(
            fictionet::Seed::from_u64(73),
            |cx| async move {
                use std::sync::atomic::Ordering;
                let builds = Arc::new(AtomicUsize::new(0));
                let made = builds.clone();
                let accept = Arc::new(Port::new(StackAccept {
                    observer: Arc::new(Mutex::new(fictionet::stdlib::layer::Discard)),
                    make: move |_: &ConnInfo| {
                        made.fetch_add(1, Ordering::Relaxed);
                        fictionet::run::tunnel(|_, _| async {})
                    },
                    max_conns: 1,
                    limits: StreamLimits::default(),
                    open: Shares::default(),
                }));
                let opening = |socket: Arc<Custom>| Opening {
                    info: ConnInfo::default(),
                    socket,
                    budget: None,
                    limits: Limits::default(),
                };
                let first = Arc::new(Custom::default());
                let app = application(&cx, opening(first.clone()), accept.clone()).unwrap();
                drop(app);
                let refused = Arc::new(Custom::default());
                assert!(application(&cx, opening(refused.clone()), accept.clone()).is_none());
                assert!(refused.retired.load(Ordering::Acquire));
                assert_eq!(builds.load(Ordering::Relaxed), 1);
                first.reset();
                assert!(application(&cx, opening(Arc::new(Custom::default())), accept).is_some());
                assert_eq!(builds.load(Ordering::Relaxed), 2);
                Ok(())
            },
        ))
        .unwrap();
    }

    /// A sandbox that holds every connection a port serves it, for as
    /// long as it likes, leaves every other sandbox its own: the cap
    /// counts each sandbox apart, and a sandbox's count frees as its
    /// sockets go.
    #[test]
    fn a_sandbox_at_its_cap_leaves_the_others_theirs() {
        fictionet::block_on(fictionet::lab(
            fictionet::Seed::from_u64(74),
            |cx| async move {
                let accept = Arc::new(Port::new(StackAccept {
                    observer: Arc::new(Mutex::new(fictionet::stdlib::layer::Discard)),
                    make: |_: &ConnInfo| fictionet::run::tunnel(|_, _| async {}),
                    max_conns: 2,
                    limits: StreamLimits::default(),
                    open: Shares::default(),
                }));
                let from = |id| {
                    ConnInfo::default().from_sandbox(Some(super::super::Sandbox {
                        id,
                        name: Arc::from("sandbox"),
                        addr: None,
                        addr_v6: None,
                    }))
                };
                let serves = |id, socket: Arc<Custom>| {
                    let opening = Opening {
                        info: from(id),
                        socket,
                        budget: None,
                        limits: Limits::default(),
                    };
                    application(&cx, opening, accept.clone()).is_some()
                };
                let held: Vec<Arc<Custom>> = (0..2).map(|_| Arc::default()).collect();
                for socket in &held {
                    assert!(serves(1, socket.clone()));
                }
                assert!(!serves(1, Arc::default()), "past the first sandbox's cap");
                for socket in (0..2).map(|_| Arc::default()) {
                    assert!(serves(2, socket), "another sandbox refused");
                }
                held[0].reset();
                assert!(serves(1, Arc::default()), "a freed place not given back");
                Ok(())
            },
        ))
        .unwrap();
    }

    #[test]
    fn admission_counts_a_custom_transport_until_retirement() {
        let peers = Peers::new(1);
        let peer = "192.0.2.1".parse().unwrap();
        let closing = Custom::default();
        assert!(peers.admit_transport(peer, &closing));
        // No application handle owns the count. Only transport retirement
        // makes room for the next connection from this peer.
        let refused = Custom::default();
        assert!(!peers.admit_transport(peer, &refused));
        assert!(refused.retired.load(std::sync::atomic::Ordering::Acquire));
        assert_eq!(peers.peers(), 1);
        closing.reset();
        assert_eq!(peers.peers(), 0);
        assert!(peers.admit_transport(peer, &Custom::default()));
        assert_eq!(peers.peers(), 0);
        assert!(peers.admit_transport(peer, &closing));
        assert_eq!(peers.peers(), 0);
    }

    #[test]
    fn tls_sharing_uses_the_first_installed_accept() {
        struct Offers(&'static str, Arc<Mutex<Vec<&'static str>>>);
        impl Application for Offers {
            fn serve_connection(&self, _: Cx, _: Arrival) -> RunPickStep<()> {
                tls::BoxedStep::new(())
            }
        }
        impl From<Offers> for Port {
            fn from(offers: Offers) -> Self {
                let name = offers.0;
                let log = offers.1.clone();
                let mut port = Port::new(offers);
                port.sharing = Some(Arc::new(move |local, _, _| {
                    assert_eq!(local, "203.0.113.8:443".parse().unwrap());
                    log.lock().push(name);
                    None
                }));
                port
            }
        }
        fictionet::block_on(fictionet::run(
            fictionet::Seed::random(),
            |fcx| async move {
                let log = Arc::new(Mutex::new(Vec::new()));
                let mut net = Net::new(TEST_POOLS).ipv4_only();
                for name in ["z.test", "a.test", "m.test", "b.test", "y.test"] {
                    net = net.host(name, |h| {
                        h.at(Ipv4Addr::new(203, 0, 113, 8)).tls_accept(
                            443,
                            name,
                            |_| panic!("no handshake"),
                            Offers(name, log.clone()),
                        )
                    });
                }
                let (_attacher, attachments) = fictionet::attachments();
                net.start(&fcx, attachments)?;
                assert_eq!(
                    *log.lock(),
                    [
                        "z.test", "z.test", "a.test", "z.test", "m.test", "z.test", "b.test",
                        "z.test", "y.test"
                    ]
                );
                fcx.cancel();
                Ok(())
            },
        ))
        .unwrap();
    }

    /// A server that answers handshakes cannot share its port with another
    /// host's, whichever comes first: the SYN comes before the TLS hello
    /// that would tell them apart.
    #[test]
    fn a_port_that_answers_handshakes_is_not_shared() {
        struct Plain;
        impl Application for Plain {
            fn serve_connection(&self, _: Cx, _: Arrival) -> RunPickStep<()> {
                tls::BoxedStep::new(())
            }
        }
        struct Answering;
        impl Application for Answering {
            fn serve_connection(&self, _: Cx, _: Arrival) -> RunPickStep<()> {
                tls::BoxedStep::new(())
            }
        }
        impl From<Plain> for Port {
            fn from(plain: Plain) -> Self {
                Port::new(plain)
            }
        }
        impl From<Answering> for Port {
            fn from(answering: Answering) -> Self {
                let mut port = Port::new(answering);
                port.answer = Some(AnswerFor::exclusive(|| {
                    Box::new(|_: &tcp::Syn<'_>| tcp::SynAnswer::Accept(Vec::new()))
                }));
                port
            }
        }
        let addr = Ipv4Addr::new(203, 0, 113, 8);
        for answering_first in [true, false] {
            fictionet::block_on(fictionet::run(
                fictionet::Seed::random(),
                move |fcx| async move {
                    let mut net = Net::new(TEST_POOLS).ipv4_only();
                    for (name, answers) in
                        [("a.test", answering_first), ("b.test", !answering_first)]
                    {
                        net = net.host(name, |h| {
                            let h = h.at(addr);
                            if answers {
                                h.tls_accept(443, name, |_| panic!("no handshake"), Answering)
                            } else {
                                h.tls_accept(443, name, |_| panic!("no handshake"), Plain)
                            }
                        });
                    }
                    let (_attacher, attachments) = fictionet::attachments();
                    let error = net.start(&fcx, attachments).unwrap_err().to_string();
                    assert!(error.contains("cannot be shared"), "{error}");
                    fcx.cancel();
                    Ok(())
                },
            ))
            .unwrap();
        }
    }
}
