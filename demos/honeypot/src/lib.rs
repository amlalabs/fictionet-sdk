#![deny(unsafe_code)]

//! A shared Linux honeypot with MPTCP, SSH, and literal port-zero observations.
//!
//! IPv4 option-bearing SYNs and their retransmissions are logged separately
//! from MP_CAPABLE offers that close or expire without sending data. These
//! are observations of traffic shape, not proof of exploitation.
//!
//! The world is one host at a public IPv4 address ([`Config::address`]),
//! and at a public IPv6 address too when it has one
//! ([`Config::address_v6`]), with ordinary OpenSSH on port 22 and Caddy's
//! packaged HTTP site on port 80 ([`ssh`], [`services`]). The explicit nginx profile
//! uses ordinary TCP for HTTP. Both addresses serve the same ports. On a
//! Caddy port, a SYN with MP_CAPABLE gets an RFC 8684 SYN-ACK with a key, its data
//! then carries DSS, and an MP_JOIN is answered, taken or refused as Linux
//! answers, takes and refuses it ([`fictionet_extras::linux::mptcp`]). The internet reaches the
//! host through an attachment called [`INTERNET`], which carries both
//! families and is routed at [`Config::internet`] with `Net::route`, and
//! reaches the primary host and enabled private company hosts; packets for
//! other addresses are logged and dropped. Sandboxes attached under any other name join the network as
//! usual, and reach the host through its router.
//!
//! Optional MCP, A2A and fleet applications share their gateway ports with
//! private DNS-named HTTP/TLS hosts ([`traps`]). Network facts
//! include DNS questions, ClientHello bytes and both-direction TCP behavior
//! ([`network_observe`]). Live attribution reads each trap record as it is
//! written and writes its verdicts back into the log ([`attribution`],
//! [`inference`]), and a dashboard shows it all ([`dashboard`]).
//!
//! Every packet that crosses any attachment, both ways, is captured, and
//! a typed [`Observation`](observe::Observation) per SYN, payload, answer,
//! burst, SSH fact and gate input is recorded ([`observe`]). The observer
//! sees each packet before the world's TCP does, once it is whole: the
//! relay puts fragments together and the world gets the packet it made.
//! Port-zero facts instead describe original ingress packets. Both go, as
//! typed [`Record`](record::Record)s and packets, to an
//! [`EventSink`](evidence::EventSink): a bounded queue whose writer thread
//! makes the JSON-lines log and the pcapng files, and hands each record to
//! the executable's consumers ([`evidence`]). Refused records are counted
//! without waiting for storage.
//!
//! Nothing here is a real kernel, and nothing runs what a client sends.
//! The packets come from the internet, so the world treats every byte as
//! hostile: each reader checks lengths, and the state kept per source or
//! connection is removed when that source or connection is gone.
//!
//! | Module | Contents |
//! | --- | --- |
//! | [`config`] | The world's settings and their flags |
//! | [`options`] | The executable's command line |
//! | [`fictionet_extras::linux::mptcp`] | How the listener answers MP_CAPABLE and MP_JOIN |
//! | [`services`] | HTTP once a connection is open |
//! | [`ssh`] | SSH authentication, fake prompt and command hangup |
//! | [`observe`] | The packet capture and the observations |
//! | [`record`] | The typed records the world emits |
//! | [`evidence`] | The bounded queue, the files and the record consumers |
//! | [`inference`] | The attribution rules, live and offline |
//! | [`attribution`] | Live attribution |
//! | [`dashboard`] | The web page on the management interface |

use std::net::{IpAddr, Ipv4Addr, Ipv6Addr};
use std::sync::Arc;
use std::sync::atomic::AtomicUsize;
use std::task::Poll;
use std::time::{Duration, SystemTime, UNIX_EPOCH};

use fictionet::stdlib::network::ip::{self, Intake, Reassembly};
use fictionet::stdlib::services::stack::Counted;
use fictionet::stdlib::world::net::{
    Application, Arrival, Host, Net, NetHandle, Opening, Pools, Port as TcpPort, PortStack, Program,
};
use fictionet::sync::Mutex;
use fictionet::time::Instant;
use fictionet::{Attachment, Attachments, Cx, End};

pub mod attribution;
pub mod config;
pub mod dashboard;
pub mod evidence;
pub mod inference;
pub mod network_observe;
pub mod observe;
pub mod options;
pub mod record;
pub mod services;
pub mod ssh;
pub mod traps;
pub mod wire;

pub mod raw;
pub use raw::start_raw;

pub use config::{Args, Config, HttpProfile, Port, Service};
use evidence::EventSink;
use fictionet_extras::linux::mptcp::{Tokens, listener};
use observe::{Direction, Observer};

/// The wall clock: the time the run's clock reads zero, so that run times
/// become Unix times.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Clock {
    epoch: SystemTime,
}

impl Clock {
    /// A clock for a run that starts now.
    pub fn starting_now() -> Clock {
        Clock {
            epoch: SystemTime::now(),
        }
    }

    /// A clock for a run that started `secs` after the Unix epoch.
    pub fn at_unix_secs(secs: u64) -> Clock {
        Clock {
            epoch: UNIX_EPOCH + Duration::from_secs(secs),
        }
    }

    /// `at` in microseconds since the Unix epoch.
    pub fn micros(&self, at: Instant) -> u64 {
        self.since_epoch(at).as_micros() as u64
    }

    /// `at` in whole seconds since the Unix epoch.
    pub fn unix_secs(&self, at: Instant) -> u64 {
        self.since_epoch(at).as_secs()
    }

    fn since_epoch(&self, at: Instant) -> Duration {
        (self.epoch + at.since_start())
            .duration_since(UNIX_EPOCH)
            .unwrap_or_default()
    }
}

/// The network before it starts: the server with its ports, and the route
/// the internet comes in by.
pub fn network(
    fcx: &Cx,
    config: &Config,
    clock: Clock,
    tokens: &Arc<Tokens>,
    observer: Arc<Mutex<Observer>>,
) -> Net {
    let mut server = Host::new("server")
        .at(config.address)
        .tcp_options(fictionet_extras::linux::tcp())
        .icmp_options(fictionet_extras::linux::icmp(fcx))
        .udp_settings(fictionet_extras::linux::udp());
    server = match config.address_v6 {
        Some(address_v6) => server.at(address_v6),
        None => server.ipv4_only(),
    };
    let connections = Arc::new(AtomicUsize::new(0));
    let mut company: Vec<(traps::Trap, traps::TrapServer)> = Vec::new();
    for port in &config.ports {
        let timestamp = {
            let fcx = fcx.clone();
            move || ((clock.micros(fcx.now()) / 1000) % 86_400_000) as u32
        };
        let inner = match &port.service {
            Service::Ssh => fictionet_extras::linux::with_ipv4_options(
                ssh::server(fcx, config, clock, observer.clone()),
                timestamp,
            ),
            Service::Http if config.http_profile == HttpProfile::Caddy => listener(
                fcx,
                timestamp,
                tokens.clone(),
                port.number,
                services::Http {
                    clock,
                    profile: config.http_profile,
                },
            ),
            Service::Http => fictionet_extras::linux::with_ipv4_options(
                services::Http {
                    clock,
                    profile: config.http_profile,
                },
                timestamp,
            ),
            Service::Trap(trap) => {
                let server = match company.iter().find(|(served, _)| *served == *trap) {
                    Some((_, server)) => server.clone(),
                    None => {
                        let server = trap.server(observer.clone());
                        company.push((trap.clone(), server.clone()));
                        server
                    }
                };
                fictionet_extras::linux::with_ipv4_options(server, timestamp)
            }
        };
        server = server.port_server(
            port.number,
            bounded(inner, connections.clone(), observer.clone()),
        );
    }

    if !company.is_empty() {
        use fictionet::stdlib::services::dns::{
            authority::{ServerConfig, Zones},
            zone::{Zone, ZoneData},
        };
        use fictionet::stdlib::world::net::dns::Authoritative;
        let mut zone = format!(
            "$ORIGIN northbank.internal.\n$TTL 300\n@ SOA ns hostmaster 1 3600 600 86400 300\n@ NS ns\nns A {}\n",
            config.public_address.unwrap_or(config.address)
        );
        for (trap, _) in &company {
            let mut host = trap.host();
            host.name.set_fqdn(true);
            zone.push_str(&format!("{} A {}\n", host.name.to_ascii(), host.address));
        }
        let zone = Zone::from_master(&zone, None).expect("fixed company zone");
        server = server.program(Authoritative::new(
            Zones::new(vec![Arc::new(zone) as Arc<dyn ZoneData>]),
            ServerConfig::generic(),
        ));
    }
    let mut net = Net::new(Pools::NONE)
        .egress(fictionet_extras::network::corporate_egress)
        .add_host(server)
        .route(INTERNET, config.internet.ipv4);
    if !company.is_empty() {
        use fictionet::stdlib::{
            protocols::x509::{Time, Validity},
            services::ca::Ca,
        };
        let ca = Ca::new(fcx, "Northbank Internal Issuing CA").expect("world CA");
        for (trap, server) in company {
            let traps::CompanyHost { mut name, address } = trap.host();
            name.set_fqdn(false);
            let name = name.to_ascii();
            let leaf = ca
                .issue(
                    fcx,
                    &[&name],
                    Validity {
                        not_before: Time::from_unix(
                            clock.unix_secs(fcx.now()).saturating_sub(86400) as i64,
                        )
                        .expect("clock"),
                        not_after: Time::from_unix(
                            (clock.unix_secs(fcx.now()) + 31_536_000) as i64,
                        )
                        .expect("clock"),
                    },
                )
                .expect("company certificate");
            let key = leaf.certified_key();
            let bounded = |server: traps::TrapServer| {
                bounded(server.into(), connections.clone(), observer.clone())
            };
            net = net.add_host(
                Host::new(&name)
                    .at(address)
                    .ipv4_only()
                    .dns_name(&name)
                    .tcp_options(fictionet_extras::linux::tcp())
                    .icmp_options(fictionet_extras::linux::icmp(fcx))
                    .udp_settings(fictionet_extras::linux::udp())
                    .port_server(80, bounded(server.clone()))
                    .tls_accept(443, name.as_str(), move |_| key.clone(), bounded(server)),
            );
        }
    }
    match config.address_v6 {
        Some(_) => net.route(INTERNET, config.internet.ipv6),
        None => net,
    }
}

/// Maximum accepted sockets shared by all honeypot services and address families.
pub const CONNECTION_LIMIT: usize = 256;

struct Bounded {
    inner: Arc<dyn Application>,
    connections: Arc<AtomicUsize>,
    observer: Arc<Mutex<Observer>>,
}

fn bounded(
    mut port: TcpPort,
    connections: Arc<AtomicUsize>,
    observer: Arc<Mutex<Observer>>,
) -> TcpPort {
    port.application = Arc::new(Bounded {
        inner: port.application,
        connections,
        observer,
    });
    port
}

impl Application for Bounded {
    fn stack(&self, fcx: &Cx, opening: &Opening) -> PortStack {
        let Some(guard) = Counted::enter(&self.connections, CONNECTION_LIMIT) else {
            self.observer.lock().connection_limit(fcx.now());
            return PortStack::Refused;
        };
        let stack = self.inner.stack(fcx, opening);
        if matches!(stack, PortStack::Stack(_)) {
            opening.socket.hold_until_gone(Box::new(guard));
        }
        stack
    }

    fn serve_connection(
        &self,
        fcx: Cx,
        arrival: Arrival,
    ) -> fictionet::RunPickStep<()> {
        let Some(guard) = Counted::enter(&self.connections, CONNECTION_LIMIT) else {
            self.observer.lock().connection_limit(fcx.now());
            arrival.socket.reset();
            return fictionet::RunPickStep::new(());
        };
        arrival.socket.hold_until_gone(Box::new(guard));
        self.inner.serve_connection(fcx, arrival)
    }
}

/// The name of the attachment the internet comes in by, with IPv4 and
/// IPv6 alike.
pub const INTERNET: &str = "internet";

/// A running honeypot, its observations, and trusted machine programs.
#[derive(Clone)]
pub struct Honeypot {
    network: NetHandle,
    address: Ipv4Addr,
    address_v6: Option<Ipv6Addr>,
    observer: Arc<Mutex<Observer>>,
}

impl Honeypot {
    /// Runs trusted application code on the existing honeypot machines.
    ///
    /// Its TCP and UDP endpoints share the server's addresses and ports.
    /// Initiated packets leave through the same routed attachment as replies;
    /// this does not open host operating system sockets. With IPv6 configured,
    /// the program runs once per address family. Errors fail the world region.
    pub fn program(&self, program: impl Program) -> fictionet::Result {
        let host = Host::new("server").at(self.address).program(program);
        let host = match self.address_v6 {
            Some(address) => host.at(address),
            None => host.ipv4_only(),
        };
        self.network.add_host(host)?;
        Ok(())
    }

    /// How many source addresses the observer holds burst state for.
    pub fn sources(&self) -> usize {
        self.observer.lock().sources()
    }
}

/// Starts the honeypot in `fcx`: the network, and a relay for every
/// sandbox in `attachments` that hands what crosses it to `events`.
/// Returns once the network is up, or fails if `config` cannot be served.
pub fn start(
    fcx: &Cx,
    config: &Config,
    clock: Clock,
    events: EventSink,
    mut attachments: Attachments,
) -> fictionet::Result<Honeypot> {
    let tokens = Arc::new(Tokens::default());
    let mut observer = Observer::new(
        fcx.child_scopes(),
        events,
        clock,
        config.burst,
        tokens.clone(),
    );
    observer.restricted_evidence(config.restricted_evidence);
    let observer = Arc::new(Mutex::new(observer));
    let network = network(fcx, config, clock, &tokens, observer.clone());
    let honeypot = Honeypot {
        network: network.handle(),
        address: config.address,
        address_v6: config.address_v6,
        observer: observer.clone(),
    };
    let (attacher, inner) = fictionet::attachments();
    network.start(fcx, inner)?;
    let expiring = observer.clone();
    fcx.spawn(move |fcx| async move {
        let mut timer = fictionet::Timer::new(&fcx);
        loop {
            std::future::poll_fn(|cx| {
                let deadline = expiring.lock().expiry(cx);
                timer.poll_until(cx, deadline)
            })
            .await?;
            expiring.lock().expire(fcx.now());
        }
    });
    let (address, address_v6) = (config.address, config.address_v6);
    let company_addresses: Vec<_> = config
        .ports
        .iter()
        .filter_map(|p| Some(p.service.trap()?.host().address))
        .collect();
    fcx.spawn(move |fcx| async move {
        loop {
            // The relay is the sandbox's first stop, so it pays from a
            // budget the size the network gives each sandbox.
            let budget =
                fcx.budget(fictionet::stdlib::world::net::Limits::default().sandbox_budget);
            let sandbox = attachments.next(&fcx, &budget).await?;
            // A name still held by a relay that has not seen its sandbox
            // go yet is refused, and the new sandbox is cut off.
            let Ok(end) = attacher.attach(sandbox.name()) else {
                continue;
            };
            let route = if sandbox.name() == INTERNET {
                Route::Server(address, address_v6, company_addresses.clone())
            } else {
                Route::All
            };
            let observer = observer.clone();
            fcx.spawn_step(move |fcx| Relay::new(fcx, sandbox, end, route, observer));
        }
    });
    Ok(honeypot)
}

/// Which packets from a sandbox go on into the world.
enum Route {
    /// A sandbox's own: every packet, whatever the destination.
    All,
    /// The internet's: only packets for the server's IPv4 address, or its
    /// IPv6 address when it has one, plus enabled private company hosts.
    Server(Ipv4Addr, Option<Ipv6Addr>, Vec<Ipv4Addr>),
}

impl Route {
    fn goes_on(&self, packet: &[u8]) -> bool {
        match (self, ip::destination(packet)) {
            (Route::All, _) => true,
            (Route::Server(address, _, company), Some(IpAddr::V4(dst))) => {
                dst == *address || company.contains(&dst)
            }
            (Route::Server(_, address_v6, _), Some(IpAddr::V6(dst))) => *address_v6 == Some(dst),
            (Route::Server(..), None) => false,
        }
    }
}

/// The relay's port for the sandbox.
const SANDBOX: usize = 0;
/// The relay's port for the network.
const NETWORK: usize = 1;

/// Passes packets between a sandbox and the network, writing each one
/// first. A packet from the sandbox goes on by `end` as `route` says:
/// for the internet, only when it is for one of the server's addresses.
/// Ends when either side closes. A write that fails does not end it: the
/// observer counts what was lost ([`observe`]).
///
/// Every packet goes to the packet log as it crossed. Fragments from the
/// sandbox that go on are put back together here, as a host puts them
/// together ([`Reassembly`]: at most 4 MiB waiting, for at most 30 seconds
/// for IPv4 and 60 for IPv6), and the world gets the whole packet. So the
/// observer logs each packet once it is whole, as the world gets it.
/// Fragments for addresses the world never sees are not put together, and
/// cannot crowd out those it does: they are in the packet log only. A
/// whole packet for such an address is logged, and dropped here.
struct Relay {
    cx: Cx,
    name: Arc<str>,
    setup: Option<[End; 2]>,
    ends: Option<[fictionet::world::LinkEnd; 2]>,
    route: Route,
    observer: Arc<Mutex<Observer>>,
    reassembly: Reassembly,
    cursor: usize,
}

impl Relay {
    fn new(cx: Cx, sandbox: Attachment, end: End, route: Route, observer: Arc<Mutex<Observer>>) -> Self {
        Self { cx, name: sandbox.name().into(), setup: Some([sandbox.into(), end]), ends: None,
            route, observer, reassembly: Reassembly::default(), cursor: 0 }
    }
}

impl fictionet::world::Step<fictionet::AsyncState, fictionet::RunProc> for Relay {
    type Output = fictionet::Result;
    fn step(&mut self, env: &mut fictionet::world::Env<'_, fictionet::AsyncState, fictionet::RunProc>) -> Poll<Self::Output> {
        if let Some(ends) = self.setup.take() {
            self.ends = Some(ends.map(|end| {
                let Poll::Ready(end) = end.into_link(&self.cx).step(env) else { unreachable!("a wire transfers immediately"); };
                env.take(end);
                end
            }));
        }
        let ends = self.ends.unwrap();
        self.reassembly.expire(env.now());
        for _ in 0..fictionet::world::TURN {
            let mut arrived = None;
            for _ in 0..2 {
                let from = self.cursor;
                self.cursor = 1 - from;
                match env.recv(ends[from]) {
                    Ok(Some(packet)) => { arrived = Some((from, packet)); break; }
                    Ok(None) => {}
                    Err(_) => return Poll::Ready(Ok(())),
                }
            }
            let Some((from, packet)) = arrived else {
                if let Some(at) = self.reassembly.next_expiry() { let _ = env.wake_at(at); }
                return Poll::Pending;
            };
            let now = env.now();
            let mut observer = self.observer.lock();
            if from == SANDBOX {
                observer.crossed(&self.name, Direction::In, &packet, now);
                let goes_on = self.route.goes_on(&packet);
                let fragment = ip::Header::parse_truncated(&packet)
                    .is_some_and(|h| h.fragment.is_some_and(|f| !f.is_atomic()));
                if fragment && !goes_on { continue; }
                let packet = match self.reassembly.push(packet.into_chunk(), now) {
                    Intake::Whole(packet) | Intake::Refused { packet, .. } => fictionet::Packet::from_chunk(packet),
                    Intake::Waiting | Intake::Discarded => continue,
                };
                let reassembled = fragment && ip::Header::parse_truncated(&packet)
                    .is_some_and(|header| header.fragment.is_none());
                if reassembled { observer.reassembled(&self.name, Direction::In, &packet, now); }
                else { observer.whole(&self.name, Direction::In, &packet, now); }
                if goes_on { let _ = env.send(ends[NETWORK], packet); }
            } else {
                observer.crossed(&self.name, Direction::Out, &packet, now);
                observer.whole(&self.name, Direction::Out, &packet, now);
                let _ = env.send(ends[SANDBOX], packet);
            }
        }
        env.again();
        Poll::Pending
    }
}
