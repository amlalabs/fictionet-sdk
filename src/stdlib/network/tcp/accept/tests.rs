//! A program on a machine: it listens, the machine accepts a client's
//! connection for it, and the connection answers an HTTP request. The
//! program may listen with an [`Answer`], which has its say in each
//! handshake.

use std::convert::Infallible;
use std::net::{IpAddr, Ipv4Addr, Ipv6Addr, SocketAddr};
use std::task::Poll;

use fictionet::stdlib::layer::{
    Admit, ByteStream, Datagrams, Env as LayerEnv, Layer, StreamCommand, StreamEvent, Top,
};
use fictionet::stdlib::network::net::{EndHost, Fabric, Listener, Programs, Role, Router, start};
use fictionet::stdlib::network::{
    Accepted, Flow, Listen, Listened, Listeners, MachineId, NetState, Network, Port, Protocol,
    TakeAccepted,
};
use fictionet::stdlib::protocols::http1::{self, Header as Field};
use fictionet::stdlib::web::Head;
use fictionet::stdlib::{NoStack, Proc, Procs};
use fictionet::time::{Duration, Instant};
use fictionet::world::{BudgetId, Env, LinkEnd, ProcId, Step, Turn, World};
use fictionet::{Chunk, Packet, Seed, Stream};
use fictionet_buf::Table;

use super::super::proc::{Parts, open, own_blocks};
use super::super::socket::{Sequences, new_socket};
use super::super::{Answered, Answers, BUFFER, Settings, Wire};
use super::ROOM;
use fictionet::stdlib::network::ip::{self, Header, protocol};

mod answers;
mod backlog;

use answers::{Says, Stamp};

/// The client's address, and the server's.
const CLIENT: IpAddr = IpAddr::V4(Ipv4Addr::new(192, 0, 2, 1));
const SERVER: IpAddr = IpAddr::V4(Ipv4Addr::new(10, 0, 0, 2));
const SERVER6: IpAddr = IpAddr::V6(Ipv6Addr::new(0xfd00, 0, 0, 0, 0, 0, 0, 2));
/// A scanner, which sends segments and answers none.
const SCANNER: IpAddr = IpAddr::V4(Ipv4Addr::new(198, 51, 100, 9));
/// The port the server's program listens on.
const WEB: u16 = 80;
/// What the program's node holds.
const PROGRAM: usize = 1 << 24;

/// One side of an HTTP exchange: a client that asks for a path once and
/// keeps what comes back, or a server that answers each request with its
/// path and ends its side.
struct Http {
    /// The client's request, until it is written.
    ask: Option<Vec<u8>>,
    /// A server.
    answers: bool,
    heard: Vec<u8>,
    out: Vec<u8>,
    answered: bool,
    ended_out: bool,
    ended_in: bool,
    reset: bool,
}

impl Http {
    fn new(ask: Option<Vec<u8>>) -> Http {
        Http {
            answers: ask.is_none(),
            ask,
            heard: Vec::new(),
            out: Vec::new(),
            answered: false,
            ended_out: false,
            ended_in: false,
            reset: false,
        }
    }

    /// A client's request for `path`.
    fn client(path: &str) -> Http {
        Http::new(Some(
            format!("GET {path} HTTP/1.1\r\nHost: example.test\r\n\r\n").into_bytes(),
        ))
    }

    /// A server answers a whole request head with its path.
    fn answer(&mut self) {
        if !self.answers || self.answered {
            return;
        }
        let Ok(Some((head, _))) = Head::parse_lenient(&self.heard) else {
            return;
        };
        let path = head.path().as_bytes().to_vec();
        let mut response = http1::Response::status(200);
        response.head.headers = vec![Field {
            name: "Content-Length".into(),
            value: path.len().to_string().into_bytes(),
        }];
        response.body = path;
        response
            .write_for("GET", &mut self.out)
            .expect("a 200 with its length is valid");
        self.answered = true;
    }
}

impl Layer for Http {
    type Lower = ByteStream;
    type Upper = Top;
    type Report = Infallible;
    type Timer = ();
    type Work = Infallible;
    type Done = ();
    type Error = Infallible;

    fn on_event(
        &mut self,
        _: &mut LayerEnv<'_, Infallible>,
        event: StreamEvent,
    ) -> Result<Admit<StreamEvent>, Infallible> {
        match event {
            StreamEvent::Data(bytes) => {
                self.heard.extend_from_slice(&bytes);
                self.answer();
            }
            StreamEvent::Ended => self.ended_in = true,
            StreamEvent::Reset => self.reset = true,
            StreamEvent::Written(_) => {}
            StreamEvent::ReceiveReset(never) | StreamEvent::SendStopped(never) => match never {},
        }
        Ok(Admit::Taken)
    }

    fn on_command(
        &mut self,
        _: &mut LayerEnv<'_, Infallible>,
        command: Infallible,
    ) -> Result<Admit<Infallible>, Infallible> {
        match command {}
    }

    fn take_command(&mut self, _: &mut LayerEnv<'_, Infallible>) -> Option<StreamCommand> {
        if let Some(ask) = self.ask.take() {
            self.out = ask;
        }
        if !self.out.is_empty() {
            return Some(StreamCommand::Write(Chunk::unpaid(std::mem::take(
                &mut self.out,
            ))));
        }
        if self.answered && !self.ended_out {
            self.ended_out = true;
            return Some(StreamCommand::End);
        }
        None
    }

    fn take_event(&mut self, _env: &mut fictionet::stdlib::layer::Env<'_, Self::Report, Self::Timer>) -> Option<Infallible> {
        None
    }

    /// A client keeps its connection, so the test reads what it heard. A
    /// server is done once both sides ended.
    fn is_terminal(&self) -> bool {
        self.reset || (self.answers && self.ended_out && self.ended_in)
    }
}

/// What the server's program listens with.
struct Site {
    node: BudgetId,
    queue_node: Option<BudgetId>,
    /// Its say in each handshake, its own, if it has one.
    answer: Option<Says>,
    /// Its backlog, and whether a SYN past it gets a RST.
    backlog: usize,
    reset_full_queue: bool,
    cookies: Option<&'static dyn crate::stdlib::network::tcp::SynCookies>,
}

impl Listener for Site {
    type Connection = ();
    type Stack = Http;
    type Transport = fictionet::stdlib::network::tcp::TcpLayer<Self::Segments>;
    type Factory = fictionet::stdlib::network::tcp::Native;
    fn factory(&self) -> Self::Factory {
        fictionet::stdlib::network::tcp::Native
    }
    type Segments = Answered<Stamp, fictionet::stdlib::services::tls::AtOnce<tcp::Reply<Stamp>>>;
    type Wake = ();

    fn stack(&self, _: &Flow) -> Option<(Http, (), ())> {
        Some((Http::new(None), (), ()))
    }

    fn node(&self) -> Option<BudgetId> {
        Some(self.node)
    }

    fn queue_node(&self) -> Option<BudgetId> {
        self.queue_node
    }

    fn backlog(&self) -> usize {
        self.backlog
    }

    fn settings(&self) -> Settings {
        Settings {
            reset_full_queue: self.reset_full_queue,
            cookies: self.cookies,
            ..Settings::default()
        }
    }
}

/// How the server's program listens.
#[derive(Clone, Copy)]
struct Listening {
    /// The listener's backlog, and whether a SYN past it gets a RST.
    backlog: usize,
    reset_full_queue: bool,
    cookies: Option<&'static dyn crate::stdlib::network::tcp::SynCookies>,
    /// Whether the program takes the connections it is rung for.
    takes: bool,
    /// The limit of a node of its own for its inbox, which then holds
    /// nothing but rings, if it has one.
    rings: Option<usize>,
}

impl Default for Listening {
    fn default() -> Listening {
        Listening {
            backlog: 16,
            reset_full_queue: false,
            cookies: None,
            takes: true,
            rings: None,
        }
    }
}

/// The world's state: the network, the listeners, and what the test reads.
struct Web {
    network: NetState,
    listeners: Table<Port, Listened<Site>>,
    server: MachineId,
    client: MachineId,
    /// The post end of the cable's inbox, once the cable made it.
    to_cable: Option<LinkEnd>,
    /// The client's connection, once it is open.
    client_proc: Option<ProcId>,
    /// The connections the program took.
    accepted: Vec<Accepted>,
    /// What came back on the cable for no connection of the client.
    stray: Vec<Packet>,
    /// Everything that came back on the cable, for a connection of the
    /// client or not.
    returned: Vec<Packet>,
    /// The datagrams the server's UDP socket received.
    received: Vec<Packet>,
    /// The node of the program that listens last, and the end that holds
    /// its port.
    program: Option<(BudgetId, LinkEnd)>,
    program_proc: Option<ProcId>,
    /// The say in each handshake the program listens with, until it
    /// listens, if it has one.
    answer: Option<Says>,
    /// How the program listens.
    listening: Listening,
}

impl Network for Web {
    type Connection = ();
    fn network(&mut self) -> &mut NetState {
        &mut self.network
    }
}

impl Listeners<Site> for Web {
    fn listeners(&mut self) -> &mut Table<Port, Listened<Site>> {
        &mut self.listeners
    }
}

/// Each listener's answer is its own.
impl Answers for Web {
    type Answer = Says;

    fn answer(&mut self, port: &Port) -> Option<&mut Says> {
        self.listening(port)?.answer.as_mut()
    }
}

impl Programs<Proc<Kinds>> for Web {
    fn start(env: &mut Env<'_, Web, Proc<Kinds>>, machine: MachineId) -> Option<Stream> {
        if machine != env.state().server {
            return None;
        }
        let places = 2 * env.state().listening.backlog * smoltcp::socket::tcp::PLACES;
        let node = env.child_budget(places + PROGRAM);
        env.spawn_in(
            node,
            Proc::Own(Own::Program {
                machine,
                node,
                inbox: None,
                port: None,
            }),
        );
        Some(Stream::new(Seed::from_u64(3)))
    }
}

/// The test's own procs.
enum Own {
    /// The server's program: it listens on [`WEB`], and takes each
    /// connection the machine accepts for it.
    Program {
        machine: MachineId,
        node: BudgetId,
        /// Its inbox's read end, and the end that holds its port.
        inbox: Option<LinkEnd>,
        port: Option<LinkEnd>,
    },
    /// The client's wire: what the client's connection posts to its inbox
    /// goes out on `end`, into the fabric, and what comes back on `end`
    /// goes to the client's connection.
    Cable {
        end: LinkEnd,
        inbox: Option<LinkEnd>,
    },
    /// Opens the client's connection to `port` on the server, then holds
    /// it: a proc's children end with it.
    Dial { port: u16, dialed: bool },
    /// Sends these packets out on the cable as they are, as a scanner or a
    /// pinging host would.
    Send(Vec<Packet>),
    /// A UDP socket on the server: it binds `port` to its inbox, and keeps
    /// each datagram that reaches it.
    Socket { port: u16, inbox: Option<LinkEnd> },
}

impl Step<Web, Proc<Kinds>> for Own {
    type Output = ();

    fn step(&mut self, env: &mut Env<'_, Web, Proc<Kinds>>) -> Poll<()> {
        match self {
            Own::Program {
                machine,
                node,
                inbox,
                port,
            } => {
                let web = Port {
                    machine: *machine,
                    protocol: Protocol::Tcp,
                    number: WEB,
                };
                let listening = env.state().listening;
                let _held = *inbox.get_or_insert_with(|| {
                    let queue_node = listening.rings.map(|limit| env.child_budget(limit));
                    let answer = env.state().answer.take();
                    let site = Site {
                        node: *node,
                        queue_node,
                        answer,
                        backlog: listening.backlog,
                        reset_full_queue: listening.reset_full_queue,
                        cookies: listening.cookies,
                    };
                    let Poll::Ready(held) = Listen::new(web, site).step(env) else {
                        unreachable!("a listen is done at once")
                    };
                    let held = held.expect("port 80 is free");
                    let owner = env.id();
                    env.state().program_proc = Some(owner);
                    env.state().program = Some((*node, held));
                    *port = Some(held);
                    held
                });
                if listening.takes {
                    while let Poll::Ready(Some((accepted, ()))) = TakeAccepted::new(web).step(env) {
                        env.state().accepted.push(accepted);
                    }
                }
                Poll::Pending
            }
            Own::Cable { end, inbox } => {
                let read = *inbox.get_or_insert_with(|| {
                    let (read, post) = env.inbox(None);
                    env.state().to_cable = Some(post);
                    read
                });
                while let Ok(Some(packet)) = env.recv(read) {
                    let _ = env.send(*end, packet);
                }
                let client = env.state().client;
                while let Ok(Some(packet)) = env.recv(*end) {
                    env.state().returned.push(packet.clone());
                    match flow_to(client, &packet)
                        .and_then(|flow| env.state().network().connection(&flow))
                    {
                        Some(to) => {
                            let _ = env.send(to, packet);
                        }
                        None => env.state().stray.push(packet),
                    }
                }
                Poll::Pending
            }
            Own::Socket { port, inbox } => {
                let read = *inbox.get_or_insert_with(|| {
                    let (read, post) = env.inbox(None);
                    let port = Port {
                        machine: env.state().server,
                        protocol: Protocol::Udp,
                        number: *port,
                    };
                    env.state()
                        .network()
                        .bind(port, post)
                        .expect("the port is free");
                    read
                });
                while let Ok(Some(datagram)) = env.recv(read) {
                    env.state().received.push(datagram);
                }
                Poll::Pending
            }
            Own::Send(packets) => {
                let to = env.state().to_cable.expect("the cable made its inbox");
                for packet in packets.drain(..) {
                    env.send(to, packet)
                        .expect("the cable's inbox has no limit");
                }
                Poll::Ready(())
            }
            Own::Dial { port, dialed } => {
                if *dialed {
                    return Poll::Pending;
                }
                *dialed = true;
                let local = SocketAddr::new(CLIENT, 40_000);
                let remote = SocketAddr::new(SERVER, *port);
                let sequences = Sequences::new(&mut Stream::new(Seed::from_u64(5)));
                let (budget, pool) = own_blocks();
                let mut socket = new_socket(BUFFER, &budget, &pool)
                    .unwrap()
                    .with_options(None);
                let mut cx = sequences.context(CLIENT, env.now());
                socket
                    .connect(&mut cx, remote, local)
                    .expect("a new socket connects");
                let client = env.state().client;
                let parts = Parts {
                    socket,
                    sequences,

                    flow: Flow {
                        port: Port {
                            machine: client,
                            protocol: Protocol::Tcp,
                            number: local.port(),
                        },
                        local: CLIENT,
                        remote,
                    },
                    to_net: env.state().to_cable.expect("the cable made its inbox"),
                    ecn: false,
                    settings: Settings::default(),
                    wire: Wire::default(),
                    stack: Http::client("/hello"),
                    entropy: Stream::new(Seed::from_u64(6)),
                    budget,
                    handshaking: None,
                };
                let node = env.child_budget(PROGRAM);
                let id = open(env, node, ROOM, parts, ()).expect("the client's flow is free");
                env.state().client_proc = Some(id);
                Poll::Pending
            }
        }
    }
}

/// The flow of a TCP segment on `machine`, by its destination.
fn flow_to(machine: MachineId, packet: &Packet) -> Option<Flow> {
    let ip = Header::parse_whole(packet)?;
    if ip.protocol != protocol::TCP {
        return None;
    }
    let t = packet.get(ip.payload)?;
    Some(Flow {
        port: Port {
            machine,
            protocol: Protocol::Tcp,
            number: u16::from_be_bytes([t[2], t[3]]),
        },
        local: ip.dst,
        remote: SocketAddr::new(ip.src, u16::from_be_bytes([t[0], t[1]])),
    })
}

/// A TCP segment from `from` to `to` with sequence number `seq` and
/// `flags`, and no data.
fn segment(from: SocketAddr, to: SocketAddr, seq: u32, flags: u8) -> Packet {
    acking(from, to, seq, 0, flags)
}

/// A TCP segment from `from` to `to` with sequence number `seq`,
/// acknowledgment number `ack` and `flags`, and no data.
fn acking(from: SocketAddr, to: SocketAddr, seq: u32, ack: u32, flags: u8) -> Packet {
    let mut t = [0; 20];
    t[0..2].copy_from_slice(&from.port().to_be_bytes());
    t[2..4].copy_from_slice(&to.port().to_be_bytes());
    t[4..8].copy_from_slice(&seq.to_be_bytes());
    t[8..12].copy_from_slice(&ack.to_be_bytes());
    t[12] = 5 << 4;
    t[13] = flags;
    t[14..16].copy_from_slice(&1024u16.to_be_bytes());
    let sum = ip::transport_checksum(from.ip(), to.ip(), protocol::TCP, &t);
    t[16..18].copy_from_slice(&sum.to_be_bytes());
    ip::packet(from.ip(), to.ip(), protocol::TCP, &t)
}

/// An ICMP echo request from `from` to `to`, over their family.
fn ping(from: IpAddr, to: IpAddr) -> Packet {
    let mut icmp = vec![8, 0, 0, 0, 0, 1, 0, 1, b'p', b'i', b'n', b'g'];
    let (proto, sum) = if to.is_ipv4() {
        (protocol::ICMP, ip::checksum(&icmp))
    } else {
        icmp[0] = 128;
        (
            protocol::ICMPV6,
            ip::transport_checksum(from, to, protocol::ICMPV6, &icmp),
        )
    };
    icmp[2..4].copy_from_slice(&sum.to_be_bytes());
    ip::packet(from, to, proto, &icmp)
}

/// A UDP datagram from `from` to `to`.
fn datagram(from: SocketAddr, to: SocketAddr) -> Packet {
    let mut u = vec![0; 8];
    u.extend_from_slice(b"hello");
    u[0..2].copy_from_slice(&from.port().to_be_bytes());
    u[2..4].copy_from_slice(&to.port().to_be_bytes());
    let len = u.len() as u16;
    u[4..6].copy_from_slice(&len.to_be_bytes());
    let sum = ip::transport_checksum(from.ip(), to.ip(), protocol::UDP, &u);
    u[6..8].copy_from_slice(&sum.to_be_bytes());
    ip::packet(from.ip(), to.ip(), protocol::UDP, &u)
}

/// The type and code of each ICMP or ICMPv6 message among `packets` that
/// came from `from`.
fn icmp_from(packets: &[Packet], from: IpAddr) -> Vec<(u8, u8)> {
    packets
        .iter()
        .filter_map(|packet| {
            let ip = Header::parse_whole(packet)?;
            let icmp = matches!(ip.protocol, protocol::ICMP | protocol::ICMPV6);
            let t = packet.get(ip.payload)?;
            (icmp && ip.src == from).then(|| (t[0], t[1]))
        })
        .collect()
}

/// The procs of the world: its own, connections running [`Http`], and a
/// fabric whose machines are [`EndHost`]s.
struct Kinds;

impl Procs for Kinds {
    type Own = Own;
    type Stack = Http;
    type Transport = fictionet::stdlib::network::tcp::TcpLayer<Self::Segments>;
    type Factory = fictionet::stdlib::network::tcp::Native;
    type Segments = Answered<Stamp, fictionet::stdlib::services::tls::AtOnce<tcp::Reply<Stamp>>>;
    type Wake = ();
    type Socket = NoStack<Datagrams<SocketAddr>>;
    type Element = fictionet::stdlib::network::net::Elem;
    type Machine = EndHost<Site>;
}

/// A world with the server's machine on a router, at [`SERVER`] and
/// [`SERVER6`], and the client's cable as the router's fallback, run until
/// the server's program listens.
fn site() -> World<Web, Proc<Kinds>> {
    answering(None)
}

/// The world of [`site`], whose program listens with `answer`.
fn answering(answer: Option<Says>) -> World<Web, Proc<Kinds>> {
    world(answer, Listening::default())
}

/// The world of [`site`], whose program listens as `listening` says.
fn listening(listening: Listening) -> World<Web, Proc<Kinds>> {
    world(None, listening)
}

/// The world of [`site`], whose program listens with `answer`, as
/// `listening` says.
fn world(answer: Option<Says>, listening: Listening) -> World<Web, Proc<Kinds>> {
    let mut network = NetState::default();
    let (server, client) = (network.add_machine(), network.add_machine());
    let mut world = World::new(Web {
        network,
        listeners: Table::default(),
        server,
        client,
        to_cable: None,
        client_proc: None,
        accepted: Vec::new(),
        stray: Vec::new(),
        returned: Vec::new(),
        received: Vec::new(),
        program: None,
        program_proc: None,
        answer,
        listening,
    });
    let (wired, end) = world.link(None);
    let cable = world.spawn(None, Proc::Own(Own::Cable { end, inbox: None }));
    world.give(end, cable);
    let mut net = Fabric::new();
    let router = net.add(Router::new());
    assert!(net.attach(
        server,
        router,
        Role::Route(vec![
            "10.0.0.2/32".parse().unwrap(),
            "fd00::2/128".parse().unwrap()
        ])
    ));
    assert!(net.plug(router, wired, Role::Fallback));
    start(&mut world, net);
    assert_eq!(world.step(world.now()), Ok(Turn::Settled));
    world
}

/// Sends `packets` out on the cable of `world`, and runs it for a second.
fn send(world: &mut World<Web, Proc<Kinds>>, packets: Vec<Packet>) {
    world.spawn(None, Proc::Own(Own::Send(packets)));
    let until = world.now() + Duration::from_secs(1);
    run_until(world, until);
}

/// A world whose client dials `port` on the server, run for a second.
fn dial(port: u16) -> World<Web, Proc<Kinds>> {
    dial_into(site(), port)
}

/// `world`, whose client dials `port` on the server, run for a second.
fn dial_into(mut world: World<Web, Proc<Kinds>>, port: u16) -> World<Web, Proc<Kinds>> {
    world.spawn(
        None,
        Proc::Own(Own::Dial {
            port,
            dialed: false,
        }),
    );
    let until = world.now() + Duration::from_secs(1);
    run_until(&mut world, until);
    world
}

/// Steps `world` now and to each time it asks for, up to `until`.
fn run_until(world: &mut World<Web, Proc<Kinds>>, until: Instant) {
    assert_eq!(world.step(world.now()), Ok(Turn::Settled));
    while let Some(at) = world.deadline().filter(|&at| at <= until) {
        assert_eq!(world.step(at), Ok(Turn::Settled));
    }
}

/// The client's stack, while its connection lives.
fn client(world: &World<Web, Proc<Kinds>>) -> Option<&Http> {
    let id = world.state().client_proc.expect("the client dialed");
    match world.part(id)? {
        Proc::Connection(connection) => Some(connection.stack()),
        _ => unreachable!("the client is a connection"),
    }
}

#[test]
fn a_program_on_a_machine_answers_http_over_a_connection_the_machine_accepted() {
    let world = dial(WEB);
    let heard = &client(&world)
        .expect("the client keeps its connection")
        .heard;
    let response = http1::Response::parse_for(heard, "GET").expect("one whole HTTP response");
    assert_eq!(response.head.status, 200);
    assert_eq!(response.body, b"/hello");
    // The program took the one connection the machine accepted, from the
    // client, and its proc is the server's side.
    let accepted = &world.state().accepted;
    assert_eq!(accepted.len(), 1);
    assert_eq!(accepted[0].flow.remote, SocketAddr::new(CLIENT, 40_000));
    assert_eq!(accepted[0].flow.port.number, WEB);
    assert!(
        matches!(world.part(accepted[0].proc), Some(Proc::Connection(_))),
        "the record names the server's connection"
    );
}

#[test]
fn a_syn_for_a_port_no_program_listens_on_is_reset() {
    let world = dial(WEB + 1);
    // A connection that is reset is over at once. Without the RST the
    // client would wait for its SYN's answer far longer than the second
    // the world ran.
    assert!(
        client(&world).is_none(),
        "the client's connection was reset"
    );
    assert!(world.state().accepted.is_empty());
}

/// The flow on the server of a scanner's segments from `port` to [`WEB`].
fn scanned(world: &World<Web, Proc<Kinds>>, port: u16) -> Flow {
    Flow {
        port: Port {
            machine: world.state().server,
            protocol: Protocol::Tcp,
            number: WEB,
        },
        local: SERVER,
        remote: SocketAddr::new(SCANNER, port),
    }
}

#[test]
fn the_machine_answers_a_ping_over_each_family() {
    let mut world = site();
    send(
        &mut world,
        vec![
            ping(SCANNER, SERVER),
            ping("fd00::9".parse().unwrap(), SERVER6),
        ],
    );
    let stray = &world.state().stray;
    assert_eq!(icmp_from(stray, SERVER), [(0, 0)], "an echo reply");
    assert_eq!(
        icmp_from(stray, SERVER6),
        [(129, 0)],
        "an ICMPv6 echo reply"
    );
}

#[test]
fn a_datagram_for_a_closed_udp_port_gets_port_unreachable() {
    let mut world = site();
    let scanner6: IpAddr = "fd00::9".parse().unwrap();
    send(
        &mut world,
        vec![
            datagram(SocketAddr::new(SCANNER, 5000), SocketAddr::new(SERVER, 9)),
            datagram(SocketAddr::new(scanner6, 5000), SocketAddr::new(SERVER6, 9)),
        ],
    );
    let stray = &world.state().stray;
    assert_eq!(icmp_from(stray, SERVER), [(3, 3)], "port unreachable");
    assert_eq!(
        icmp_from(stray, SERVER6),
        [(1, 4)],
        "ICMPv6 port unreachable"
    );
}

#[test]
fn a_datagram_for_a_bound_udp_port_reaches_its_socket_and_a_closed_one_is_unreachable() {
    const DNS: u16 = 53;
    let mut world = site();
    world.spawn(
        None,
        Proc::Own(Own::Socket {
            port: DNS,
            inbox: None,
        }),
    );
    assert_eq!(world.step(world.now()), Ok(Turn::Settled));
    let scanner6: IpAddr = "fd00::9".parse().unwrap();
    send(
        &mut world,
        vec![
            datagram(SocketAddr::new(SCANNER, 5000), SocketAddr::new(SERVER, DNS)),
            datagram(
                SocketAddr::new(scanner6, 5000),
                SocketAddr::new(SERVER6, DNS),
            ),
            datagram(SocketAddr::new(SCANNER, 5000), SocketAddr::new(SERVER, 9)),
        ],
    );
    // The socket holds the port over both of the machine's addresses, and
    // each datagram for it arrives whole.
    let received: Vec<(IpAddr, IpAddr, Vec<u8>)> = world
        .state()
        .received
        .iter()
        .map(|packet| {
            let ip = Header::parse_whole(packet).expect("an IP packet");
            assert_eq!(ip.protocol, protocol::UDP);
            let udp = packet.get(ip.payload).expect("its payload");
            (ip.src, ip.dst, udp[8..].to_vec())
        })
        .collect();
    assert_eq!(
        received,
        [
            (SCANNER, SERVER, b"hello".to_vec()),
            (scanner6, SERVER6, b"hello".to_vec())
        ]
    );
    // Only the datagram for the closed port is answered.
    let stray = &world.state().stray;
    assert_eq!(icmp_from(stray, SERVER), [(3, 3)], "port unreachable");
    assert!(icmp_from(stray, SERVER6).is_empty());
}

#[test]
fn a_syn_scan_queues_nothing_and_its_half_open_connection_ends() {
    let mut world = site();
    let before = world.live();
    let from = SocketAddr::new(SCANNER, 50_000);
    send(
        &mut world,
        vec![segment(from, SocketAddr::new(SERVER, WEB), 1000, 0x02)],
    );
    let flow = scanned(&world, from.port());
    assert!(
        world.state().network.connection(&flow).is_some(),
        "the SYN opened a connection"
    );
    assert_eq!(world.live(), before + 1);
    assert!(
        world.state().accepted.is_empty(),
        "a connection whose handshake is not done is not accepted"
    );
    // The scanner never answers the SYN-ACK. The connection gives up by
    // its own timer, well within ten minutes.
    let until = world.now() + Duration::from_secs(600);
    run_until(&mut world, until);
    assert_eq!(world.state().network.connection(&flow), None);
    assert_eq!(world.live(), before);
    assert!(world.state().accepted.is_empty());
}

#[test]
fn a_syn_with_fin_opens_nothing_and_gets_no_answer() {
    let mut world = site();
    let before = world.live();
    let from = SocketAddr::new(SCANNER, 50_001);
    send(
        &mut world,
        vec![segment(from, SocketAddr::new(SERVER, WEB), 1000, 0x03)],
    );
    assert_eq!(
        world
            .state()
            .network
            .connection(&scanned(&world, from.port())),
        None
    );
    assert_eq!(world.live(), before);
    assert!(world.state().accepted.is_empty());
    assert!(world.state().stray.is_empty(), "the listener drops it");
}

#[test]
fn a_reset_in_syn_received_ends_the_connection_in_its_step() {
    let mut world = site();
    let before = world.live();
    let (from, to) = (
        SocketAddr::new(SCANNER, 50_002),
        SocketAddr::new(SERVER, WEB),
    );
    send(&mut world, vec![segment(from, to, 1000, 0x02)]);
    let flow = scanned(&world, from.port());
    assert!(world.state().network.connection(&flow).is_some());
    // The RST is in the window: the sequence number after the SYN's.
    world.spawn(
        None,
        Proc::Own(Own::Send(vec![segment(from, to, 1001, 0x04)])),
    );
    assert_eq!(world.step(world.now()), Ok(Turn::Settled));
    assert_eq!(
        world.state().network.connection(&flow),
        None,
        "the flow is given back"
    );
    assert_eq!(world.live(), before, "the connection's proc ended");
    assert!(world.state().accepted.is_empty());
}
