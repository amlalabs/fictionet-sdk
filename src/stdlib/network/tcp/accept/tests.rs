//! A program on a machine in a world that forks: it listens, the machine
//! accepts a client's connection for it, and the connection answers an
//! HTTP request.

use std::convert::Infallible;
use std::net::{IpAddr, Ipv4Addr, SocketAddr};
use std::task::Poll;

use fictionet::stdlib::layer::{
    Admit, ByteStream, Datagrams, Env as LayerEnv, Layer, StreamCommand, StreamEvent, Top,
};
use fictionet::stdlib::network::net::{EndHost, Fabric, Listener, Programs, Role, Router, start};
use fictionet::stdlib::network::{
    Accepted, Flow, Listen, Listened, Listeners, MachineId, NetState, Network, Port, Protocol,
};
use fictionet::stdlib::protocols::http1::{self, Header as Field};
use fictionet::stdlib::web::Head;
use fictionet::stdlib::{NoStack, Proc, Procs};
use fictionet::time::{Duration, Instant};
use fictionet::world::{BudgetId, Env, LinkEnd, ProcId, Step, Turn, World};
use fictionet::{Chunk, Packet, Seed, Stream};
use fictionet_buf::Table;

use super::super::engine::{Sequences, new_socket};
use super::super::proc::{Parts, open, own_blocks};
use super::super::{BUFFER, NoSegments, Settings, Wire};
use super::ROOM;
use fictionet::SeededEntropy;
use fictionet::stdlib::network::ip::Header;

/// The client's address, and the server's.
const CLIENT: IpAddr = IpAddr::V4(Ipv4Addr::new(192, 0, 2, 1));
const SERVER: IpAddr = IpAddr::V4(Ipv4Addr::new(10, 0, 0, 2));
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

    fn take_event(&mut self) -> Option<Infallible> {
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
    post: LinkEnd,
}

impl Listener for Site {
    type Stack = Http;
    type Segments = NoSegments;

    fn stack(&self) -> Http {
        Http::new(None)
    }

    fn node(&self) -> BudgetId {
        self.node
    }

    fn post(&self) -> LinkEnd {
        self.post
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
}

impl Network for Web {
    fn network(&mut self) -> &mut NetState {
        &mut self.network
    }
}

impl Listeners<Site> for Web {
    fn listeners(&mut self) -> &mut Table<Port, Listened<Site>> {
        &mut self.listeners
    }
}

impl Programs<Proc<Kinds>> for Web {
    fn start(env: &mut Env<'_, Web, Proc<Kinds>>, machine: MachineId) -> Option<Stream> {
        if machine != env.state().server {
            return None;
        }
        let node = env.child_budget(PROGRAM);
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
                let read = *inbox.get_or_insert_with(|| {
                    let (read, post) = env.inbox(None);
                    let site = Site { node: *node, post };
                    let Poll::Ready(held) = Listen::new(web, site).step(env) else {
                        unreachable!("a listen is done at once")
                    };
                    *port = Some(held.expect("port 80 is free"));
                    read
                });
                while let Ok(Some(_ring)) = env.recv(read) {}
                while let Some(accepted) = env.state().network().take_accepted(&web) {
                    env.state().accepted.push(accepted);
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
                    if let Some(to) = flow_to(client, &packet)
                        .and_then(|flow| env.state().network().connection(&flow))
                    {
                        let _ = env.send(to, packet);
                    }
                }
                Poll::Pending
            }
            Own::Dial { port, dialed } => {
                if *dialed {
                    return Poll::Pending;
                }
                *dialed = true;
                let local = SocketAddr::new(CLIENT, 40_000);
                let remote = SocketAddr::new(SERVER, *port);
                let sequences = Sequences::new(&SeededEntropy::new(Seed::from_u64(5)));
                let (budget, pool) = own_blocks();
                let mut socket = new_socket(BUFFER, &budget, &pool).with_options(None);
                let mut cx = sequences.context(CLIENT, env.now());
                socket
                    .connect(&mut cx, remote, local)
                    .expect("a new socket connects");
                let client = env.state().client;
                let parts = Parts {
                    socket,
                    sequences,
                    local,
                    remote,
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
                };
                let node = env.child_budget(PROGRAM);
                let id = open(env, node, ROOM, parts).expect("the client's flow is free");
                env.state().client_proc = Some(id);
                Poll::Pending
            }
        }
    }
}

/// The flow of a TCP segment on `machine`, by its destination.
fn flow_to(machine: MachineId, packet: &Packet) -> Option<Flow> {
    let ip = Header::parse_whole(packet)?;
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

/// The procs of the world: its own, connections running [`Http`], and a
/// fabric whose machines are [`EndHost`]s.
struct Kinds;

impl Procs for Kinds {
    type Own = Own;
    type Stack = Http;
    type Segments = NoSegments;
    type Socket = NoStack<Datagrams<SocketAddr>>;
    type Element = fictionet::stdlib::network::net::Elem;
    type Machine = EndHost<Site>;
}

/// A world with the server's machine on a router, the client's cable as
/// the router's fallback, and the client dialing `port` on the server,
/// run for a second of its time.
fn dial(port: u16) -> World<Web, Proc<Kinds>> {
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
    });
    let (wired, end) = world.link(None);
    let cable = world.spawn(None, Proc::Own(Own::Cable { end, inbox: None }));
    world.give(end, cable);
    let mut net = Fabric::new();
    let router = net.add(Router::new());
    assert!(net.attach(
        server,
        router,
        Role::Route(vec!["10.0.0.2/32".parse().unwrap()])
    ));
    assert!(net.plug(router, wired, Role::Fallback));
    start(&mut world, net);
    assert_eq!(world.step(world.now()), Ok(Turn::Settled));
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
