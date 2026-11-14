//! The TCP connection proc's charges under every order of what its network
//! does to its segments and of its node's room, each state reached in a
//! fork of the world it came from: a lab the explorer drives.
//!
//! The two sides of one connection, a talker and an echo, each a proc in a
//! node of its own under a shared parent, post their segments to the
//! network's inbox. The explorer decides the fate of the first segment on
//! the wire each move: delivered, dropped or delivered twice. It may also
//! let time pass, and take all the parent's room left, a few times a run,
//! or give it back.
//! Every move lets a tick pass. A wait lets time pass until a side's next
//! wake, as the ticks between change nothing but the clock: a side backing
//! off waits up to a minute between retransmissions, and a state for each
//! tick of that wait would make the lab's states more than the explorer
//! keeps. The explorer goes on from each state it comes back to in a fork of that
//! state's world, so every move after the first is made in a fork. After
//! every move each side's node counts exactly what its proc's charges and
//! its inbox hold, and what the proc draws on its own budget, its socket's
//! stores and its stack's bytes, is covered by its charges. Each stack keeps
//! what it hears in the chunks its socket handed up. Every chunk the
//! socket's stores keep, the side holds for its stack, or its stack keeps
//! is paid by that budget: bytes paid by another, such as a segment the
//! network wrote, would count against no limit of the side's. A side that
//! ended has its flow back and its node empty.
//!
//! Its sockets have no timestamp clock, whose segments carry times that
//! are not relative to now, so the key reads them relative to now.

use std::collections::VecDeque;
use std::convert::Infallible;
use std::net::{IpAddr, Ipv4Addr, SocketAddr};
use std::task::Poll;

use fictionet::stdlib::layer::{
    Admit, Audit, ByteStream, Chunk, Env as LayerEnv, Layer, StreamCommand, StreamEvent, Top,
};
use fictionet::stdlib::network::blocks::PacketBlocks;
use fictionet::stdlib::network::ip::Header;
use fictionet::stdlib::network::{Flow, MachineId, NetState, Network, Port, Protocol};
use fictionet::time::{Duration, Instant};
use fictionet::world::{
    Basis, BudgetId, Charge, Env, LinkEnd, Misstep, ProcId, Rebase, Step, Turn, World,
};
use fictionet::{Packet, Seed, Stream};
use fictionet_buf::Fork;
use smoltcp::socket::tcp::{self as stcp, State as TcpState};

use super::super::socket::{Sequences, unsmol};
use super::super::{NoSegments, Settings, SocketSettings, Wire};
use super::{ConnectionMutation, ConnectionProc, Parts, open_with, own_blocks};

/// The talker's address and port, and the echo's.
const TALKER: (IpAddr, u16) = (IpAddr::V4(Ipv4Addr::new(10, 0, 0, 1)), 40_000);
const ECHO: (IpAddr, u16) = (IpAddr::V4(Ipv4Addr::new(10, 0, 0, 2)), 7);
/// What the talker says, one message after the echo of the last: each one
/// segment, and two of them more than a squeeze leaves room for.
const SAID: [&[u8]; 2] = [&[1; 300], &[2; 300]];
/// Each socket's receive and send buffer.
const BUFFER: usize = 1024;
/// Both sockets' structural reservations, plus the same room for their
/// dynamically retained data, packets and application buffers.
const SHARED: usize = 2 * stcp::PLACES + 16 * 1024;
/// The room of each side's inbox.
const ROOM: usize = 4 * 1024;
/// The room of the network's inbox: one segment with a message, in its
/// block, so that a
/// side that posts a second in the same instant keeps it until the next.
const NET_ROOM: usize = fictionet::PACKET_COST + PacketBlocks::capacity(40 + 300);
/// How long one move of the explorer lets pass: a quarter of the least
/// retransmission timeout.
const TICK: Duration = Duration::from_millis(250);
/// How long a closed connection stays in TIME-WAIT, and how long one whose
/// stack is done waits in FIN-WAIT-2 for the peer's FIN: short, so that a
/// run reaches the end of both in a few moves.
const TIME_WAIT: Duration = Duration::from_secs(1);
const ORPHAN: Duration = Duration::from_secs(2);
/// How many segments the wire holds: the network takes no more off its
/// inbox while it holds this many, so the inbox fills and a side keeps
/// what it could not post.
const WIRE: usize = 2;
/// How many segments the explorer may deliver twice, and drop, in one run,
/// so that the runs it tries are finite: a connection retransmits for as
/// long as its segments are lost.
const DUPLICATES: u8 = 2;
const DROPS: u8 = 2;
/// How many times the explorer may squeeze in one run. A squeeze and an
/// ease each let a tick pass, so without a bound a run of them would step
/// through a side's backoff a tick at a time, as a wait does not.
const SQUEEZES: u8 = 2;

/// What a side of the test connection does.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Audit, Fork)]
enum Role {
    /// Says each of [`SAID`] once the echo of the one before is back, then
    /// ends its side.
    Talk,
    /// Echoes every byte, and ends its side when the peer does.
    Echo,
}

/// What a side heard, kept in the chunks its socket handed up, as a stack
/// that keeps what it reads keeps it: on the connection's own budget.
#[derive(Clone, Debug, Default, PartialEq, Eq, Audit, Fork)]
struct Heard(Vec<Chunk>);

impl Heard {
    /// The bytes heard.
    fn len(&self) -> usize {
        self.0.iter().map(Chunk::len).sum()
    }
}

/// Two sides that heard the same bytes, in chunks of the same lengths, go
/// on the same.
impl std::hash::Hash for Heard {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        for chunk in &self.0 {
            chunk[..].hash(state);
        }
    }
}

/// The stack above a side of the test connection. It is done once it has
/// ended its side and heard the peer's end, or a reset.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Audit, Fork)]
pub struct Peer {
    role: Role,
    /// Every byte heard, in the chunks it came in.
    heard: Heard,
    /// Bytes to send.
    out: Vec<u8>,
    /// A talker's next message, and whether it waits for its echo.
    next: usize,
    waiting: bool,
    ended_out: bool,
    ended_in: bool,
    reset: bool,
}

impl Peer {
    fn new(role: Role) -> Peer {
        Peer {
            role,
            heard: Heard::default(),
            out: Vec::new(),
            next: 0,
            waiting: false,
            ended_out: false,
            ended_in: false,
            reset: false,
        }
    }
}

/// A stack holds no time and no id.
impl Rebase for Peer {
    fn rebase(&mut self, _: &mut Basis) {}
}

impl Layer for Peer {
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
                if self.role == Role::Echo {
                    self.out.extend_from_slice(&bytes);
                }
                self.heard.0.push(bytes);
                if self.role == Role::Talk
                    && self.next < SAID.len()
                    && self.heard.len() == SAID[..=self.next].concat().len()
                {
                    self.next += 1;
                    self.waiting = false;
                }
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
        if self.role == Role::Talk && !self.waiting && self.next < SAID.len() {
            self.waiting = true;
            self.out.extend_from_slice(SAID[self.next]);
        }
        if !self.out.is_empty() {
            let bytes = std::mem::take(&mut self.out);
            return Some(StreamCommand::Write(Chunk::unpaid(bytes)));
        }
        let said_all = match self.role {
            Role::Talk => self.next == SAID.len(),
            Role::Echo => self.ended_in,
        };
        if said_all && !self.ended_out && !self.reset {
            self.ended_out = true;
            return Some(StreamCommand::End);
        }
        None
    }

    fn take_event(&mut self, _: &mut LayerEnv<'_, Self::Report, Self::Timer>) -> Option<Infallible> {
        None
    }

    fn is_terminal(&self) -> bool {
        self.reset || (self.ended_out && self.ended_in)
    }
}

/// What the explorer decides for the first segment on the wire.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Fork)]
pub enum Fate {
    /// It reaches the connection its flow names, if one has it.
    Deliver,
    /// It is lost.
    Drop,
    /// It reaches its connection twice, both copies at once.
    Duplicate,
}

/// The network the two sides are on, and what the explorer told it.
#[derive(Fork, PartialEq, Eq, Hash)]
pub struct Net {
    network: NetState,
    machines: [(IpAddr, MachineId); 2],
    /// The post end of the network's inbox, once it made it.
    to_net: Option<LinkEnd>,
    /// The segments posted to the network, first first.
    wire: VecDeque<Packet>,
    /// The fate of the first segment on the wire, for the network's next
    /// step.
    fate: Option<Fate>,
    /// How many more segments the explorer may deliver twice, and drop.
    duplicates: u8,
    drops: u8,
    /// Whether the squeezer holds all the shared node's room.
    squeezed: bool,
    /// How many more times the explorer may squeeze.
    squeezes: u8,
    /// The rule the sides' procs leave out, if any.
    mutation: Option<ConnectionMutation>,
    /// Each side: its flow, its proc and its node, once opened.
    sides: Vec<(Flow, ProcId, BudgetId)>,
}

impl Network for Net {
    type Connection = ();
    fn network(&mut self) -> &mut NetState {
        &mut self.network
    }
}

impl Rebase for Net {
    fn rebase(&mut self, basis: &mut Basis) {
        self.to_net.rebase(basis);
        for (_, proc, node) in &mut self.sides {
            proc.rebase(basis);
            node.rebase(basis);
        }
    }
}

/// The lab's procs.
#[derive(Fork, PartialEq, Eq, Hash)]
pub enum Part {
    /// The network. Its first step makes its inbox, of room for one
    /// segment, and the shared node, with the squeezer in it. From then on
    /// it takes one segment posted to it onto the wire each time it steps,
    /// and hands the first on as the explorer says, on its tick.
    Wire(Option<LinkEnd>),
    /// The squeezer, in the shared node. Its first step opens both sides
    /// of the connection, each in a node of its own under the shared one.
    /// From then on it takes all the room the shared node has left, or
    /// gives it back, as the explorer says, once a tick.
    Squeezer {
        /// Whether it opened the sides.
        opened: bool,
        /// What it holds of the shared node.
        held: Vec<Charge>,
    },
    /// One side.
    Side(ConnectionProc<Peer, NoSegments>),
}

impl From<ConnectionProc<Peer, NoSegments>> for Part {
    fn from(side: ConnectionProc<Peer, NoSegments>) -> Part {
        Part::Side(side)
    }
}

impl Rebase for Part {
    fn rebase(&mut self, basis: &mut Basis) {
        match self {
            Part::Wire(read) => read.rebase(basis),
            Part::Squeezer { held, .. } => held.rebase(basis),
            Part::Side(side) => side.rebase(basis),
        }
    }
}

/// The flow of a connection from `local` to `remote` on `machine`.
fn flow(machine: MachineId, local: SocketAddr, remote: SocketAddr) -> Flow {
    Flow {
        port: Port {
            machine,
            protocol: Protocol::Tcp,
            number: local.port(),
        },
        local: local.ip(),
        remote,
    }
}

/// The flow a segment on the wire is for, on the machine with its
/// destination address.
fn flow_of(packet: &Packet, machines: &[(IpAddr, MachineId)]) -> Option<Flow> {
    let ip = Header::parse_whole(packet)?;
    let (_, machine) = machines.iter().find(|(addr, _)| *addr == ip.dst)?;
    let t = packet.get(ip.payload)?;
    let local = SocketAddr::new(ip.dst, u16::from_be_bytes([*t.get(2)?, *t.get(3)?]));
    let remote = SocketAddr::new(ip.src, u16::from_be_bytes([*t.first()?, *t.get(1)?]));
    Some(flow(*machine, local, remote))
}

/// A socket of the lab, with no timestamp clock, no Nagle, and short
/// waits at its end, whose stores draw on `budget` and `pool`.
fn socket(
    budget: &fictionet::stdlib::layer::Budget,
    pool: &fictionet::stdlib::layer::Pool,
) -> stcp::Socket {
    let mut socket = stcp::Socket::<NoSegments>::new(BUFFER, BUFFER, budget.clone(), pool).unwrap();
    socket.set_nagle_enabled(false);
    socket.set_settings(SocketSettings {
        time_wait: smoltcp::time::Duration::from_millis(TIME_WAIT.as_millis() as u64),
        ..SocketSettings::default()
    });
    socket
}

/// Hands the segment `from` has to send, if any, to `to`, during the
/// handshake, where no segment has a reply sent at once.
fn hand_over(
    from: &mut stcp::Socket,
    from_cx: &mut smoltcp::iface::Context,
    to: &mut stcp::Socket,
    to_cx: &mut smoltcp::iface::Context,
) {
    let _ = from.dispatch(from_cx, stcp::DispatchMode::All, |_, (ip, tcp, _)| {
        assert!(to.accepts(to_cx, &ip, &tcp));
        let reply = to.process(to_cx, &ip, &tcp, &[], &Chunk::default());
        assert!(reply.is_none());
        Ok::<_, ()>(())
    });
}

/// Opens the talker and the echo, their handshake done at `now`, each in a
/// node of its own under the caller's, with the rule the lab takes out of
/// them, if any.
fn open_sides(env: &mut Env<'_, Net, Part>) {
    let to_net = env.state().to_net.expect("the network made its inbox");
    let mutation = env.state().mutation;
    let [(_, talker_machine), (_, echo_machine)] = env.state().machines;
    let now = env.now();
    let sequences = Sequences::new(&mut Stream::new(Seed::from_u64(7)));
    let talker = SocketAddr::new(TALKER.0, TALKER.1);
    let echo = SocketAddr::new(ECHO.0, ECHO.1);
    let (talker_blocks, echo_blocks) = (own_blocks(), own_blocks());
    let mut talker_socket = socket(&talker_blocks.0, &talker_blocks.1);
    let mut echo_socket = socket(&echo_blocks.0, &echo_blocks.1);
    let mut talker_cx = sequences.context(talker.ip(), now);
    let mut echo_cx = sequences.context(echo.ip(), now);
    echo_socket
        .listen(echo.port())
        .expect("a port to listen on");
    (talker_socket.connect(&mut talker_cx, echo, talker)).expect("an address to connect to");
    // SYN, SYN-ACK, ACK.
    for _ in 0..3 {
        hand_over(
            &mut talker_socket,
            &mut talker_cx,
            &mut echo_socket,
            &mut echo_cx,
        );
        hand_over(
            &mut echo_socket,
            &mut echo_cx,
            &mut talker_socket,
            &mut talker_cx,
        );
    }
    assert_eq!(talker_socket.state(), TcpState::Established);
    assert_eq!(echo_socket.state(), TcpState::Established);
    let sides = [
        (
            talker_socket,
            talker_blocks.0,
            (talker, echo),
            talker_machine,
            Role::Talk,
        ),
        (
            echo_socket,
            echo_blocks.0,
            (echo, talker),
            echo_machine,
            Role::Echo,
        ),
    ];
    for (socket, budget, (local, remote), machine, role) in sides {
        let at = flow(machine, local, remote);
        let parts = Parts {
            socket,
            sequences: sequences.clone(),

            flow: at,
            to_net,
            ecn: false,
            settings: Settings {
                orphan_timeout: ORPHAN,
                ..Settings::default()
            },
            wire: Wire::default(),
            stack: Peer::new(role),
            entropy: Stream::new(Seed::from_u64(u64::from(local.port()))),
            budget,
            handshaking: None,
        };
        let node = env.child_budget(SHARED);
        let id = open_with(env, node, ROOM, at, |from_net, post, now| {
            let mut side = ConnectionProc::new(parts, (), from_net, post, now);
            side.0.mutation = mutation;
            side.0.transport.repay = mutation != Some(ConnectionMutation::NoRepay);
            side
        })
        .expect("the lab's flows are free");
        env.state().sides.push((at, id, node));
    }
}

impl Step<Net, Part> for Part {
    type Output = ();

    fn step(&mut self, env: &mut Env<'_, Net, Part>) -> Poll<()> {
        let tick = env.now() + TICK;
        match self {
            Part::Wire(read) => {
                let read = match *read {
                    Some(read) => read,
                    None => {
                        let (made, post) = env.inbox(Some(NET_ROOM));
                        env.state().to_net = Some(post);
                        let shared = env.child_budget(SHARED);
                        let squeezer = Part::Squeezer {
                            opened: false,
                            held: Vec::new(),
                        };
                        env.spawn_in(shared, squeezer);
                        *read = Some(made);
                        made
                    }
                };
                // One segment each step, while the wire has room for it: a
                // burst waits in the inbox, and past its room, in the sides
                // that posted it.
                if env.state().wire.len() < WIRE
                    && let Ok(Some(packet)) = env.recv(read)
                {
                    env.state().wire.push_back(packet);
                }
                let net = env.state();
                if let Some(fate) = net.fate.take()
                    && let Some(first) = net.wire.pop_front()
                {
                    let delivered = match fate {
                        Fate::Drop => vec![],
                        Fate::Deliver => vec![first],
                        Fate::Duplicate => vec![first.fork(), first],
                    };
                    let posts: Vec<(LinkEnd, Packet)> = (delivered.into_iter())
                        .filter_map(|packet| {
                            let to = flow_of(&packet, &net.machines)?;
                            Some((net.network.connection(&to)?, packet))
                        })
                        .collect();
                    for (post, packet) in posts {
                        // A segment its side has no room for is lost, and
                        // sent again.
                        let _ = env.send(post, packet);
                    }
                }
                env.wake_at(tick).expect("a tick is later than now");
                Poll::Pending
            }
            Part::Squeezer { opened, held } => {
                if !*opened {
                    *opened = true;
                    open_sides(env);
                }
                let squeezed = env.state().squeezed;
                if squeezed && held.is_empty() {
                    // Every byte of room the shared node has left, taken in
                    // charges of falling sizes, so that no growth fits.
                    let mut size = SHARED;
                    while size > 0 {
                        match env.charge(size) {
                            Some(charge) => held.push(charge),
                            None => size /= 2,
                        }
                    }
                }
                if !squeezed {
                    held.drain(..).for_each(|charge| env.release(charge));
                }
                env.wake_at(tick).expect("a tick is later than now");
                Poll::Pending
            }
            Part::Side(side) => side.step(env),
        }
    }

    fn cancel(self, env: &mut Env<'_, Net, Part>) {
        match self {
            Part::Squeezer { held, .. } => held.into_iter().for_each(|charge| env.release(charge)),
            Part::Side(side) => side.cancel(env),
            Part::Wire(_) => {}
        }
    }
}

/// The lab: the two sides, with the rule `mutation` takes out of their
/// procs, if any.
pub struct Lab {
    /// The rule taken out, for a control.
    pub mutation: Option<ConnectionMutation>,
}

/// One state of the lab: its world.
pub struct LabState {
    /// The world.
    pub world: World<Net, Part>,
    /// The proc the world ended for a misstep, if one did, and its misstep.
    misstep: Option<(ProcId, Misstep)>,
}

impl LabState {
    /// Notes how a step of the world ended.
    fn note(&mut self, turn: Turn) {
        if let Turn::Ended(id, misstep) = turn {
            self.misstep.get_or_insert((id, misstep));
        }
    }

    /// A copy of the state that goes on as it would: a fork of its world.
    pub fn fork(&self) -> LabState {
        LabState {
            world: self.world.fork(),
            misstep: self.misstep,
        }
    }
}

/// One move of the explorer.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Move {
    /// The first segment on the wire meets this fate, and a tick passes.
    Fate(Fate),
    /// Ticks pass until a side's next wake, or until a segment reaches the
    /// wire; one tick when no side waits for a time.
    Wait,
    /// The squeezer takes all the room the shared node has left, and a
    /// tick passes. A run squeezes at most [`SQUEEZES`] times.
    Squeeze,
    /// The squeezer gives it back, and a tick passes.
    Ease,
}

/// The earliest time something of a side's comes due: a wake it asked
/// for, or its socket's timer, which a side whose segments wait for room
/// asks no wake for. Until then only the clock moves.
fn next_wake(world: &World<Net, Part>) -> Option<Instant> {
    let now = world.now();
    let sides = &world.state().sides;
    let wakes = (world.view().procs())
        .filter(|proc| sides.iter().any(|&(_, id, _)| id == proc.id))
        .filter_map(|proc| proc.wake);
    let timers = (sides.iter())
        .filter_map(|&(_, id, _)| match world.part(id) {
            Some(Part::Side(side)) => side.0.transport.socket.timer_at(),
            _ => None,
        })
        .map(unsmol);
    wakes.chain(timers).filter(|&at| at > now).min()
}

/// What the lab found wrong.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Violation {
    /// A proc misstepped, and the world ended it.
    Misstep(Misstep),
    /// A side's node counts other than its proc's charges and its inbox.
    Tracks {
        /// The side's local port.
        port: u16,
        /// What its node counts.
        counted: usize,
        /// What its charges stand for.
        charged: usize,
        /// What its inbox holds.
        queued: usize,
    },
    /// A side's proc draws more on its own budget than its charges stand
    /// for.
    Uncovered {
        /// The side's local port.
        port: u16,
        /// What it draws on its own budget.
        drawn: usize,
        /// What its charges stand for.
        charged: usize,
    },
    /// A chunk a side's socket keeps, or holds for its stack, is paid by a
    /// budget other than the side's own, so its node does not count it.
    Unpaid {
        /// The side's local port.
        port: u16,
        /// The chunk's bytes.
        len: usize,
    },
    /// A side's proc ended and left its flow held or its node counting.
    Left {
        /// The side's local port.
        port: u16,
        /// What its node still counts.
        counted: usize,
        /// Whether its flow is still held.
        held: bool,
    },
}

impl Lab {
    /// The lab's world, its network and both sides open.
    pub fn start(&self) -> LabState {
        let mut network = NetState::default();
        let machines = [
            (TALKER.0, network.add_machine()),
            (ECHO.0, network.add_machine()),
        ];
        let mut world = World::new(Net {
            network,
            machines,
            to_net: None,
            wire: VecDeque::new(),
            fate: None,
            duplicates: DUPLICATES,
            drops: DROPS,
            squeezed: false,
            squeezes: SQUEEZES,
            mutation: self.mutation,
            sides: Vec::new(),
        });
        world.spawn(None, Part::Wire(None));
        let turn = world
            .step(world.now())
            .expect("the clock stands at its start");
        let mut state = LabState {
            world,
            misstep: None,
        };
        state.note(turn);
        state
    }

    /// What the explorer may do in `state`.
    pub fn moves(&self, state: &LabState, out: &mut Vec<Move>) {
        let net = state.world.state();
        if !net.wire.is_empty() {
            out.push(Move::Fate(Fate::Deliver));
            if net.drops > 0 {
                out.push(Move::Fate(Fate::Drop));
            }
            if net.duplicates > 0 {
                out.push(Move::Fate(Fate::Duplicate));
            }
        }
        out.push(Move::Wait);
        if net.squeezed {
            out.push(Move::Ease);
        } else if net.squeezes > 0 {
            out.push(Move::Squeeze);
        }
    }

    /// Makes `choice` in `state`.
    pub fn apply(&self, state: &mut LabState, choice: Move) {
        let net = state.world.state_mut();
        match choice {
            Move::Fate(fate) => {
                match fate {
                    Fate::Duplicate => net.duplicates -= 1,
                    Fate::Drop => net.drops -= 1,
                    Fate::Deliver => {}
                }
                net.fate = Some(fate);
            }
            Move::Wait => {}
            Move::Squeeze => {
                net.squeezes -= 1;
                net.squeezed = true;
            }
            Move::Ease => net.squeezed = false,
        }
        // A wait goes on, tick by tick, until a side's wake comes or a
        // segment reaches the wire: in the ticks between, only time moves.
        let until = match choice {
            Move::Wait => next_wake(&state.world),
            _ => None,
        };
        loop {
            let wire = state.world.state().wire.len();
            let tick = state.world.now() + TICK;
            let turn = state.world.step(tick).expect("time moves on");
            state.note(turn);
            let moved = state.misstep.is_some() || state.world.state().wire.len() != wire;
            if moved || until.is_none_or(|at| at <= tick) {
                break;
            }
        }
    }

    /// Whether `state` keeps the rules: each side's node counts what its
    /// proc's charges and its inbox hold, its charges cover what it draws
    /// on its own budget, and that budget pays for every chunk its socket
    /// keeps and it holds for its stack; a side that ended left nothing
    /// behind.
    pub fn check(&self, state: &LabState) -> Result<(), Violation> {
        if let Some((_, misstep)) = state.misstep {
            return Err(Violation::Misstep(misstep));
        }
        let world = &state.world;
        let view = world.view();
        let counted = |node: BudgetId| view.nodes().find(|n| n.id == node).map_or(0, |n| n.used);
        for &(at, id, node) in &world.state().sides {
            let port = at.port.number;
            match world.part(id) {
                Some(Part::Side(side)) => {
                    let c = &*side.0;
                    let queued = view
                        .links()
                        .flat_map(|link| link.ends)
                        .find(|end| end.end == Some(c.from_net))
                        .map_or(0, |end| end.held);
                    let charged = c.charges.bytes();
                    let counted = counted(node);
                    if counted != charged + queued {
                        return Err(Violation::Tracks {
                            port,
                            counted,
                            charged,
                            queued,
                        });
                    }
                    let drawn = c.budget.used();
                    if drawn > charged {
                        return Err(Violation::Uncovered {
                            port,
                            drawn,
                            charged,
                        });
                    }
                    let up = match &c.up {
                        Some(StreamEvent::Data(chunk)) => Some(chunk),
                        _ => None,
                    };
                    let heard = c.stack.heard.0.iter();
                    let mut held = c.transport.socket.stored().chain(up).chain(heard);
                    if let Some(chunk) = held.find(|chunk| !chunk.is_paid_by(&c.budget)) {
                        return Err(Violation::Unpaid {
                            port,
                            len: chunk.len(),
                        });
                    }
                }
                _ => {
                    let counted = counted(node);
                    let held = world.state().network.connection(&at).is_some();
                    if counted != 0 || held {
                        return Err(Violation::Left {
                            port,
                            counted,
                            held,
                        });
                    }
                }
            }
        }
        Ok(())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// With every segment held on the wire, the talker retransmits until
    /// the segments it cannot post fill its output, and from then on each
    /// wait brings the world back to the state it left, read from its now:
    /// the echo, which never wakes, is the same connection however long ago
    /// it last stepped or heard its peer, and the talker's timer, due with
    /// nowhere to send, is the same however long ago it came due. A key
    /// that read those times would make each wait a new state, and the
    /// explorer would never meet the end of the lab.
    #[test]
    fn a_world_that_only_waits_comes_back_to_its_state() {
        let lab = Lab { mutation: None };
        let mut state = lab.start();
        let mut before = state.world.rebased();
        // Far more waits than the backoff takes to reach its ceiling.
        for _ in 0..64 {
            lab.apply(&mut state, Move::Wait);
            lab.check(&state).expect("the lab keeps its rules");
            let after = state.world.rebased();
            if after == before {
                return;
            }
            before = after;
        }
        panic!("each wait made a state the world had not been in");
    }

    /// A side backing off waits ever longer between retransmissions. If a
    /// wait let one tick pass, each tick of those waits would be a state of
    /// its own, and the explorer would meet more states than it keeps
    /// before the lab's end.
    #[test]
    fn a_wait_lets_time_pass_until_a_side_wakes() {
        let lab = Lab { mutation: None };
        let mut state = lab.start();
        while state.world.state().wire.is_empty() {
            lab.apply(&mut state, Move::Wait);
        }
        // The talker's message is lost: it waits for its retransmission.
        lab.apply(&mut state, Move::Fate(Fate::Drop));
        let wake = next_wake(&state.world).expect("the talker waits to send again");
        assert!(
            wake > state.world.now() + TICK,
            "a wait of more than a tick"
        );
        lab.apply(&mut state, Move::Wait);
        assert!(state.world.now() >= wake, "the wait reached the wake");
        lab.check(&state).expect("the lab keeps its rules");
    }

    #[test]
    fn the_lab_carries_the_talk_to_its_end_when_every_segment_is_delivered() {
        let lab = Lab { mutation: None };
        let mut state = lab.start();
        assert_eq!(state.world.state().sides.len(), 2, "both sides open");
        let live = |state: &LabState| {
            (state.world.state().sides.iter()).any(|&(_, id, _)| state.world.part(id).is_some())
        };
        // A few seconds of moves: the talk, the closes, and TIME-WAIT.
        for _ in 0..64 {
            if !live(&state) {
                break;
            }
            let fate = match state.world.state().wire.is_empty() {
                true => Move::Wait,
                false => Move::Fate(Fate::Deliver),
            };
            lab.apply(&mut state, fate);
            lab.check(&state).expect("the lab keeps its rules");
        }
        assert!(!live(&state), "both sides ended");
        for &(flow, _, _) in &state.world.state().sides {
            assert_eq!(state.world.state().network.connection(&flow), None);
        }
    }

    /// A side that leaves the segments it takes paid by the network keeps
    /// the talker's message on a budget its node does not count, and the
    /// check finds it as soon as the message is delivered.
    #[test]
    fn a_side_that_keeps_bytes_the_network_pays_for_is_found() {
        let lab = Lab {
            mutation: Some(ConnectionMutation::NoRepay),
        };
        let mut state = lab.start();
        for _ in 0..16 {
            let fate = match state.world.state().wire.is_empty() {
                true => Move::Wait,
                false => Move::Fate(Fate::Deliver),
            };
            lab.apply(&mut state, fate);
            if let Err(violation) = lab.check(&state) {
                assert!(
                    matches!(violation, Violation::Unpaid { .. }),
                    "{violation:?}"
                );
                return;
            }
        }
        panic!("the check never found the bytes the network pays for");
    }
}
