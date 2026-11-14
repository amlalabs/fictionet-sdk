//! The UDP socket proc's charges under every order of what its network
//! does to its datagrams and of its node's room, each state reached in a
//! fork of the world it came from: a lab the explorer drives.
//!
//! Two socket procs, a talker and an echo, each in a node of its own under
//! a shared parent, post their datagrams to the network's inbox. The
//! explorer decides the fate of the first datagram on the wire each move:
//! delivered, dropped or delivered twice. It may also let time pass, and
//! take most of the parent's room or give it back. The explorer goes on
//! from each state it comes back to in a fork of that state's world, so
//! every move after the first is made in a fork. After
//! every move each socket's node counts exactly what its proc's charges and
//! its inbox hold, and the proc holds no more than its charges cover. A
//! socket that ended has its port back and its node empty.
//!
//! Separate timer cases check a memory wait and a broken socket with blocked
//! output. They observe each actual proc step, so a self-retry is detected
//! before it can prevent the world's turn from settling. The memory-wait case
//! exercises the existing independent layer-budget overshoot; it establishes
//! scheduling behavior, not admission of those layer allocations by the core.

use std::collections::VecDeque;
use std::convert::Infallible;
use std::hash::Hash;
use std::net::{IpAddr, Ipv4Addr, SocketAddr};
use std::task::Poll;

use fictionet::Packet;
use fictionet::Seed;
use fictionet::Stream;
use fictionet::stdlib::layer::{
    Admit, Audit, Budget, Chunk, Datagram, DatagramCommand, DatagramEvent, Datagrams,
    Env as LayerEnv, Layer, Top,
};
use fictionet::stdlib::network::blocks::PacketBlocks;
use fictionet::stdlib::network::ip::Header;
use fictionet::stdlib::network::{MachineId, NetState, Network, Port, Protocol};
use fictionet::time::Duration;
use fictionet::world::{
    Basis, BudgetId, Charge, Env, LinkEnd, Misstep, ProcId, Rebase, Step, Turn, World,
};
use fictionet_buf::Fork;

use super::super::wire;
use super::{Parts, SocketMutation, SocketProc, open_with};

/// The talker's address and port, and the echo's.
const TALKER: (IpAddr, u16) = (IpAddr::V4(Ipv4Addr::new(10, 0, 0, 1)), 40_000);
const ECHO: (IpAddr, u16) = (IpAddr::V4(Ipv4Addr::new(10, 0, 0, 2)), 7);
/// What the talker says, one datagram after the echo of the last: two of
/// 700 bytes, so that two packets of them do not fit what a squeeze leaves.
const SAID: [&[u8]; 2] = [&[1; 700], &[2; 700]];
/// The room in the node the two sockets share: a little more than either
/// holds at once.
const SHARED: usize = 16 * 1024;
/// The room of the network's inbox: one of the talker's datagrams, in its
/// block, so that a socket
/// that posts a second in the same instant keeps it until the next.
const NET_ROOM: usize = fictionet::PACKET_COST + PacketBlocks::capacity(20 + 8 + 700);
/// How long one move of the explorer lets pass.
const TICK: Duration = Duration::from_millis(1);

/// What a test socket does.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Audit, Fork)]
enum Role {
    /// Says each of [`SAID`] to the echo once the echo of the one before
    /// is back, asking to hear each was sent, then ends.
    Talk,
    /// Sends back every datagram to where it came from.
    Echo,
    /// Retains memory whose core admission will wait while its timer expires.
    Hoard,
    /// Fails with output still waiting at a full network inbox.
    Fail,
}

/// The stack above a test socket.
#[derive(Clone, Debug, PartialEq, Eq, Audit, Fork)]
pub struct Peer {
    role: Role,
    /// Datagrams to send: bytes, destination, and whether to hear it was
    /// sent.
    out: VecDeque<(Vec<u8>, SocketAddr, bool)>,
    /// The talker's next message, and whether it waits for an echo.
    next: usize,
    waiting: bool,
    ended: bool,
    /// How many more times the talker sends its message again, while it
    /// waits for its echo.
    resends: u8,
    held: Option<Chunk>,
}

impl std::hash::Hash for Peer {
    fn hash<H: std::hash::Hasher>(&self, state: &mut H) {
        (
            self.role,
            &self.out,
            self.next,
            self.waiting,
            self.ended,
            self.resends,
            self.held.as_ref().map(|chunk| &chunk[..]),
        )
            .hash(state);
    }
}

impl Peer {
    fn new(role: Role) -> Peer {
        Peer {
            role,
            out: VecDeque::new(),
            next: 0,
            waiting: false,
            ended: false,
            resends: 0,
            held: None,
        }
    }
}

/// A stack holds no time and no id.
impl Rebase for Peer {
    fn rebase(&mut self, _: &mut Basis) {}
}

impl Layer for Peer {
    type Lower = Datagrams<SocketAddr>;
    type Upper = Top;
    type Report = Infallible;
    type Timer = ();
    type Work = Infallible;
    type Done = ();
    type Error = ();

    fn on_event(
        &mut self,
        _: &mut LayerEnv<'_, Infallible>,
        event: DatagramEvent<SocketAddr>,
    ) -> Result<Admit<DatagramEvent<SocketAddr>>, ()> {
        if let DatagramEvent::Datagram(datagram) = event {
            match self.role {
                Role::Echo => {
                    let to = *datagram.meta();
                    self.out.push_back((datagram.payload().to_vec(), to, false));
                }
                Role::Talk if self.next < SAID.len() => {
                    self.next += 1;
                    self.waiting = false;
                }
                Role::Talk | Role::Hoard | Role::Fail => {}
            }
        }
        Ok(Admit::Taken)
    }

    fn on_command(
        &mut self,
        _: &mut LayerEnv<'_, Infallible>,
        command: Infallible,
    ) -> Result<Admit<Infallible>, ()> {
        match command {}
    }

    fn take_command(
        &mut self,
        env: &mut LayerEnv<'_, Infallible>,
    ) -> Option<DatagramCommand<SocketAddr>> {
        if self.role == Role::Hoard && self.held.is_none() {
            self.held =
                Some(Chunk::copy_of(env.budget(), &[0; 4096]).expect("the layer budget fits"));
            env.arm((), env.now() + TICK).expect("a future timer");
        }
        if self.role == Role::Fail && !self.waiting {
            self.waiting = true;
            env.arm((), env.now() + TICK).expect("a future timer");
            return Some(DatagramCommand::Send(Datagram::new(
                Chunk::unpaid(vec![1; 700]),
                SocketAddr::new(ECHO.0, ECHO.1),
            )));
        }
        if self.role == Role::Talk && !self.waiting && self.next < SAID.len() {
            self.waiting = true;
            self.resends = RESENDS;
            let echo = SocketAddr::new(ECHO.0, ECHO.1);
            self.out.push_back((SAID[self.next].to_vec(), echo, true));
            let _ = env.arm((), env.now() + TICK);
        }
        if let Some((bytes, to, completion)) = self.out.pop_front() {
            let datagram = Datagram::new(Chunk::unpaid(bytes), to);
            return Some(DatagramCommand::Send(match completion {
                true => datagram.with_completion(),
                false => datagram,
            }));
        }
        if self.role == Role::Talk && self.next == SAID.len() && !self.ended {
            self.ended = true;
            return Some(DatagramCommand::End);
        }
        None
    }

    /// The talker sends its message again while it waits for its echo, a
    /// tick after each sending, as many times as it has resends left.
    fn on_timer(&mut self, env: &mut LayerEnv<'_, Infallible>, (): ()) -> Result<(), ()> {
        if self.waiting && self.resends > 0 && self.next < SAID.len() {
            self.resends -= 1;
            let echo = SocketAddr::new(ECHO.0, ECHO.1);
            self.out.push_back((SAID[self.next].to_vec(), echo, false));
            let _ = env.arm((), env.now() + TICK);
        }
        Ok(())
    }

    fn advance(&mut self, _: &mut LayerEnv<'_, Infallible>) -> Result<bool, ()> {
        if self.role == Role::Fail && self.waiting {
            Err(())
        } else {
            Ok(false)
        }
    }

    fn take_event(
        &mut self,
        _env: &mut fictionet::stdlib::layer::Env<'_, Self::Report, Self::Timer>,
    ) -> Option<Infallible> {
        None
    }

    fn is_terminal(&self) -> bool {
        self.ended
    }
}

/// What the explorer decides for the first datagram on the wire.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Fork)]
pub enum Fate {
    /// It reaches the socket its port is bound to, if one is.
    Deliver,
    /// It is lost.
    Drop,
    /// It reaches its socket twice, both copies at once.
    Duplicate,
}

/// The network the two sockets are on, and what the explorer told it.
#[derive(Fork, PartialEq, Eq, Hash)]
pub struct Net {
    network: NetState,
    machines: [(IpAddr, MachineId); 2],
    /// The post end of the network's inbox, once it made it.
    to_net: Option<LinkEnd>,
    /// The datagrams posted to the network, first first.
    wire: VecDeque<Packet>,
    /// The fate of the first datagram on the wire, for the network's next
    /// step.
    fate: Option<Fate>,
    /// How many more datagrams the explorer may deliver twice.
    duplicates: u8,
    /// Whether the squeezer holds most of the shared node.
    squeezed: bool,
    /// The rule the sockets' procs leave out, if any.
    mutation: Option<SocketMutation>,
    case: Case,
    /// Each socket: its port, its proc and its node, once opened.
    sockets: Vec<(Port, ProcId, BudgetId)>,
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
        for (_, proc, node) in &mut self.sockets {
            proc.rebase(basis);
            node.rebase(basis);
        }
    }
}

/// The lab's procs.
#[derive(Fork, PartialEq, Eq, Hash)]
pub enum Part {
    /// The network. Its first step makes its inbox, of room for one
    /// datagram, and the shared node,
    /// with the squeezer in it. From then on it takes one datagram posted
    /// to it onto the wire each time it steps, and hands the first on as the
    /// explorer says, on its tick.
    Wire(Option<LinkEnd>),
    /// The squeezer, in the shared node. Its first step opens the two
    /// sockets, each in a node of its own under the shared one. From then
    /// on it takes all the room the shared node has left, or gives it back, as the
    /// explorer says, once a tick.
    Squeezer {
        /// Whether it opened the sockets.
        opened: bool,
        /// What it holds of the shared node.
        held: Vec<Charge>,
    },
    /// One socket.
    Socket(SocketProc<Peer>),
}

impl From<SocketProc<Peer>> for Part {
    fn from(socket: SocketProc<Peer>) -> Part {
        Part::Socket(socket)
    }
}

impl Rebase for Part {
    fn rebase(&mut self, basis: &mut Basis) {
        match self {
            Part::Wire(read) => read.rebase(basis),
            Part::Squeezer { held, .. } => held.rebase(basis),
            Part::Socket(socket) => socket.rebase(basis),
        }
    }
}

/// The port `number` of `machine`.
fn port(machine: MachineId, number: u16) -> Port {
    Port {
        machine,
        protocol: Protocol::Udp,
        number,
    }
}

/// The port a datagram on the wire is for, on the machine with its
/// destination address.
fn destination(packet: &Packet, machines: &[(IpAddr, MachineId)]) -> Option<Port> {
    let ip = Header::parse_whole(packet)?;
    let (_, machine) = machines.iter().find(|(addr, _)| *addr == ip.dst)?;
    let udp = wire::Datagram::parse(&packet[ip.payload])?;
    Some(port(*machine, udp.destination_port()))
}

/// Opens the talker and the echo, each in a node of its own under the
/// caller's, with the rule the lab takes out of them, if any.
fn open_sockets(env: &mut Env<'_, Net, Part>) {
    let to_net = env.state().to_net.expect("the network made its inbox");
    let mutation = env.state().mutation;
    let case = env.state().case;
    for ((addr, number), role) in [(TALKER, Role::Talk), (ECHO, Role::Echo)] {
        let (_, machine) = *env
            .state()
            .machines
            .iter()
            .find(|(a, _)| *a == addr)
            .expect("a machine of the lab");
        let at = port(machine, number);
        let parts = Parts {
            wake: (),
            budget: Budget::unlimited(),
            port: at,
            addr,
            to_net,
            stack: Peer::new(match case {
                Case::Traffic => role,
                Case::WaitingTimer => Role::Hoard,
                Case::BrokenTimer => Role::Fail,
            }),
            entropy: Stream::new(Seed::from_u64(u64::from(number))),
            ip_id: number,
        };
        let node = env.child_budget(if case == Case::WaitingTimer {
            1024
        } else {
            SHARED
        });
        let id = open_with(env, node, ROOM, at, |from_net, post| {
            let mut socket = SocketProc::new(parts, from_net, post);
            socket.0.mutation = mutation;
            socket
        })
        .expect("the lab's ports are free");
        env.state().sockets.push((at, id, node));
        if case != Case::Traffic {
            break;
        }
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
                        if env.state().case == Case::BrokenTimer {
                            env.send(
                                post,
                                Packet::new(vec![0; NET_ROOM - fictionet::PACKET_COST]),
                            )
                            .expect("the initially empty network queue fits its blocker");
                        }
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
                // One datagram each step, while the wire has room for it: a
                // burst waits in the inbox, and past its room, in the sockets
                // that posted it.
                if env.state().case != Case::BrokenTimer
                    && env.state().wire.len() < WIRE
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
                            let to = destination(&packet, &net.machines)?;
                            Some((net.network.receiver(&to)?, packet))
                        })
                        .collect();
                    for (post, packet) in posts {
                        // A datagram its socket has no room for is lost.
                        let _ = env.send(post, packet);
                    }
                }
                env.wake_at(tick).expect("a tick is later than now");
                Poll::Pending
            }
            Part::Squeezer { opened, held } => {
                if !*opened {
                    *opened = true;
                    open_sockets(env);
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
            Part::Socket(socket) => socket.step(env),
        }
    }

    fn cancel(self, env: &mut Env<'_, Net, Part>) {
        match self {
            Part::Squeezer { held, .. } => held.into_iter().for_each(|charge| env.release(charge)),
            Part::Socket(socket) => socket.cancel(env),
            Part::Wire(_) => {}
        }
    }
}

/// The native sockets of one case, with the rule `mutation` removes,
/// if any.
pub struct Lab {
    /// The rule taken out, for a control.
    pub mutation: Option<SocketMutation>,
    /// The traffic or timer boundary to explore.
    pub case: Case,
}

/// A production socket scheduling situation.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Fork)]
pub enum Case {
    /// Two sockets exchange datagrams under loss and memory pressure.
    Traffic,
    /// A layer's retained allocation waits for core room as its timer expires.
    WaitingTimer,
    /// A failed layer keeps a due timer while its packet waits for the network.
    BrokenTimer,
}

/// One state of the lab: its world.
pub struct LabState {
    /// The world.
    pub world: World<Net, Part>,
    /// The proc the world ended for a misstep, if one did, and its misstep.
    misstep: Option<(ProcId, Misstep)>,
    past_wake: bool,
    busy_broken: bool,
}

impl LabState {
    /// Notes how a step of the world ended.
    fn note(&mut self, turn: Turn) {
        if let Turn::Ended(id, misstep) = turn {
            self.misstep.get_or_insert((id, misstep));
        }
    }

    /// A scheduling error observed while stepping the production proc.
    pub fn scheduling_fault(&self) -> Option<Violation> {
        if self.past_wake {
            Some(Violation::PastWake)
        } else if self.busy_broken {
            Some(Violation::BusyWhenBroken)
        } else {
            None
        }
    }

    /// A copy of the state that goes on as it would: a fork of its world.
    pub fn fork(&self) -> LabState {
        LabState {
            world: self.world.fork(),
            misstep: self.misstep,
            past_wake: self.past_wake,
            busy_broken: self.busy_broken,
        }
    }
}

/// One move of the explorer.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Move {
    /// The first datagram on the wire meets this fate, and a tick passes.
    Fate(Fate),
    /// A tick passes.
    Wait,
    /// The squeezer takes all the room the shared node has left, and a tick
    /// passes.
    Squeeze,
    /// The squeezer gives it back, and a tick passes.
    Ease,
}

/// What the lab found wrong.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Violation {
    /// A socket tried to arm a timer that had already expired.
    PastWake,
    /// A broken socket retries without draining output or taking any work.
    BusyWhenBroken,
    /// A proc misstepped, and the world ended it.
    Misstep(Misstep),
    /// A socket's node counts other than its proc's charges and its inbox.
    Tracks {
        /// The socket's port number.
        port: u16,
        /// What its node counts.
        counted: usize,
        /// What its charges stand for.
        charged: usize,
        /// What its inbox holds.
        queued: usize,
    },
    /// A socket's proc holds more than its charges stand for.
    Uncovered {
        /// The socket's port number.
        port: u16,
        /// What it holds.
        holds: usize,
        /// What its charges stand for.
        charged: usize,
    },
    /// A socket's proc ended and left its port bound or its node counting.
    Left {
        /// The socket's port number.
        port: u16,
        /// What its node still counts.
        counted: usize,
        /// Whether its port is still bound.
        bound: bool,
    },
}

/// The room of each socket's inbox.
const ROOM: usize = 64 * 1024;

impl Lab {
    /// The lab's world with its network and the case's sockets open.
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
            squeezed: false,
            mutation: self.mutation,
            case: self.case,
            sockets: Vec::new(),
        });
        world.spawn(None, Part::Wire(None));
        let turn = world
            .step(world.now())
            .expect("the clock stands at its start");
        let mut state = LabState {
            world,
            misstep: None,
            past_wake: false,
            busy_broken: false,
        };
        state.note(turn);
        if self.case == Case::BrokenTimer {
            assert_eq!(state.world.state().sockets.len(), 1);
            let id = state.world.state().sockets[0].1;
            let Some(Part::Socket(socket)) = state.world.part(id) else {
                panic!("the broken socket must retain its blocked output");
            };
            assert!(socket.0.broken, "the fixture's layer must have failed");
            assert!(
                !socket.0.out.is_empty(),
                "the failed layer must have queued output"
            );
            assert!(
                socket.0.timers.next().is_some(),
                "the failed layer must keep its timer"
            );
            assert!(
                socket.0.charges.bytes() >= socket.0.holds(),
                "the failed socket is paid: {} charges, {} held",
                socket.0.charges.bytes(),
                socket.0.holds()
            );
        }
        state
    }

    /// What the explorer may do in `state`.
    pub fn moves(&self, state: &LabState, out: &mut Vec<Move>) {
        if self.case != Case::Traffic {
            if state.world.now().since_start() < TICK * 2 {
                out.push(Move::Wait);
            }
            return;
        }
        let net = state.world.state();
        if !net.wire.is_empty() {
            out.extend([Move::Fate(Fate::Deliver), Move::Fate(Fate::Drop)]);
            if net.duplicates > 0 {
                out.push(Move::Fate(Fate::Duplicate));
            }
        }
        out.push(Move::Wait);
        out.push(if net.squeezed {
            Move::Ease
        } else {
            Move::Squeeze
        });
    }

    /// Makes `choice` in `state`.
    pub fn apply(&self, state: &mut LabState, choice: Move) {
        let net = state.world.state_mut();
        match choice {
            Move::Fate(fate) => {
                if fate == Fate::Duplicate {
                    net.duplicates -= 1;
                }
                net.fate = Some(fate);
            }
            Move::Wait => {}
            Move::Squeeze => net.squeezed = true,
            Move::Ease => net.squeezed = false,
        }
        let tick = state.world.now() + TICK;
        state.world.advance(tick).expect("time moves on");
        loop {
            let step =
                std::panic::catch_unwind(std::panic::AssertUnwindSafe(|| state.world.step_one()));
            let step = match step {
                Ok(Some(step)) => step,
                Ok(None) => break,
                Err(payload) => match payload.downcast::<fictionet::world::NotAfterNow>() {
                    Ok(_) => {
                        state.past_wake = true;
                        break;
                    }
                    Err(payload) => std::panic::resume_unwind(payload),
                },
            };
            if let Some(misstep) = step.misstep {
                state.misstep.get_or_insert((step.id, misstep));
                break;
            }
            // Observe the actual proc that just ran, before a busy retry can
            // run forever. A broken socket with blocked output made no progress.
            if self.case == Case::BrokenTimer
                && matches!(state.world.part(step.id), Some(Part::Socket(socket)) if socket.0.broken)
                && state.world.view().ready().any(|ready| ready == step.id)
            {
                state.busy_broken = true;
                break;
            }
        }
    }

    /// Whether `state` keeps the rules: each socket's node counts what its
    /// proc's charges and its inbox hold, and its proc holds no more than
    /// its charges stand for; a socket that ended left nothing behind.
    pub fn check(&self, state: &LabState) -> Result<(), Violation> {
        if let Some(fault) = state.scheduling_fault() {
            return Err(fault);
        }
        if let Some((_, misstep)) = state.misstep {
            return Err(Violation::Misstep(misstep));
        }
        let world = &state.world;
        let view = world.view();
        let counted = |node: BudgetId| view.nodes().find(|n| n.id == node).map_or(0, |n| n.used);
        for &(at, id, node) in &world.state().sockets {
            let port = at.number;
            match world.part(id) {
                Some(Part::Socket(socket)) => {
                    let s = &*socket.0;
                    let queued = view
                        .links()
                        .flat_map(|link| link.ends)
                        .find(|end| end.end == Some(s.from_net))
                        .map_or(0, |end| end.held);
                    let charged = s.charges.bytes();
                    let counted = counted(node);
                    if counted != charged + queued {
                        return Err(Violation::Tracks {
                            port,
                            counted,
                            charged,
                            queued,
                        });
                    }
                    let holds = s.holds();
                    // This scheduling case deliberately retains a layer allocation
                    // while its separate core admission waits; traffic covers storage.
                    if self.case != Case::WaitingTimer && holds > charged {
                        return Err(Violation::Uncovered {
                            port,
                            holds,
                            charged,
                        });
                    }
                }
                _ => {
                    let counted = counted(node);
                    let bound = world.state().network.receiver(&at).is_some();
                    if counted != 0 || bound {
                        return Err(Violation::Left {
                            port,
                            counted,
                            bound,
                        });
                    }
                }
            }
        }
        Ok(())
    }
}

/// How many times the talker sends a message again while it waits for its
/// echo.
const RESENDS: u8 = 2;

/// How many datagrams the wire holds: the network takes no more off its
/// inbox while it holds this many, so the inbox fills and a socket keeps
/// what it could not post.
const WIRE: usize = 2;

/// How many datagrams the explorer may deliver twice in one run, so that
/// the runs it tries are finite.
const DUPLICATES: u8 = 2;

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn waiting_and_broken_sockets_leave_expired_timers_quiet() {
        for case in [Case::WaitingTimer, Case::BrokenTimer] {
            let lab = Lab {
                mutation: None,
                case,
            };
            let mut state = lab.start();
            for _ in 0..2 {
                lab.apply(&mut state, Move::Wait);
                assert_eq!(lab.check(&state), Ok(()));
                for (_, id, _) in &state.world.state().sockets {
                    let socket = match state.world.part(*id) {
                        Some(Part::Socket(socket)) => socket,
                        _ => panic!("the socket still holds its waiting state"),
                    };
                    assert!(
                        socket
                            .0
                            .timers
                            .next()
                            .is_some_and(|at| at <= state.world.now())
                    );
                    assert!(!state.world.view().ready().any(|ready| ready == *id));
                    if case == Case::BrokenTimer {
                        assert!(socket.0.broken);
                        assert!(!socket.0.out.is_empty());
                        assert!(socket.0.charges.bytes() >= socket.0.holds());
                    }
                }
            }
        }
    }

    #[test]
    fn the_lab_carries_the_talk_to_its_end_when_every_datagram_is_delivered() {
        let lab = Lab {
            mutation: None,
            case: Case::Traffic,
        };
        let mut state = lab.start();
        assert_eq!(state.world.state().sockets.len(), 2, "both sockets open");
        assert_eq!(
            state.world.state().wire.len(),
            1,
            "the talker's first datagram"
        );
        for _ in 0..16 {
            let fate = match state.world.state().wire.is_empty() {
                true => Move::Wait,
                false => Move::Fate(Fate::Deliver),
            };
            lab.apply(&mut state, fate);
            lab.check(&state).expect("the lab keeps its rules");
        }
        let (talker, _, _) = state.world.state().sockets[0];
        assert_eq!(
            state.world.state().network.receiver(&talker),
            None,
            "the talk ended"
        );
    }
}

/// A send-only episode through the socket proc's production admission,
/// wire handoff and completion paths. Each operation enters its owner.
pub struct CompletionProbe {
    world: World<CompletionNet, ()>,
    owner: ProcId,
    receiver: ProcId,
    read: LinkEnd,
    socket: SocketProc<Peer>,
}

#[derive(Default)]
struct CompletionNet(NetState);
impl Network for CompletionNet {
    type Connection = ();
    fn network(&mut self) -> &mut NetState {
        &mut self.0
    }
}

/// Every varying part of a send-only episode. Its link is drained after
/// each handoff, and the stack, timers, input and work remain empty.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct CompletionState {
    pending: Vec<(Option<(Vec<u8>, usize)>, bool)>,
    sent: u64,
    ip_id: u16,
    charged: usize,
    capacity: usize,
}

impl CompletionProbe {
    /// One IPv4 socket whose receiver accepts one packet per handoff.
    pub fn new() -> Self {
        let mut world = World::new(CompletionNet::default());
        let machine = world.state_mut().0.add_machine();
        let owner = world.spawn(None, ());
        let receiver = world.spawn(None, ());
        let (read, to_net) = world.enter(receiver, |env| env.inbox(None)).unwrap();
        let (from_net, post) = world.enter(owner, |env| env.inbox(None)).unwrap();
        let socket = SocketProc::new(
            Parts {
                port: Port {
                    machine,
                    protocol: Protocol::Udp,
                    number: 4444,
                },
                addr: "192.0.2.1".parse().unwrap(),
                to_net,
                stack: Peer::new(Role::Echo),
                entropy: Stream::new(Seed::from_u64(11)),
                ip_id: 0,
                budget: fictionet::Budget::unlimited(),
                wake: (),
            },
            from_net,
            post,
        );
        Self {
            world,
            owner,
            receiver,
            read,
            socket,
        }
    }

    /// Takes one datagram, retaining its completion until handoff.
    pub fn send(&mut self, datagram: Datagram<SocketAddr>) {
        let socket = &mut self.socket.0;
        self.world
            .enter(self.owner, |env| {
                assert!(socket.reserve_output(env));
                socket.send(env, datagram)
            })
            .unwrap();
        assert!(self.world.next_misstep().is_none());
    }

    /// Retires leading local drops and hands off at most one packet.
    pub fn handoff(&mut self) -> Option<Packet> {
        let socket = &mut self.socket.0;
        self.world
            .enter(self.owner, |env| socket.post_one(env))
            .unwrap();
        let read = self.read;
        let packet = self
            .world
            .enter(self.receiver, |env| env.recv(read).unwrap())
            .unwrap();
        assert!(self.world.next_misstep().is_none());
        packet
    }

    /// Takes the next completion, with no receive credit.
    pub fn complete(&mut self) -> Option<u64> {
        let socket = &mut self.socket.0;
        let event = self
            .world
            .enter(self.owner, |env| socket.next_event(env))
            .unwrap();
        assert!(self.world.next_misstep().is_none());
        match event {
            Some(DatagramEvent::Sent(count)) => Some(count),
            None => None,
            _ => panic!("a send-only socket has no input"),
        }
    }

    /// Captures every value that affects the remaining send episode.
    pub fn state(&self) -> CompletionState {
        let socket = &self.socket.0;
        assert!(socket.up.is_none() && socket.works.is_empty());
        assert!(socket.timers.next().is_none());
        assert_eq!(socket.budget.used(), 0);
        CompletionState {
            pending: socket
                .out
                .iter()
                .map(|pending| {
                    (
                        pending
                            .packet
                            .as_ref()
                            .map(|packet| (packet.to_vec(), packet.chunk().capacity())),
                        pending.completion,
                    )
                })
                .collect(),
            sent: socket.sent,
            ip_id: socket.ip_id,
            charged: socket.charges.bytes(),
            capacity: socket.out.capacity(),
        }
    }
}
