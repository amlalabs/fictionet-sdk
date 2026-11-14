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

use std::collections::VecDeque;
use std::convert::Infallible;
use std::hash::Hash;
use std::net::{IpAddr, Ipv4Addr, SocketAddr};
use std::task::Poll;

use fictionet::Packet;
use fictionet::Seed;
use fictionet::Stream;
use fictionet::stdlib::layer::{
    Admit, Audit, Chunk, Datagram, DatagramCommand, DatagramEvent, Datagrams, Env as LayerEnv,
    Layer, Top,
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
}

/// The stack above a test socket.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Audit, Fork)]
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
    type Error = Infallible;

    fn on_event(
        &mut self,
        _: &mut LayerEnv<'_, Infallible>,
        event: DatagramEvent<SocketAddr>,
    ) -> Result<Admit<DatagramEvent<SocketAddr>>, Infallible> {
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
                Role::Talk => {}
            }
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

    fn take_command(
        &mut self,
        env: &mut LayerEnv<'_, Infallible>,
    ) -> Option<DatagramCommand<SocketAddr>> {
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
    fn on_timer(&mut self, env: &mut LayerEnv<'_, Infallible>, (): ()) -> Result<(), Infallible> {
        if self.waiting && self.resends > 0 && self.next < SAID.len() {
            self.resends -= 1;
            let echo = SocketAddr::new(ECHO.0, ECHO.1);
            self.out.push_back((SAID[self.next].to_vec(), echo, false));
            let _ = env.arm((), env.now() + TICK);
        }
        Ok(())
    }

    fn take_event(&mut self) -> Option<Infallible> {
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
    /// Each socket: its port, its proc and its node, once opened.
    sockets: Vec<(Port, ProcId, BudgetId)>,
}

impl Network for Net {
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
    for ((addr, number), role) in [(TALKER, Role::Talk), (ECHO, Role::Echo)] {
        let (_, machine) = *env
            .state()
            .machines
            .iter()
            .find(|(a, _)| *a == addr)
            .expect("a machine of the lab");
        let at = port(machine, number);
        let parts = Parts {
            port: at,
            addr,
            to_net,
            stack: Peer::new(role),
            entropy: Stream::new(Seed::from_u64(u64::from(number))),
            ip_id: number,
        };
        let node = env.child_budget(SHARED);
        let id = open_with(env, node, ROOM, at, |from_net, post| {
            let mut socket = SocketProc::new(parts, from_net, post);
            socket.0.mutation = mutation;
            socket
        })
        .expect("the lab's ports are free");
        env.state().sockets.push((at, id, node));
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
                // One datagram each step, while the wire has room for it: a
                // burst waits in the inbox, and past its room, in the sockets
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

/// The lab: the two sockets, with the rule `mutation` takes out of their
/// procs, if any.
pub struct Lab {
    /// The rule taken out, for a control.
    pub mutation: Option<SocketMutation>,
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
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Violation {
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
    /// The lab's world, its network and two sockets open.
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
            sockets: Vec::new(),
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
        let turn = state.world.step(tick).expect("time moves on");
        state.note(turn);
    }

    /// Whether `state` keeps the rules: each socket's node counts what its
    /// proc's charges and its inbox hold, and its proc holds no more than
    /// its charges stand for; a socket that ended left nothing behind.
    pub fn check(&self, state: &LabState) -> Result<(), Violation> {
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
                    if holds > charged {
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
    fn the_lab_carries_the_talk_to_its_end_when_every_datagram_is_delivered() {
        let lab = Lab { mutation: None };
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
