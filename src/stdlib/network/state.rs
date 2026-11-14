//! [`Network`]: how a stdlib step finds the stdlib's part of a world's
//! state, and the port tables kept there.

use std::net::{IpAddr, SocketAddr};
use std::task::Poll;

use fictionet::world::{Closed, Env, LinkEnd, ProcId, Step};
use fictionet_buf::{Fifo, Fork, Table};

use super::blocks::PacketBlocks;
use super::net::{AttachRefused, Door, Ending, FabricId, OpenRefused};

/// The stdlib's part of a world's state: what its network procs share.
/// A world keeps one in its state and says where with [`Network`].
///
/// It keeps three tables. The ports a listener holds whole, each by the
/// [`Lease`] proc that holds it. The ports a bound UDP socket's proc holds
/// whole, each by the end its packets go to. And the
/// connections, each a local port and a remote address, by the link end
/// that the connection's packets go to. Many connections share a local
/// port: those a listener accepts share its port, and outgoing ones may
/// share one across remotes. Beside them, each machine whose IPv4 packets
/// share one identification counter has it here, since every connection
/// of the machine draws from it.
#[derive(Default, Fork, PartialEq, Eq, Hash)]
pub struct NetState {
    /// The machine the next [`add_machine`](Self::add_machine) names.
    machines: u32,
    /// The element key the next [`add_element`](Self::add_element) names.
    elements: u32,
    /// Each port a lease holds whole, and the lease.
    ports: Table<Port, ProcId>,
    /// Each port a socket's proc holds whole, and the end its packets go
    /// to.
    bound: Table<Port, LinkEnd>,
    /// Each connection, and the end its packets go to.
    connections: Table<Flow, LinkEnd>,
    /// The next IPv4 identification of each machine that shares one
    /// counter across its connections.
    ipv4_ids: Table<MachineId, u16>,
    /// The net the next [`add_fabric`](Self::add_fabric) names.
    nets: u32,
    /// What each net that has not ended keeps here: the changes waiting
    /// for it and its doors.
    doors: Table<FabricId, Door>,
    /// How many packets the fabrics dropped for going around a loop.
    looped: u64,
    /// How many wakes the fabrics dropped because the step they asked for
    /// did no work.
    idle: u64,
    /// How many packets the fabrics dropped at a link with no room for
    /// them.
    full: u64,
    /// How each attachment's world end ended, as its owner noted it when
    /// it detached the attachment, until the fabric that reads the end
    /// takes the note.
    endings: Table<LinkEnd, Ending>,
    /// How many machine attaches the fabrics refused, by why.
    refused_attaches: Table<AttachRefused, u64>,
    /// How many element opens the fabrics refused, by why.
    refused_opens: Table<OpenRefused, u64>,
    /// The connections a machine accepted on each listened port, which the
    /// program that listens has not taken yet.
    accepted: Table<Port, Fifo<Accepted>>,
    /// The connections a machine accepted whose handshake is not done,
    /// each with its proc and the post end of the inbox of the program it
    /// is for.
    handshaking: Table<Flow, (ProcId, LinkEnd)>,
    /// The blocks the procs write the packets they post in.
    blocks: PacketBlocks,
}

impl NetState {
    /// A new machine: one host on the network, whatever its addresses.
    /// Its ports are its own, so two machines with one private address
    /// behind different routers never share one, and a machine with an
    /// IPv4 and an IPv6 address has one port 80.
    pub fn add_machine(&mut self) -> MachineId {
        let machine = MachineId(self.machines);
        self.machines = self
            .machines
            .checked_add(1)
            .expect("a world makes fewer than 2^32 machines");
        machine
    }

    /// A new element key: the name under which the world keeps what an
    /// element a fabric opens while it runs is made from
    /// ([`Open`](super::net::Open), [`Change::Open`](super::net::Change)).
    pub fn add_element(&mut self) -> ElementKey {
        let key = ElementKey(self.elements);
        self.elements = self
            .elements
            .checked_add(1)
            .expect("a world makes fewer than 2^32 elements");
        key
    }

    /// The lease that holds `port`, if one does.
    pub fn holder(&self, port: &Port) -> Option<ProcId> {
        self.ports.get(port).copied()
    }

    /// Whether `port` is held whole, by a lease or by a socket's proc.
    pub fn held(&self, port: &Port) -> bool {
        self.ports.get(port).is_some() || self.bound.get(port).is_some()
    }

    /// The end that the packets for `port` go to, if a socket's proc holds
    /// it whole.
    pub fn receiver(&self, port: &Port) -> Option<LinkEnd> {
        self.bound.get(port).copied()
    }

    /// Binds `port` whole for a socket's proc whose packets go to `end`:
    /// what the proc's opener does in the step that makes it. Refused if
    /// the port is held whole already.
    pub fn bind(&mut self, port: Port, end: LinkEnd) -> Result<(), InUse> {
        if self.held(&port) {
            return Err(InUse::Port(port));
        }
        self.bound.insert(port, end);
        Ok(())
    }

    /// Unbinds `port`, if it is bound to `end`: what a socket's proc does
    /// when it ends or is cancelled.
    pub fn unbind(&mut self, port: &Port, end: LinkEnd) {
        if self.bound.get(port) == Some(&end) {
            self.bound.remove(port);
        }
    }

    /// The end that connection `flow`'s packets go to, if it is open.
    pub fn connection(&self, flow: &Flow) -> Option<LinkEnd> {
        self.connections.get(flow).copied()
    }

    /// Takes `flow` for a connection whose packets go to `end`: what a
    /// connection proc does in its first step. Refused if another
    /// connection has it.
    pub fn take(&mut self, flow: Flow, end: LinkEnd) -> Result<(), InUse> {
        if self.connections.get(&flow).is_some() {
            return Err(InUse::Flow(flow));
        }
        self.connections.insert(flow, end);
        Ok(())
    }

    /// Gives `flow` back, if it is held for `end`: what a connection proc
    /// does when it ends or is cancelled. A proc whose [`take`](Self::take)
    /// was refused gives back nothing, so the connection that holds the
    /// flow keeps it.
    pub fn give_back(&mut self, flow: &Flow, end: LinkEnd) {
        if self.connections.get(flow) == Some(&end) {
            self.connections.remove(flow);
            // One that ends before its handshake is done was never
            // accepted.
            self.handshaking.remove(flow);
        }
    }

    /// Has `machine`'s IPv4 packets share one identification counter,
    /// starting at `first`, which whoever makes the machine draws from its
    /// own random stream, as many embedded stacks start theirs.
    pub fn share_ipv4_ids(&mut self, machine: MachineId, first: u16) {
        self.ipv4_ids.insert(machine, first);
    }

    /// The next identification from `machine`'s shared counter, which
    /// then counts on, wrapping at 2^16. `None` if the machine shares no
    /// counter, and each connection keeps its own.
    pub fn next_ipv4_id(&mut self, machine: MachineId) -> Option<u16> {
        let next = self.ipv4_ids.get_mut(&machine)?;
        let id = *next;
        *next = id.wrapping_add(1);
        Some(id)
    }

    /// A new fabric: the name a [`Fabric`](super::net::Fabric) is made with, under
    /// which the changes for it wait until it applies them.
    pub fn add_fabric(&mut self) -> FabricId {
        let net = FabricId::new(self.nets);
        self.nets = self
            .nets
            .checked_add(1)
            .expect("a world makes fewer than 2^32 nets");
        self.doors.insert(net, Door::default());
        net
    }

    /// What the world keeps for net `net`, until it ends.
    pub(super) fn door(&mut self, net: FabricId) -> Option<&mut Door> {
        self.doors.get_mut(&net)
    }

    /// Forgets net `net`, which has ended, with the changes it did not
    /// apply: the ends in them, which belong to no proc, are handed back
    /// to be closed.
    pub(super) fn close_door(&mut self, net: FabricId) -> Vec<LinkEnd> {
        self.doors
            .remove(&net)
            .map(Door::into_ends)
            .unwrap_or_default()
    }

    /// Counts a packet a fabric dropped for going around a loop.
    pub(super) fn count_looped(&mut self) {
        self.looped += 1;
    }

    /// Counts a wake a fabric dropped because the step it asked for did no
    /// work.
    pub(super) fn count_idle(&mut self) {
        self.idle += 1;
    }

    /// Counts a packet a fabric dropped at a link with no room for it.
    pub(super) fn count_full(&mut self) {
        self.full += 1;
    }

    /// How many packets the fabrics dropped for going around a loop: a
    /// packet on its way to a node that had passed more nodes than its
    /// fabric has wires.
    pub fn looped(&self) -> u64 {
        self.looped
    }

    /// How many wakes the fabrics dropped: a node asked to be woken at a
    /// time that had come, and the fabric did no work in that step, so
    /// waking it again would have held the clock still.
    pub fn idle(&self) -> u64 {
        self.idle
    }

    /// How many packets the fabrics dropped at a link with no room for
    /// them, as a full queue drops a packet.
    pub fn full(&self) -> u64 {
        self.full
    }

    /// Leaves a note of how `end`, the world end of an attachment, ended,
    /// for the fabric that reads it: the fabric hands the note to the
    /// element wired there once it reads the end closed
    /// ([`Element::closed`](super::net::Element::closed)). The owner of an
    /// attachment leaves it when it detaches the attachment.
    pub fn end_with(&mut self, end: LinkEnd, ending: Ending) {
        self.endings.insert(end, ending);
    }

    /// Takes the note of how `end` ended, or none if no note was left.
    pub fn ended(&mut self, end: LinkEnd) -> Ending {
        self.endings.remove(&end).unwrap_or(Ending::NONE)
    }

    /// Counts a machine attach a fabric refused for `why`.
    pub(super) fn count_refused_attach(&mut self, why: AttachRefused) {
        match self.refused_attaches.get_mut(&why) {
            Some(count) => *count += 1,
            None => {
                self.refused_attaches.insert(why, 1);
            }
        }
    }

    /// How many machine attaches the fabrics refused for `why`.
    pub fn refused_attaches(&self, why: AttachRefused) -> u64 {
        self.refused_attaches.get(&why).copied().unwrap_or(0)
    }

    /// Counts an element open a fabric refused for `why`.
    pub(super) fn count_refused_open(&mut self, why: OpenRefused) {
        match self.refused_opens.get_mut(&why) {
            Some(count) => *count += 1,
            None => {
                self.refused_opens.insert(why, 1);
            }
        }
    }

    /// How many element opens the fabrics refused for `why`.
    pub fn refused_opens(&self, why: OpenRefused) -> u64 {
        self.refused_opens.get(&why).copied().unwrap_or(0)
    }

    /// Notes that the connection `proc` on `flow`, which a machine accepted
    /// for the program whose inbox `ring` posts to, waits for its
    /// handshake to finish.
    pub(super) fn await_handshake(&mut self, flow: Flow, proc: ProcId, ring: LinkEnd) {
        self.handshaking.insert(flow, (proc, ring));
    }

    /// Whether the connection on `flow`, which a machine accepted for a
    /// program, waits for its handshake to finish.
    pub(crate) fn handshaking(&self, flow: &Flow) -> bool {
        self.handshaking.get(flow).is_some()
    }

    /// The connection on `flow` finished its handshake: if a machine
    /// accepted it for a program, its [`Accepted`], with the post end of
    /// the program's inbox to ring. The connection rings it, and queues
    /// the [`Accepted`] once the ring is in ([`queue_accepted`](Self::queue_accepted)).
    pub(crate) fn established(&mut self, flow: &Flow) -> Option<(Accepted, LinkEnd)> {
        let (proc, ring) = self.handshaking.remove(flow)?;
        Some((Accepted { flow: *flow, proc }, ring))
    }

    /// Queues `accepted` for the program that listens on its port, whose
    /// inbox holds one ring for each connection queued, until
    /// [`TakeAccepted`] takes both. A connection that ends before it is
    /// taken stays queued, and its reads say how it ended, as Linux keeps
    /// a connection reset in its accept queue.
    pub(crate) fn queue_accepted(&mut self, accepted: Accepted) {
        let port = accepted.flow.port;
        match self.accepted.get_mut(&port) {
            Some(queue) => queue.push_back(accepted),
            None => {
                let mut queue = Fifo::default();
                queue.push_back(accepted);
                self.accepted.insert(port, queue);
            }
        }
    }

    /// The oldest connection accepted on `port` that the program that
    /// listens there has not taken, taken now, for a program that has
    /// taken its ring.
    pub(crate) fn take_accepted(&mut self, port: &Port) -> Option<Accepted> {
        let queue = self.accepted.get_mut(port)?;
        let accepted = queue.pop_front();
        if queue.is_empty() {
            self.accepted.remove(port);
        }
        accepted
    }

    /// How many connections accepted on `port` wait for the program that
    /// listens there to take them.
    pub fn accepted(&self, port: &Port) -> usize {
        self.accepted.get(port).map_or(0, |queue| queue.len())
    }

    /// The blocks the procs write the packets they post in.
    pub(crate) fn blocks(&self) -> &PacketBlocks {
        &self.blocks
    }
}

/// A world state that holds the stdlib's network state.
///
/// A stdlib step that reads or changes what the network shares bounds
/// its world's state by this trait, and by nothing else, and the world's
/// proc type by `From` of the procs it spawns, as [`Bind`] does. So it
/// runs in any world whose state has a [`NetState`]: the async world of
/// [`run`](crate::run) and [`lab`](crate::lab), whose state implements
/// it with a field, and a world that forks alike. It is the state trait
/// for the network: what a new stdlib proc shares goes in [`NetState`].
/// [`Listeners`] adds the listeners of a world that runs programs on
/// machines.
pub trait Network {
    /// The stdlib's network state.
    fn network(&mut self) -> &mut NetState;
}

/// A world state that keeps listeners of the world's type `L`: what a
/// program on a machine asked for with [`Listen`], by port. A machine
/// finds the listener for a SYN here. The type is the world's, so a
/// listener holds what the world's programs need, such as the job region
/// a run's program puts in each connection's stack, or the
/// [`Answer`](super::tcp::Answer) it owns, which the state hands out
/// ([`Answers`](super::tcp::Answers)) from [`listening`](Listeners::listening).
pub trait Listeners<L>: Network {
    /// The listeners, by port.
    fn listeners(&mut self) -> &mut Table<Port, Listened<L>>;

    /// The listener on `port`, while the lease it was made with still
    /// holds the port.
    fn listening(&mut self, port: &Port) -> Option<&mut L> {
        let holder = self.network().holder(port);
        self.listeners()
            .get_mut(port)
            .filter(|listened| Some(listened.lease) == holder)
            .map(|listened| &mut listened.listener)
    }
}

/// A listener on a port, with the lease that holds the port. It counts
/// only while that lease holds the port: a machine forgets one whose
/// lease has ended, so a program that ends listens no more.
#[derive(Fork, PartialEq, Eq, Hash)]
pub struct Listened<L> {
    lease: ProcId,
    listener: L,
}

impl<L> Listened<L> {
    /// The listener.
    pub fn listener(&self) -> &L {
        &self.listener
    }

    /// The lease that held its port when it was made. It counts while
    /// [`NetState::holder`] of its port is this lease.
    pub fn lease(&self) -> ProcId {
        self.lease
    }
}

/// A step that listens on a port, done at once: it takes the port as
/// [`Bind`] does, and keeps `L` for it in the world's [`Listeners`]. The
/// listener counts as long as the port is held: until the end the step
/// gives back closes.
#[derive(Fork)]
pub struct Listen<L> {
    port: Port,
    listener: Option<L>,
}

impl<L> Listen<L> {
    /// A listen on `port` with `listener`.
    pub fn new(port: Port, listener: L) -> Listen<L> {
        Listen {
            port,
            listener: Some(listener),
        }
    }
}

impl<S: Listeners<L>, P: From<Lease>, L> Step<S, P> for Listen<L> {
    type Output = Result<LinkEnd, InUse>;

    fn step(&mut self, env: &mut Env<'_, S, P>) -> Poll<Result<LinkEnd, InUse>> {
        let Poll::Ready(bound) = Bind::new(self.port).step(env) else {
            unreachable!("a bind is done at once")
        };
        if bound.is_ok() {
            let lease = env
                .state()
                .network()
                .holder(&self.port)
                .expect("the bind took the port");
            let listener = self.listener.take().expect("a listen is stepped once");
            env.state()
                .listeners()
                .insert(self.port, Listened { lease, listener });
        }
        Poll::Ready(bound)
    }
}

/// A connection a machine accepted on a listened port, for the program
/// that listens there: its flow, which names the machine and the port, and
/// its proc. Plain ids, so it forks with the world.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Fork)]
pub struct Accepted {
    /// The connection's flow.
    pub flow: Flow,
    /// The connection's proc.
    pub proc: ProcId,
}

/// A step that takes the oldest connection accepted on a port that the
/// program has not taken, with its ring from the program's inbox, which
/// counted on the program's node while the connection waited. It waits
/// for a ring while none is in. `None` once the inbox is closed, or once
/// the port is given back, with the connections queued there.
#[derive(Clone, Copy, Debug, Fork)]
pub struct TakeAccepted {
    port: Port,
    inbox: LinkEnd,
}

impl TakeAccepted {
    /// A take of the connections accepted on `port`, rung at the read end
    /// `inbox` of the inbox the program listens with.
    pub fn new(port: Port, inbox: LinkEnd) -> TakeAccepted {
        TakeAccepted { port, inbox }
    }
}

impl<S: Network, P> Step<S, P> for TakeAccepted {
    type Output = Option<Accepted>;

    fn step(&mut self, env: &mut Env<'_, S, P>) -> Poll<Option<Accepted>> {
        match env.recv(self.inbox) {
            Ok(Some(_ring)) => Poll::Ready(env.state().network().take_accepted(&self.port)),
            Ok(None) => Poll::Pending,
            Err(Closed) => Poll::Ready(None),
        }
    }
}

/// One machine on the network, named by [`NetState::add_machine`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Fork)]
pub struct MachineId(u32);

/// What an element a fabric opens while it runs is made from, named by
/// [`NetState::add_element`]: the world keeps it under this key, and the
/// element's [`Open`](super::net::Open) finds it there.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Fork)]
pub struct ElementKey(u32);

/// A transport protocol with ports.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Fork)]
pub enum Protocol {
    /// TCP.
    Tcp,
    /// UDP.
    Udp,
}

/// A port of one protocol on one machine.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Fork)]
pub struct Port {
    /// The machine.
    pub machine: MachineId,
    /// The protocol.
    pub protocol: Protocol,
    /// The port number.
    pub number: u16,
}

/// One connection: a local port and address, and the remote address at
/// its other end. A machine with two addresses can reach one remote from
/// one client port on each, and those are two connections.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Fork)]
pub struct Flow {
    /// The local port.
    pub port: Port,
    /// The local address.
    pub local: IpAddr,
    /// The remote address and port.
    pub remote: SocketAddr,
}

/// What a port table refused, because something else has it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Fork)]
pub enum InUse {
    /// A port held whole, by a listener or a bound socket.
    Port(Port),
    /// A connection.
    Flow(Flow),
}

impl std::fmt::Display for InUse {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            InUse::Port(port) => write!(
                f,
                "{:?} port {} on {:?} is already bound",
                port.protocol, port.number, port.machine
            ),
            InUse::Flow(flow) => write!(
                f,
                "a {:?} connection from port {} on {:?} to {} is already open",
                flow.port.protocol, flow.port.number, flow.port.machine, flow.remote
            ),
        }
    }
}

impl std::error::Error for InUse {}

/// A step that takes a port in the port table, done at once: the port
/// goes to a new [`Lease`], and the binder gets the end of a link to the
/// lease.
///
/// A port lives as long as that end. It goes back when the end closes,
/// whoever holds it then: the binder may hand the end to another proc and
/// end, and the port stays taken. So the lease is under no proc, and the
/// binder's retiring ends it only by closing the end, if the binder still
/// holds it.
#[derive(Clone, Copy, Debug, Fork)]
pub struct Bind {
    port: Port,
}

impl Bind {
    /// A bind of `port`.
    pub fn new(port: Port) -> Bind {
        Bind { port }
    }
}

impl<S: Network, P: From<Lease>> Step<S, P> for Bind {
    type Output = Result<LinkEnd, InUse>;

    fn step(&mut self, env: &mut Env<'_, S, P>) -> Poll<Result<LinkEnd, InUse>> {
        if env.state().network().held(&self.port) {
            return Poll::Ready(Err(InUse::Port(self.port)));
        }
        let (mine, held) = env.link(None);
        let lease = env.spawn_free(Lease {
            port: self.port,
            end: held,
        });
        env.give(held, lease);
        env.state().network().ports.insert(self.port, lease);
        Poll::Ready(Ok(mine))
    }
}

/// A port held in the port table, as a proc: it gives the port back when
/// the other end of its link closes, or when it is cancelled. Nothing is
/// sent to it, and a packet that is goes nowhere.
#[derive(Debug, Fork)]
pub struct Lease {
    port: Port,
    end: LinkEnd,
}

impl Lease {
    /// Gives the port back, with the connections accepted on it that no
    /// program took.
    fn give_back<S: Network, P>(&self, env: &mut Env<'_, S, P>) {
        let network = env.state().network();
        network.ports.remove(&self.port);
        network.accepted.remove(&self.port);
    }
}

impl<S: Network, P> Step<S, P> for Lease {
    type Output = ();

    fn step(&mut self, env: &mut Env<'_, S, P>) -> Poll<()> {
        loop {
            match env.recv(self.end) {
                Ok(Some(dropped)) => drop(dropped),
                Ok(None) => return Poll::Pending,
                Err(Closed) => {
                    self.give_back(env);
                    return Poll::Ready(());
                }
            }
        }
    }

    fn cancel(self, env: &mut Env<'_, S, P>) {
        self.give_back(env);
    }
}

#[cfg(test)]
mod tests {
    use crate::world::Turn;

    use std::net::{IpAddr, Ipv4Addr};

    use super::*;
    use fictionet::stdlib::{Proc, Procs};
    use fictionet::world::World;

    /// Port 80 on `machine`.
    fn web(machine: MachineId) -> Port {
        Port {
            machine,
            protocol: Protocol::Tcp,
            number: 80,
        }
    }

    /// A client's address and port.
    fn client(last: u8, port: u16) -> SocketAddr {
        SocketAddr::new(IpAddr::V4(Ipv4Addr::new(198, 51, 100, last)), port)
    }

    /// Adds a machine, done at once.
    struct AddMachine;

    impl<S: Network, P> Step<S, P> for AddMachine {
        type Output = MachineId;

        fn step(&mut self, env: &mut Env<'_, S, P>) -> Poll<MachineId> {
            Poll::Ready(env.state().network().add_machine())
        }
    }

    #[test]
    fn a_bind_in_a_run_holds_its_port_until_its_end_closes_with_its_task() {
        fictionet::block_on(fictionet::lab(
            fictionet::Seed::from_u64(1),
            |fcx| async move {
                let machine = fcx.run(AddMachine).await;
                let task = fcx.spawn(move |fcx| async move {
                    fcx.run(Bind::new(web(machine))).await?;
                    assert_eq!(
                        fcx.run(Bind::new(web(machine))).await,
                        Err(InUse::Port(web(machine)))
                    );
                    Ok(())
                });
                task.join(&fcx).await?;
                // The task's end closed when it ended, and the lease saw
                // it and gave the port back.
                fcx.run(Bind::new(web(machine))).await?;
                Ok(())
            },
        ))
        .unwrap();
    }

    /// A world that forks, with the network state and what its procs saw.
    #[derive(Default, Fork)]
    struct Hosts {
        network: NetState,
        bound: Vec<Result<LinkEnd, InUse>>,
        opened: Vec<Result<(), InUse>>,
        servers: Vec<ProcId>,
    }

    impl Network for Hosts {
        fn network(&mut self) -> &mut NetState {
            &mut self.network
        }
    }

    /// The procs of a world of hosts.
    #[derive(Fork)]
    enum Host {
        /// Binds a port, then holds the end until it is cancelled, or
        /// hands it to a new server and ends.
        Binder { port: Port, hand_on: bool },
        /// Holds an end it was given, until it is cancelled.
        Server,
        /// A connection on `flow`, whose packets go to its own end.
        Connection { flow: Flow, end: Option<LinkEnd> },
    }

    impl<P: From<Lease> + From<Host>> Step<Hosts, P> for Host {
        type Output = ();

        fn step(&mut self, env: &mut Env<'_, Hosts, P>) -> Poll<()> {
            match self {
                Host::Binder { port, hand_on } => {
                    let Poll::Ready(bound) = Bind::new(*port).step(env) else {
                        unreachable!("a bind is done at once")
                    };
                    env.state().bound.push(bound);
                    match bound {
                        Ok(end) if *hand_on => {
                            let server = env.spawn_free(Host::Server);
                            env.give(end, server);
                            env.state().servers.push(server);
                            Poll::Ready(())
                        }
                        Ok(_) => Poll::Pending,
                        Err(_) => Poll::Ready(()),
                    }
                }
                Host::Server => Poll::Pending,
                Host::Connection { flow, end } => {
                    let (mine, _) = env.link(None);
                    let opened = env.state().network.take(*flow, mine);
                    if opened.is_ok() {
                        *end = Some(mine);
                    }
                    env.state().opened.push(opened);
                    if opened.is_ok() {
                        Poll::Pending
                    } else {
                        Poll::Ready(())
                    }
                }
            }
        }

        fn cancel(self, env: &mut Env<'_, Hosts, P>) {
            if let Host::Connection {
                flow,
                end: Some(end),
            } = self
            {
                env.state().network.give_back(&flow, end);
            }
        }
    }

    /// The procs of a world of hosts, in the stdlib's enum.
    struct Hosting;

    impl Procs for Hosting {
        type Own = Host;
        type Stack = crate::stdlib::NoStack<crate::stdlib::layer::ByteStream>;
        type Segments = crate::stdlib::network::tcp::NoSegments;
        type Wake = ();
        type Socket = crate::stdlib::NoStack<crate::stdlib::layer::Datagrams<std::net::SocketAddr>>;
        type Element = crate::stdlib::network::net::Elem;
        type Machine = crate::stdlib::network::net::NoMachine;
    }

    impl From<Host> for Proc<Hosting> {
        fn from(host: Host) -> Proc<Hosting> {
            Proc::Own(host)
        }
    }

    fn hosts() -> (World<Hosts, Proc<Hosting>>, MachineId) {
        let mut state = Hosts::default();
        let machine = state.network.add_machine();
        (World::new(state), machine)
    }

    #[test]
    fn a_bind_in_a_world_that_forks_holds_its_port_in_each_fork_apart() {
        let (mut world, machine) = hosts();
        let port = web(machine);
        world.spawn(
            None,
            Host::Binder {
                port,
                hand_on: false,
            },
        );
        world.spawn(
            None,
            Host::Binder {
                port,
                hand_on: false,
            },
        );
        assert_eq!(world.step(world.now()), Ok(Turn::Settled));
        assert!(
            world.state().bound[0].is_ok(),
            "the first bind takes the port"
        );
        assert_eq!(world.state().bound[1], Err(InUse::Port(port)));
        let lease = world
            .state()
            .network
            .holder(&port)
            .expect("the port is held");
        let fork = world.fork();
        // The second binder ended; the first holds its end, so the lease is
        // live. Cancelling the lease gives the port back here only.
        world.cancel(lease);
        assert_eq!(world.state().network.holder(&port), None);
        assert_eq!(fork.state().network.holder(&port), Some(lease));
    }

    #[test]
    fn a_port_stays_taken_while_the_end_lives_after_its_binder_ends() {
        let (mut world, machine) = hosts();
        let port = web(machine);
        world.spawn(
            None,
            Host::Binder {
                port,
                hand_on: true,
            },
        );
        assert_eq!(world.step(world.now()), Ok(Turn::Settled));
        assert!(world.state().bound[0].is_ok());
        // The binder ended; the server it handed the end to and the lease
        // live on, and the port is still taken.
        assert_eq!(world.live(), 2);
        assert!(world.state().network.holder(&port).is_some());
        let server = world.state().servers[0];
        // The server ends, its end closes, and the lease gives the port
        // back.
        world.cancel(server);
        assert_eq!(world.step(world.now()), Ok(Turn::Settled));
        assert_eq!(world.state().network.holder(&port), None);
        assert_eq!(world.live(), 0);
    }

    #[test]
    fn a_machine_shares_its_ipv4_counter_and_others_keep_their_own() {
        let mut network = NetState::default();
        let (shared, apart, other) = (
            network.add_machine(),
            network.add_machine(),
            network.add_machine(),
        );
        network.share_ipv4_ids(shared, u16::MAX);
        network.share_ipv4_ids(other, 7);
        assert_eq!(network.next_ipv4_id(shared), Some(u16::MAX));
        assert_eq!(network.next_ipv4_id(other), Some(7));
        assert_eq!(network.next_ipv4_id(shared), Some(0), "it wraps");
        assert_eq!(network.next_ipv4_id(apart), None);
        let mut fork = network.fork();
        assert_eq!(network.next_ipv4_id(shared), Some(1));
        assert_eq!(fork.next_ipv4_id(shared), Some(1), "a fork counts apart");
    }

    #[test]
    fn a_listener_and_its_connections_share_a_port_in_a_world_that_forks() {
        let (mut world, machine) = hosts();
        let port = web(machine);
        let (first, second) = (
            Flow {
                port,
                local: IpAddr::V4(Ipv4Addr::new(192, 0, 2, 1)),
                remote: client(1, 40000),
            },
            Flow {
                port,
                local: IpAddr::V4(Ipv4Addr::new(192, 0, 2, 1)),
                remote: client(2, 40000),
            },
        );
        world.spawn(
            None,
            Host::Binder {
                port,
                hand_on: false,
            },
        );
        let a = world.spawn(
            None,
            Host::Connection {
                flow: first,
                end: None,
            },
        );
        world.spawn(
            None,
            Host::Connection {
                flow: second,
                end: None,
            },
        );
        world.spawn(
            None,
            Host::Connection {
                flow: first,
                end: None,
            },
        );
        assert_eq!(world.step(world.now()), Ok(Turn::Settled));
        assert!(world.state().bound[0].is_ok(), "the listener has the port");
        assert_eq!(
            world.state().opened,
            [Ok(()), Ok(()), Err(InUse::Flow(first))]
        );
        let (to_first, to_second) = (
            world.state().network.connection(&first).expect("open"),
            world.state().network.connection(&second).expect("open"),
        );
        assert_ne!(to_first, to_second, "each connection has its own end");
        let fork = world.fork();
        world.cancel(a);
        assert_eq!(world.state().network.connection(&first), None);
        assert_eq!(world.state().network.connection(&second), Some(to_second));
        assert_eq!(fork.state().network.connection(&first), Some(to_first));
        assert!(world.state().network.holder(&port).is_some());
    }
}
