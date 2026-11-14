//! [`Network`]: how a stdlib step finds the stdlib's part of a world's
//! state, and the port tables kept there.

use std::net::{IpAddr, SocketAddr};
use std::task::Poll;

use fictionet::world::{BudgetId, Charge, Closed, Env, LinkEnd, ProcId, Step};
use fictionet_buf::{Fork, Table};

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
pub struct NetState<C = ()> {
    /// The machine the next [`add_machine`](Self::add_machine) names.
    machines: u32,
    /// The element key the next [`add_element`](Self::add_element) names.
    elements: u32,
    /// Each port a lease holds whole, and the lease.
    ports: Table<Port, ProcId>,
    /// Each port a socket's proc holds whole, and the end its packets go
    /// to.
    bound: Table<Port, Route>,
    /// Each connection, and the end its packets go to.
    connections: Table<Flow, Route>,
    keep_alive: Table<ProcId, Option<crate::time::Duration>>,
    aborts: Table<ProcId, Terminate>,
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
    /// Each listener's pending and completed connections, including what
    /// its program takes them through.
    accepted: Table<Port, Table<ProcId, Queued<C>>>,
    accepting: Table<Port, ProcId>,
    next_accept: u64,
    /// The blocks the procs write the packets they post in.
    blocks: PacketBlocks,
}

#[derive(Clone, Copy, Fork, PartialEq, Eq, Hash)]
struct Route {
    post: LinkEnd,
    owner: Option<ProcId>,
    time_wait: Option<u64>,
    ended: bool,
    returned: bool,
}

#[derive(Clone, Copy, Fork, PartialEq, Eq, Hash)]
pub(crate) enum Terminate {
    Reset,
    Retire,
}

#[derive(Fork, PartialEq, Eq, Hash)]
pub(super) struct Queued<C> {
    flow: Flow,
    limit: usize,
    ready: Option<u64>,
    charge: Option<Charge>,
    connection: Option<C>,
}

impl<C> NetState<C> {
    /// Requests a reset from the transport's own proc.
    pub fn abort(&mut self, connection: ProcId) {
        if self
            .connections
            .iter()
            .any(|(_, route)| route.owner == Some(connection))
        {
            self.aborts.insert(connection, Terminate::Reset);
        }
    }

    pub(crate) fn take_abort(&mut self, connection: ProcId) -> Option<Terminate> {
        self.aborts.remove(&connection)
    }
    /// Retains at most the machine's cap of applicationless TIME-WAIT flows.
    pub(crate) fn time_wait(&mut self, flow: Flow) -> Option<ProcId> {
        let route = self.connections.get_mut(&flow)?;
        if route.time_wait.is_some() {
            return None;
        }
        route.time_wait = Some(self.next_accept);
        self.next_accept = self
            .next_accept
            .checked_add(1)
            .expect("transport order fits");
        let mut count = 0;
        let mut oldest = None;
        for (candidate, route) in self.connections.iter() {
            if candidate.port.machine == flow.port.machine
                && let Some(order) = route.time_wait
            {
                count += 1;
                if oldest.is_none_or(|(_, before)| order < before) {
                    oldest = Some((*candidate, order));
                }
            }
        }
        if count <= super::tcp::MAX_TIME_WAIT {
            return None;
        }
        let route = self.connections.get_mut(&oldest?.0)?;
        route.time_wait = None;
        let owner = route.owner?;
        self.aborts.insert(owner, Terminate::Retire);
        Some(owner)
    }

    /// Changes the keepalive interval in the connection's next step.
    pub fn keep_alive(&mut self, connection: ProcId, interval: Option<crate::time::Duration>) {
        if self
            .connections
            .iter()
            .any(|(_, route)| route.owner == Some(connection))
        {
            self.keep_alive.insert(connection, interval);
        }
    }

    pub(crate) fn take_keep_alive(
        &mut self,
        connection: ProcId,
    ) -> Option<Option<crate::time::Duration>> {
        self.keep_alive.remove(&connection)
    }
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
        self.bound.get(port).map(|route| route.post)
    }

    /// Binds `port` whole for a socket's proc whose packets go to `end`:
    /// what the proc's opener does in the step that makes it. Refused if
    /// the port is held whole already.
    pub fn bind(&mut self, port: Port, end: LinkEnd) -> Result<(), InUse> {
        if self.held(&port) {
            return Err(InUse::Port(port));
        }
        self.bound.insert(
            port,
            Route {
                post: end,
                owner: None,
                time_wait: None,
                ended: false,
                returned: false,
            },
        );
        Ok(())
    }

    /// Unbinds `port`, if it is bound to `end`: what a socket's proc does
    /// when it ends or is cancelled.
    pub fn unbind(&mut self, port: &Port, end: LinkEnd) {
        if self.bound.get(port).is_some_and(|route| route.post == end) {
            self.bound.remove(port);
        }
    }

    /// The end that connection `flow`'s packets go to, if it is open.
    pub fn connection(&self, flow: &Flow) -> Option<LinkEnd> {
        self.connections.get(flow).map(|route| route.post)
    }

    /// Takes `flow` for a connection whose packets go to `end`: what a
    /// connection proc does in its first step. Refused if another
    /// connection has it.
    pub fn take(&mut self, flow: Flow, end: LinkEnd) -> Result<(), InUse> {
        if self.connections.get(&flow).is_some() {
            return Err(InUse::Flow(flow));
        }
        self.connections.insert(
            flow,
            Route {
                post: end,
                owner: None,
                time_wait: None,
                ended: false,
                returned: false,
            },
        );
        Ok(())
    }

    pub(crate) fn own_connection(&mut self, flow: Flow, owner: ProcId) {
        if let Some(route) = self.connections.get_mut(&flow) {
            route.owner = Some(owner);
        }
    }

    pub(crate) fn own_socket(&mut self, port: Port, owner: ProcId) {
        if let Some(route) = self.bound.get_mut(&port) {
            route.owner = Some(owner);
        }
    }

    pub(crate) fn end_connection_ingress(&mut self, flow: &Flow) -> Option<ProcId> {
        let route = self.connections.get_mut(flow)?;
        route.ended = true;
        route.owner
    }
    pub(crate) fn end_socket_ingress(&mut self, port: &Port) -> Option<ProcId> {
        let route = self.bound.get_mut(port)?;
        route.ended = true;
        route.owner
    }
    pub(crate) fn connection_ingress_ended(&self, flow: &Flow) -> bool {
        self.connections.get(flow).is_some_and(|route| route.ended)
    }
    pub(crate) fn socket_ingress_ended(&self, port: &Port) -> bool {
        self.bound.get(port).is_some_and(|route| route.ended)
    }

    /// Removes one machine route and returns the proc that owns it.
    pub(crate) fn retire_machine(&mut self, machine: MachineId) -> Option<ProcId> {
        self.ipv4_ids.remove(&machine);
        loop {
            let flow = self
                .connections
                .iter()
                .find(|(flow, _)| flow.port.machine == machine)
                .map(|(flow, _)| *flow);
            if let Some(flow) = flow {
                if let Some(owner) = self.connections.remove(&flow).and_then(|route| route.owner) {
                    return Some(owner);
                }
                continue;
            }
            let port = self
                .bound
                .iter()
                .find(|(port, _)| port.machine == machine)
                .map(|(port, _)| *port);
            if let Some(port) = port {
                if let Some(owner) = self.bound.remove(&port).and_then(|route| route.owner) {
                    return Some(owner);
                }
                continue;
            }
            let port = self
                .ports
                .iter()
                .find(|(port, _)| port.machine == machine)
                .map(|(port, _)| *port);
            if let Some(port) = port {
                return self.ports.remove(&port);
            }
            return None;
        }
    }

    pub(crate) fn next_machine_connection(
        &self,
        machine: MachineId,
        after: Option<Flow>,
    ) -> Option<(Flow, LinkEnd)> {
        self.connections
            .range((
                after.map_or(std::ops::Bound::Unbounded, std::ops::Bound::Excluded),
                std::ops::Bound::Unbounded,
            ))
            .find(|(flow, _)| flow.port.machine == machine)
            .map(|(flow, route)| (*flow, route.post))
    }
    pub(crate) fn return_connection(&mut self, flow: &Flow, post: LinkEnd) {
        if let Some(route) = self
            .connections
            .get_mut(flow)
            .filter(|route| route.post == post)
        {
            route.returned = true;
            route.owner = None;
        }
    }

    pub(crate) fn returned_connection(&self, machine: MachineId) -> Option<(Flow, LinkEnd)> {
        self.connections
            .iter()
            .find(|(flow, route)| flow.port.machine == machine && route.returned)
            .map(|(flow, route)| (*flow, route.post))
    }

    pub(crate) fn next_machine_socket(
        &self,
        machine: MachineId,
        after: Option<Port>,
    ) -> Option<(Port, LinkEnd)> {
        self.bound
            .range((
                after.map_or(std::ops::Bound::Unbounded, std::ops::Bound::Excluded),
                std::ops::Bound::Unbounded,
            ))
            .find(|(port, _)| port.machine == machine)
            .map(|(port, route)| (*port, route.post))
    }
    pub(crate) fn next_machine_listener(
        &self,
        machine: MachineId,
        after: Option<Port>,
    ) -> Option<(Port, ProcId)> {
        self.ports
            .range((
                after.map_or(std::ops::Bound::Unbounded, std::ops::Bound::Excluded),
                std::ops::Bound::Unbounded,
            ))
            .find(|(port, _)| port.machine == machine)
            .map(|(port, owner)| (*port, *owner))
    }
    pub(crate) fn machine_empty(&self, machine: MachineId) -> bool {
        self.next_machine_connection(machine, None).is_none()
            && self.next_machine_socket(machine, None).is_none()
            && self.next_machine_listener(machine, None).is_none()
    }

    /// Gives `flow` back, if it is held for `end`: what a connection proc
    /// does when it ends or is cancelled. A proc whose [`take`](Self::take)
    /// was refused gives back nothing, so the connection that holds the
    /// flow keeps it.
    pub fn give_back(&mut self, flow: &Flow, end: LinkEnd) -> Option<ProcId> {
        if self
            .connections
            .get(flow)
            .is_some_and(|route| route.post == end)
        {
            if let Some(owner) = self.connections.remove(flow).and_then(|route| route.owner) {
                self.aborts.remove(&owner);
                self.keep_alive.remove(&owner);
                // A completed entry remains available even after its transport
                // retires and another connection takes the same tuple.
                if let Some(queued) = self
                    .accepted
                    .get_mut(&flow.port)
                    .and_then(|queue| queue.get_mut(&owner))
                    && queued.ready.is_none()
                {
                    queued.connection = None;
                    return self.holder(&flow.port);
                }
            }
        }
        None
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
    pub(super) fn close_door(&mut self, net: FabricId) -> Option<Door> {
        self.doors.remove(&net)
    }

    pub(crate) fn has_fabric(&self, net: FabricId) -> bool {
        self.doors.get(&net).is_some()
    }

    pub(crate) fn fabric_proc(&self, fabric: FabricId) -> Option<ProcId> {
        self.doors.get(&fabric).and_then(|door| door.proc)
    }

    pub(crate) fn fabric_procs(&self) -> impl Iterator<Item = ProcId> + '_ {
        self.doors.iter().filter_map(|(_, door)| door.proc)
    }

    /// Counts a packet a fabric dropped for going around a loop.
    pub(super) fn count_looped(&mut self) {
        self.looped += 1;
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

    /// Reserves a place before the next SYN is admitted. Half-open and
    /// completed connections occupy the same listener queue.
    pub(super) fn await_handshake(
        &mut self,
        flow: Flow,
        proc: ProcId,
        connection: C,
        limit: usize,
    ) {
        if self.accepted.get(&flow.port).is_none() {
            self.accepted.insert(flow.port, Table::new());
        }
        let queue = self.accepted.get_mut(&flow.port).expect("listener queue");
        queue.insert(
            proc,
            Queued {
                flow,
                limit,
                ready: None,
                charge: None,
                connection: Some(connection),
            },
        );
    }

    fn queued(&self, flow: &Flow) -> Option<&Queued<C>> {
        let owner = self.connections.get(flow)?.owner?;
        self.accepted.get(&flow.port)?.get(&owner)
    }

    fn queued_mut(&mut self, flow: &Flow) -> Option<&mut Queued<C>> {
        let owner = self.connections.get(flow)?.owner?;
        self.accepted.get_mut(&flow.port)?.get_mut(&owner)
    }

    /// Whether this completed connection is still held by the listener.
    pub(crate) fn awaiting_accept(&self, flow: &Flow, proc: ProcId) -> bool {
        self.accepted
            .get(&flow.port)
            .and_then(|queue| queue.get(&proc))
            .is_some_and(|queued| queued.ready.is_some() && queued.connection.is_some())
    }

    /// Whether this connection still occupies a half-open place.
    #[cfg(test)]
    pub(crate) fn handshaking(&self, flow: &Flow) -> bool {
        self.queued(flow)
            .is_some_and(|queued| queued.ready.is_none())
    }

    /// The reserved connection whose handshake just completed.
    pub(crate) fn established(&self, flow: &Flow) -> Option<(Accepted, ProcId)> {
        let queued = self.queued(flow)?;
        (queued.ready.is_none() && queued.connection.is_some()).then_some((
            Accepted {
                flow: *flow,
                proc: self.connections.get(flow)?.owner?,
            },
            self.holder(&flow.port)?,
        ))
    }

    /// Makes a reserved connection available in completion order.
    pub(crate) fn queue_accepted(&mut self, accepted: Accepted) {
        let queued = self
            .accepted
            .get_mut(&accepted.flow.port)
            .and_then(|queue| queue.get_mut(&accepted.proc))
            .expect("reserved connection");
        queued.ready = Some(self.next_accept);
        self.next_accept = self.next_accept.checked_add(1).expect("accept order fits");
    }

    /// Takes the oldest completed connection and its program handle together.
    pub(crate) fn take_accepted(&mut self, port: &Port) -> Option<(Accepted, C)> {
        let queue = self.accepted.get_mut(port)?;
        let proc = queue
            .iter()
            .filter(|(_, queued)| queued.charge.is_some() && queued.connection.is_some())
            .filter_map(|(proc, queued)| queued.ready.map(|ready| (ready, *proc)))
            .min_by_key(|(ready, _)| *ready)?
            .1;
        let queued = queue.get_mut(&proc).expect("completed connection");
        Some((
            Accepted {
                flow: queued.flow,
                proc,
            },
            queued.connection.take()?,
        ))
    }

    /// The completed connections waiting for the program.
    pub fn accepted(&self, port: &Port) -> usize {
        self.accepted.get(port).map_or(0, |queue| {
            queue
                .iter()
                .filter(|(_, queued)| queued.ready.is_some() && queued.connection.is_some())
                .count()
        })
    }

    /// All connections waiting for the program, including half-open ones.
    pub fn pending(&self, port: &Port) -> usize {
        self.accepted.get(port).map_or(0, |queue| {
            queue
                .iter()
                .filter(|(_, queued)| queued.connection.is_some())
                .count()
        })
    }

    /// Half-open connections from a peer on this listener.
    pub fn pending_peer(&self, port: &Port, peer: IpAddr) -> usize {
        self.accepted.get(port).map_or(0, |queue| {
            queue
                .iter()
                .filter(|(_, queued)| {
                    queued.flow.remote.ip() == peer
                        && queued.ready.is_none()
                        && queued.connection.is_some()
                })
                .count()
        })
    }

    /// Whether the listener has paid this connection's place.
    pub(crate) fn handshake_paid(&self, flow: &Flow) -> bool {
        self.queued(flow)
            .is_none_or(|queued| queued.charge.is_some() || queued.connection.is_none())
    }

    /// A pending handshake may complete only into a paid accept place.
    pub(crate) fn completion_room(&self, flow: &Flow) -> Option<bool> {
        let queued = self.queued(flow)?;
        queued.connection.as_ref()?;
        Some(queued.charge.is_some() && self.accepted(&flow.port) < queued.limit)
    }

    /// The program's handle while the connection occupies its accept place.
    pub fn pending_connection(&mut self, flow: &Flow) -> Option<&mut C> {
        self.queued_mut(flow)?.connection.as_mut()
    }

    /// Takes a connection whose application already runs in its proc.
    /// The listener releases its slot's charge on its next step.
    pub fn take_connection(&mut self, flow: &Flow) -> Option<C> {
        self.queued_mut(flow)?.connection.take()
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
    /// What a program receives with an accepted connection.
    type Connection;

    /// The stdlib's network state.
    fn network(&mut self) -> &mut NetState<Self::Connection>;

    /// The machine's TCP policy, including packets for unbound ports.
    fn tcp_settings(&mut self, machine: MachineId) -> crate::stdlib::network::tcp::Settings {
        let _ = machine;
        crate::stdlib::network::tcp::Settings::default()
    }

    /// Whether the network prevents other peers from spoofing this source.
    fn isolated_peer(&mut self, machine: MachineId, peer: IpAddr) -> bool {
        let _ = (machine, peer);
        false
    }

    /// A validated packet reached a closed transport port.
    fn port_refused(&mut self, port: Port, peer: SocketAddr, local: SocketAddr) {
        let _ = (port, peer, local);
    }

    /// The owner of a bound port has retired.
    fn port_released(&mut self, port: Port) {
        let _ = port;
    }

    /// Observes transport lifetime independently of the stream's reads.
    fn connection_changed(
        &mut self,
        flow: Flow,
        proc: ProcId,
        change: super::tcp::ConnectionChange,
        handshake: Option<&super::tcp::Handshake>,
    ) {
        let _ = (flow, proc, change, handshake);
    }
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

impl<S: Listeners<L>, P: From<Lease>, L: super::net::Listener> Step<S, P> for Listen<L> {
    type Output = Result<LinkEnd, InUse>;

    fn step(&mut self, env: &mut Env<'_, S, P>) -> Poll<Result<LinkEnd, InUse>> {
        let node = self
            .listener
            .as_ref()
            .expect("a listen is stepped once")
            .queue_node();
        let Poll::Ready(bound) = (Bind {
            port: self.port,
            node,
            owned: true,
        })
        .step(env) else {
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
}

impl TakeAccepted {
    /// A take of the connections accepted on `port`, rung at the read end
    /// `inbox` of the inbox the program listens with.
    pub fn new(port: Port) -> TakeAccepted {
        TakeAccepted { port }
    }
}

impl<S: Network, P> Step<S, P> for TakeAccepted {
    type Output = Option<(Accepted, S::Connection)>;

    fn step(&mut self, env: &mut Env<'_, S, P>) -> Poll<Self::Output> {
        let Some(owner) = env.state().network().holder(&self.port) else {
            return Poll::Ready(None);
        };
        let me = env.id();
        env.state().network().accepting.insert(self.port, me);
        match env.state().network().take_accepted(&self.port) {
            Some(accepted) => {
                env.ring(owner);
                Poll::Ready(Some(accepted))
            }
            None => Poll::Pending,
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
    node: Option<BudgetId>,
    owned: bool,
}

impl Bind {
    /// A bind of `port`.
    pub fn new(port: Port) -> Bind {
        Bind {
            port,
            node: None,
            owned: false,
        }
    }
}

impl<S: Network, P: From<Lease>> Step<S, P> for Bind {
    type Output = Result<LinkEnd, InUse>;

    fn step(&mut self, env: &mut Env<'_, S, P>) -> Poll<Result<LinkEnd, InUse>> {
        if env.state().network().held(&self.port) {
            return Poll::Ready(Err(InUse::Port(self.port)));
        }
        let (mine, held) = env.link(None);
        let part = Lease {
            port: self.port,
            end: held,
            parent: self.owned.then(|| env.id()),
        };
        let lease = match (self.owned, self.node) {
            (true, Some(node)) => env.spawn_in(node, part),
            (true, None) => env.spawn(part),
            (false, _) => env.spawn_free(part),
        };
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
    parent: Option<ProcId>,
}

impl Lease {
    /// Gives the port back, with the connections accepted on it that no
    /// program took.
    fn give_back<S: Network, P>(&self, env: &mut Env<'_, S, P>) {
        let id = env.id();
        let network = env.state().network();
        let released = network.ports.remove(&self.port) == Some(id);
        let waiting = network.accepting.remove(&self.port);
        let mut queue = network.accepted.remove(&self.port).unwrap_or_default();
        while let Some((proc, queued)) = queue.pop_first() {
            if let Some(charge) = queued.charge {
                env.release(charge);
            }
            if queued.connection.is_some() && queued.ready.is_some() {
                env.state().network().abort(proc);
                env.ring(proc);
            }
        }
        if let Some(waiting) = waiting {
            env.ring(waiting);
        }
        if released {
            env.state().port_released(self.port);
        }
        if let Some(parent) = self.parent {
            env.ring(parent);
        }
    }

    fn accept<S: Network, P>(&self, env: &mut Env<'_, S, P>) {
        let mut queue = env
            .state()
            .network()
            .accepted
            .remove(&self.port)
            .unwrap_or_default();
        let mut next = queue.first().map(|(proc, _)| *proc);
        let mut ready = false;
        let mut freed = false;
        while let Some(proc) = next {
            let queued = queue.get_mut(&proc).expect("queued connection");
            if queued.connection.is_none() {
                if let Some(charge) = queued.charge.take() {
                    env.release(charge);
                }
            } else if queued.charge.is_none() {
                queued.charge = env
                    .room()
                    .try_charge(std::mem::size_of::<(ProcId, Queued<S::Connection>)>());
                if queued.charge.is_some() {
                    env.ring(proc);
                }
                if queued.charge.is_none() {
                    env.state().network().abort(proc);
                    env.ring(proc);
                    queued.connection = None;
                }
            }
            let remove = queued.connection.is_none();
            ready |= !remove && queued.ready.is_some();
            next = queue
                .range((std::ops::Bound::Excluded(proc), std::ops::Bound::Unbounded))
                .next()
                .map(|(proc, _)| *proc);
            if remove {
                freed = true;
                queue.remove(&proc);
            }
        }
        if freed {
            for (proc, queued) in queue.iter() {
                if queued.ready.is_none() {
                    env.ring(*proc);
                }
            }
        }
        if !queue.is_empty() {
            env.state().network().accepted.insert(self.port, queue);
        }
        if ready && let Some(waiting) = env.state().network().accepting.get(&self.port).copied() {
            env.ring(waiting);
        }
    }
}

impl<S: Network, P> Step<S, P> for Lease {
    type Output = ();

    fn step(&mut self, env: &mut Env<'_, S, P>) -> Poll<()> {
        loop {
            match env.recv(self.end) {
                Ok(Some(dropped)) => drop(dropped),
                Ok(None) => {
                    self.accept(env);
                    return Poll::Pending;
                }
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
        type Connection = ();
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
        type Transport = fictionet::stdlib::network::tcp::TcpLayer<Self::Segments>;
        type Factory = fictionet::stdlib::network::tcp::Native;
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
        let mut network: NetState = NetState::default();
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
    #[test]
    fn time_wait_overflow_retires_the_oldest_dropped_flow_only() {
        let (mut world, machine) = hosts();
        let local: IpAddr = "192.0.2.1".parse().unwrap();
        let port = web(machine);
        let mut entries = Vec::new();
        for remote_port in 1000..1003 + crate::stdlib::network::tcp::MAX_TIME_WAIT as u16 {
            let flow = Flow {
                port,
                local,
                remote: client(1, remote_port),
            };
            let owner = world.spawn(None, Host::Connection { flow, end: None });
            entries.push((flow, owner));
        }
        assert_eq!(world.step(world.now()), Ok(Turn::Settled));
        for &(flow, owner) in &entries {
            world.state_mut().network.own_connection(flow, owner);
        }
        // The first is held by its application. The second enters TIME-WAIT last.
        for &(flow, _) in &entries[2..entries.len() - 1] {
            assert!(world.state_mut().network.time_wait(flow).is_none());
        }
        let expired = world
            .state_mut()
            .network
            .time_wait(entries[1].0)
            .expect("one flow exceeds the cap");
        assert_eq!(expired, entries[2].1);
        assert!(matches!(
            world.state_mut().network.take_abort(expired),
            Some(Terminate::Retire)
        ));
        world.cancel(expired);
        assert!(world.state().network.connection(&entries[2].0).is_none());
        assert!(
            world.state().network.connection(&entries[0].0).is_some(),
            "a live application is never evicted"
        );
        assert!(
            world.state().network.connection(&entries[1].0).is_some(),
            "entry order does not follow socket age"
        );
        assert_eq!(
            world
                .state()
                .network
                .connections
                .iter()
                .filter(|(_, route)| route.time_wait.is_some())
                .count(),
            crate::stdlib::network::tcp::MAX_TIME_WAIT
        );
        let fork = world.fork();
        assert_eq!(
            fork.state()
                .network
                .connections
                .iter()
                .filter(|(_, route)| route.time_wait.is_some())
                .count(),
            crate::stdlib::network::tcp::MAX_TIME_WAIT
        );
    }
}
