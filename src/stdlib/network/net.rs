//! [`Fabric`]: the network proc, which forwards packets through a graph of
//! elements.
//!
//! A world's network is one proc. Its forwarding parts, such as a
//! [`Router`] and a [`Lan`], are elements: values called one after another
//! in the proc's step, with no queue and no proc between them. Each
//! element has numbered [`Plug`]s, and the net keeps a table from each
//! element's plug to where a packet sent out of it goes next: another
//! element's plug, or a link end that leads out of the net, such as an
//! attachment's or a machine's. A packet that arrives at one of those ends
//! goes in at the plug it is wired to.
//!
//! [`Fabric::step`](Step::step) takes the packets waiting at each of its
//! ends and follows each through the table, calling one element after
//! another, until it leaves on an end or an element keeps or drops it. A
//! packet an element sends goes on a work list inside the net, never into
//! a call of the next element, so a loop of elements runs no deeper than
//! one call. After [`TURN`] packets from one end, or once it has handed on
//! about [`TURN`] packets in all, it yields with [`Env::again`], so one
//! busy sandbox, or a broadcast flooded to many members, does not hold the
//! world.
//!
//! # Wiring
//!
//! A net is built before it runs: [`Fabric::add`] adds an element, and
//! [`Fabric::plug`] wires a link end to it in a [`Role`], such as a route of
//! a router, which gives the end a plug of that element. [`Fabric::join`]
//! wires two elements to each other. An end wired before the net runs
//! must belong to no proc: the net takes each in its first step. What an
//! element sends or asks for as it takes a plug before the net runs is
//! carried out in that first step too, as it is while the net runs.
//!
//! # Changes while it runs
//!
//! An end made while the net runs, such as an attachment's, reaches it
//! as a [`Change`] in the world's [`NetState`], under the net's
//! [`FabricId`]. A change is plain data, so it forks with the world. The
//! net applies queued changes at the start of each step. Both [`Ring`]
//! and the owner's [`change`] ring the net's proc through the core bell.
//!
//! An end in a change belongs to no proc, as an end wired before the net
//! runs does: the net takes it when it applies the change.
//!
//! # Elements
//!
//! [`Elem`] is the stdlib's elements as one enum, and the type a `Fabric`
//! takes by default. A world with elements of its own writes its own enum
//! and implements [`Element`] for it, so the net calls each element with
//! no erasure.

pub(crate) mod host;
mod lan;
mod router;
#[cfg(test)]
mod tests;

use std::net::IpAddr;
use std::ops::Bound::{Excluded, Included, Unbounded};
use std::task::Poll;

use fictionet::Packet;
use fictionet::time::Instant;
use fictionet::world::{BudgetId, Env, LinkEnd, ProcId, Room, Step, World};
use fictionet_buf::{Fifo, Fork, Table};

use super::route::Prefix;
use super::state::{ElementKey, MachineId, NetState, Network};

/// The most packets the net takes from one end in one step, and about the
/// most it hands on in one step, before it lets the rest of the world run
/// and steps again in the same turn.
pub use fictionet::world::TURN;
pub use host::{EndHost, Listener, Programs};
pub use lan::Lan;
pub use router::Router;

/// One of an element's numbered connections: a packet comes in at a plug
/// and is sent out of one. The net gives an element its plugs, in the
/// order they are wired, starting at 0.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Fork)]
pub struct Plug(pub u32);

/// One element of a net, named by [`Fabric::add`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Fork)]
pub struct ElementId(u32);

/// One net in a world, named by [`NetState::add_fabric`]: what a [`Change`]
/// is queued under.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Fork)]
pub struct FabricId(u32);

impl FabricId {
    /// The `n`th net of a world.
    pub(super) fn new(n: u32) -> FabricId {
        FabricId(n)
    }
}

/// Where a packet sent out of a plug goes next.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Fork)]
pub enum Hop {
    /// In at a plug of an element.
    Element(ElementId, Plug),
    /// Out of the net, on a link end the net holds.
    End(LinkEnd),
    /// To a machine.
    Machine(MachineId),
}

/// A node of a fabric: an element or a machine.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Fork)]
pub enum Node {
    /// An element.
    Element(ElementId),
    /// A machine.
    Machine(MachineId),
}

/// What a plug is to the element it joins.
#[derive(Clone, Debug, PartialEq, Eq, Hash, Fork)]
pub enum Role {
    /// A router's route: packets for any of the prefixes go out of the
    /// plug. A prefix routed already moves to it.
    Route(Vec<Prefix>),
    /// A router's way out for packets no route matches, in either family.
    Fallback,
    /// A LAN's member at this unicast address of its subnet.
    Member(IpAddr),
    /// A LAN's way out of its subnet.
    Gateway,
    /// The end of one attached sandbox, which an element of the
    /// author's own serves, such as a sandbox's filter. The stdlib's
    /// router and LAN refuse it.
    Attachment,
}

/// What an element sends in one call, and what it asks of the net.
#[derive(Default, Fork)]
pub struct Out {
    /// Each packet sent, and the plug it goes out of.
    sent: Vec<(Plug, Packet)>,
    /// The plugs the element no longer uses, whose ends the net closes.
    unplugged: Vec<Plug>,
    /// When the element asks to be woken, the earliest asked.
    wake: Option<Instant>,
    /// The routes the element asks of the element at the other side of a
    /// plug, by its plug.
    routes: Vec<(Plug, Vec<Prefix>)>,
}

impl Out {
    /// Sends `packet` out of `plug`. A plug that is not wired drops it.
    pub fn send(&mut self, plug: Plug, packet: Packet) {
        self.sent.push((plug, packet));
    }

    /// Unplugs `plug`: the net closes the end wired there, or tells the
    /// element wired there that its plug closed.
    pub fn unplug(&mut self, plug: Plug) {
        self.unplugged.push(plug);
    }

    /// Asks the net to call [`Element::on_wake`] at `at`, or earlier if
    /// asked for an earlier time in the same call.
    pub fn wake_at(&mut self, at: Instant) {
        let wake = self.wake.get_or_insert(at);
        *wake = (*wake).min(at);
    }

    /// Asks the element joined at `plug` to route `prefixes` to this
    /// element, as a [`Role::Route`] for its side of the join: a router
    /// then sends packets for them in at `plug`. Nothing happens when
    /// `plug` is not joined to an element, or that element refuses.
    pub fn route(&mut self, plug: Plug, prefixes: Vec<Prefix>) {
        self.routes.push((plug, prefixes));
    }
}

/// What a machine sends in one call, and when it asks to be woken. A
/// machine has one wire and no plugs, so what it sends has no plug to
/// name.
#[derive(Default)]
pub struct MachineOut {
    /// Each packet sent, in order.
    sent: Vec<Packet>,
    /// When the machine asks to be woken, the earliest asked.
    wake: Option<Instant>,
}

impl MachineOut {
    /// Sends `packet` in through the machine's wire.
    pub fn send(&mut self, packet: Packet) {
        self.sent.push(packet);
    }

    /// Takes the packets produced by a composed machine.
    pub(crate) fn drain(&mut self) -> impl Iterator<Item = Packet> + '_ {
        self.sent.drain(..)
    }

    /// Asks the fabric to call [`Machine::on_wake`] at `at`, or earlier if
    /// asked for an earlier time in the same call.
    pub fn wake_at(&mut self, at: Instant) {
        let wake = self.wake.get_or_insert(at);
        *wake = (*wake).min(at);
    }
}

/// A part of a net that forwards packets: given each packet that comes in
/// at one of its plugs, it sends what it lets through out of its plugs.
///
/// `room` is the fabric's budget node, as the fabric's step reaches it.
/// An element that keeps packets past the call, such as a delay's queue,
/// charges what it keeps there and gives it back when it lets them go;
/// one that keeps nothing ignores it.
pub trait Element {
    /// Takes `packet`, which came in at `from`, at time `now`.
    fn forward(
        &mut self,
        now: Instant,
        from: Plug,
        packet: Packet,
        room: &mut Room<'_>,
        out: &mut Out,
    );

    /// Called at the time the element last asked for with
    /// [`Out::wake_at`], for an element that holds packets.
    fn on_wake(&mut self, now: Instant, room: &mut Room<'_>, out: &mut Out) {
        let _ = (now, room, out);
    }

    /// Wires `plug` to the element in `role`. False, and the plug is
    /// unwired, when the element has no such role or refuses it. A role
    /// that takes a plug's place, such as a route for a prefix routed
    /// already, unplugs the plug it replaces when nothing else uses it.
    fn plug(&mut self, plug: Plug, role: Role, out: &mut Out) -> bool;

    /// What was wired at `plug` closed: the element forgets the plug.
    /// `ending` is what the fabric knows of how it ended: for the end of
    /// an attachment, the frames dropped outside the world.
    fn closed(&mut self, now: Instant, plug: Plug, ending: &Ending);

    /// The fabric takes the element out, as when one of the ends of an
    /// element it opened closes, or the fabric ends: it gives back to
    /// `room` what it charged there and still holds. What it holds is
    /// lost.
    fn retire(&mut self, now: fictionet::time::Instant, room: &mut Room<'_>) {
        let _ = (now, room);
    }
}

/// What the fabric knows of how something wired to a plug ended, which it
/// tells the element in [`Element::closed`]. Everything in it is zero but
/// for the end of an attachment whose owner left a note of it in the
/// world's [`NetState`] when it detached the attachment
/// ([`NetState::ended`]).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash, Fork)]
pub struct Ending {
    /// The frames dropped outside the world.
    pub dropped: Dropped,
}

impl Ending {
    /// An ending the fabric knows nothing of.
    pub const NONE: Ending = Ending {
        dropped: Dropped {
            oversized: 0,
            unpaid: 0,
        },
    };
}

/// The frames an attachment's sandbox sent that were dropped before world
/// code could read them, by why.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash, Fork)]
pub struct Dropped {
    /// Frames larger than the whole limit of the node that pays for the
    /// attachment, which could never fit there
    /// ([`World::dropped`](fictionet::world::World::dropped)).
    pub oversized: u64,
    /// Frames too long for a block that the sandbox's budget had no room
    /// to copy out whole, dropped as they were read from its socket.
    pub unpaid: u64,
}

/// A machine in a fabric: where packets for its addresses end, and where
/// the packets its connections send begin.
///
/// An element sees a packet, a plug and the time, and nothing else. A
/// machine has the env of the fabric's proc, since it works with the
/// world: it finds a connection in the world's connection table
/// ([`NetState::connection`]) and sends the packet to that connection's
/// inbox, and it spawns the proc of a connection it accepts.
///
/// A machine is named by its [`MachineId`] in the world's [`NetState`],
/// and what it is, such as its addresses and what listens on it, is in
/// the world's state. The fabric makes the machine from that state when
/// it is attached ([`Machine::open`]), so attaching one, before the
/// fabric runs or as a [`Change::Attach`] while it runs, carries only
/// ids, and a fork attaches the same machine.
///
/// A machine has one wire into the fabric, a plug of the element it is
/// attached to: what it sends ([`MachineOut::send`]) goes in there. The
/// fabric makes each machine an inbox as it opens it, and gives the
/// machine its post end. Its connections post the packets they send
/// there, and the fabric reads it and hands each packet to the machine
/// ([`Machine::depart`]), so the machine's own IP layer sees what leaves
/// as well as what arrives. What the machine sends then goes in through
/// its wire. A machine
/// that is detached ([`Change::Detach`]), or whose plug its element gives
/// up, is dropped, and its inbox closes.
pub trait Machine<S, P>: Sized {
    /// The machine `machine`, made from the world's state as the fabric
    /// attaches it. Its connections post what they send to `post`. `None`
    /// when the world has no such machine of this type: the attach is
    /// refused.
    fn open(env: &mut Env<'_, S, P>, machine: MachineId, post: LinkEnd) -> Option<Self>;

    /// Takes `packet`, which the fabric sent to the machine.
    fn arrive(&mut self, env: &mut Env<'_, S, P>, packet: Packet, out: &mut MachineOut);

    /// Runs commands submitted by the machine's programs.
    fn run(&mut self, env: &mut Env<'_, S, P>, out: &mut MachineOut) {
        let _ = (env, out);
    }

    /// Releases the machine's work and charges when its path retires.
    fn cancel(self, env: &mut Env<'_, S, P>) {
        let _ = env;
    }

    /// Takes `packet`, which one of the machine's connections posted to its
    /// inbox, on its way out: what the machine sends goes in through its
    /// wire. The default sends it as it is.
    fn depart(&mut self, env: &mut Env<'_, S, P>, packet: Packet, out: &mut MachineOut) {
        let _ = env;
        out.send(packet);
    }

    /// Called at the time the machine last asked for with
    /// [`MachineOut::wake_at`].
    fn on_wake(&mut self, env: &mut Env<'_, S, P>, out: &mut MachineOut) {
        let _ = (env, out);
    }
}

/// No machine: the machine type of a fabric of elements alone. It refuses
/// every attach.
#[derive(Debug, PartialEq, Eq, Hash)]
pub enum NoMachine {}

impl<S, P> Machine<S, P> for NoMachine {
    fn open(_: &mut Env<'_, S, P>, _: MachineId, _: LinkEnd) -> Option<NoMachine> {
        None
    }

    fn arrive(&mut self, _: &mut Env<'_, S, P>, _: Packet, _: &mut MachineOut) {
        match *self {}
    }
}

impl Fork for NoMachine {
    fn fork(&self) -> NoMachine {
        match *self {}
    }
}

/// How a fabric makes an element while it runs, from what the world keeps
/// under an [`ElementKey`] ([`Change::Open`]), as a machine is made from
/// the world's state ([`Machine::open`]).
pub trait Open<S, P>: Sized {
    /// The element the world keeps under `key`, or `None` when it keeps
    /// none of this type there: the open is refused.
    fn open(env: &mut Env<'_, S, P>, key: ElementKey) -> Option<Self>;
}

/// The stdlib's elements, as one enum: the element type a [`Fabric`] takes
/// by default.
#[derive(Fork)]
pub enum Elem {
    /// A router: see [`Router`].
    Router(Router),
    /// A LAN: see [`Lan`].
    Lan(Lan),
}

impl Element for Elem {
    fn forward(
        &mut self,
        now: Instant,
        from: Plug,
        packet: Packet,
        room: &mut Room<'_>,
        out: &mut Out,
    ) {
        match self {
            Elem::Router(router) => router.forward(now, from, packet, room, out),
            Elem::Lan(lan) => lan.forward(now, from, packet, room, out),
        }
    }

    fn on_wake(&mut self, now: Instant, room: &mut Room<'_>, out: &mut Out) {
        match self {
            Elem::Router(router) => router.on_wake(now, room, out),
            Elem::Lan(lan) => lan.on_wake(now, room, out),
        }
    }

    fn plug(&mut self, plug: Plug, role: Role, out: &mut Out) -> bool {
        match self {
            Elem::Router(router) => router.plug(plug, role, out),
            Elem::Lan(lan) => lan.plug(plug, role, out),
        }
    }

    fn closed(&mut self, now: Instant, plug: Plug, ending: &Ending) {
        match self {
            Elem::Router(router) => router.closed(now, plug, ending),
            Elem::Lan(lan) => lan.closed(now, plug, ending),
        }
    }

    fn retire(&mut self, now: fictionet::time::Instant, room: &mut Room<'_>) {
        match self {
            Elem::Router(router) => router.retire(now, room),
            Elem::Lan(lan) => lan.retire(now, room),
        }
    }
}

/// The stdlib's elements are made before a fabric runs: it opens none
/// while it runs.
impl<S, P> Open<S, P> for Elem {
    fn open(_: &mut Env<'_, S, P>, _: ElementKey) -> Option<Elem> {
        None
    }
}

impl From<Router> for Elem {
    fn from(router: Router) -> Elem {
        Elem::Router(router)
    }
}

impl From<Lan> for Elem {
    fn from(lan: Lan) -> Elem {
        Elem::Lan(lan)
    }
}

/// A change to a running net, queued in the world's [`NetState`] for the
/// net to apply in its next step.
#[derive(Debug, PartialEq, Eq, Hash, Fork)]
pub enum Change {
    /// Runs the commands waiting for an attached machine.
    Run {
        /// The machine whose programs submitted commands.
        machine: MachineId,
    },
    /// Wire `end`, which belongs to no proc, to `element` in `role`.
    Plug {
        /// The element.
        element: ElementId,
        /// The end, which the net takes.
        end: LinkEnd,
        /// What the end is to the element.
        role: Role,
    },
    /// Make machine `machine` from the world's state ([`Machine::open`])
    /// and attach it to `element` in `role`. Nothing happens when the
    /// fabric has no element `element`, the machine is attached already,
    /// the element refuses the role, or the world has no such machine.
    Attach {
        /// The machine, as the world's state names it.
        machine: MachineId,
        /// The element.
        element: ElementId,
        /// What the machine is to the element.
        role: Role,
        /// An element opened between the machine and its attachment.
        /// It retires with the machine.
        through: Option<ElementKey>,
    },
    /// Make an element from what the world keeps under `key` ([`Open`]),
    /// join it to an element if `join` names one, and wire each end in
    /// `plugs`, each of which belongs to no proc, to it in its role. A
    /// join comes first: the new element's side of it is its first plug,
    /// in [`Role::Gateway`], and the joined element's side is in the role
    /// `join` names. An element joined to a router in a route with no
    /// prefix yet asks for its routes later ([`Out::route`]). When any of
    /// its ends closes, the element goes: each of its other plugs is
    /// unwired, which closes their ends and tells the joined element.
    /// Nothing is made, and every end closes, when the fabric has no
    /// element to join, the world keeps no element under `key`, or an
    /// element refuses a role.
    Open {
        /// What the element is made from, as the world's state names it.
        key: ElementKey,
        /// The element it joins, and what the new element is to it: for
        /// a router, a [`Role::Route`], with no prefix yet if the element
        /// asks for its routes later; for a LAN, a [`Role::Member`].
        join: Option<(ElementId, Role)>,
        /// The ends, which the net takes, each with what it is to the new
        /// element.
        plugs: Vec<(LinkEnd, Role)>,
    },
    /// Drop machine `machine`: its plug is unwired, and its inbox closes,
    /// so what its connections send from then on goes nowhere.
    Detach {
        /// The machine.
        machine: MachineId,
    },
    /// End the net: it forgets itself in the world's state and finishes,
    /// and every end it holds closes as it retires.
    Stop,
}

/// Why a fabric refused to attach a machine
/// ([`NetState::refused_attaches`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Fork)]
pub enum AttachRefused {
    /// The fabric has no such element.
    NoElement,
    /// The machine is attached already.
    Attached,
    /// The element refused the role.
    Role,
    /// The world has no such machine of the fabric's machine type
    /// ([`Machine::open`] gave `None`).
    NoMachine,
}

/// Why a fabric refused to open an element ([`NetState::refused_opens`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Fork)]
pub enum OpenRefused {
    /// The fabric has no element to join it to.
    NoJoin,
    /// The world keeps no element of the fabric's element type under the
    /// key ([`Open::open`] gave `None`).
    NoElement,
    /// The new element, or the one it joins, refused its role.
    Role,
}

impl Change {
    /// The ends the change hands the net.
    fn into_ends(self) -> Vec<LinkEnd> {
        match self {
            Change::Plug { end, .. } => vec![end],
            Change::Open { plugs, .. } => plugs.into_iter().map(|(end, _)| end).collect(),
            Change::Attach { .. } | Change::Detach { .. } | Change::Run { .. } | Change::Stop => {
                Vec::new()
            }
        }
    }
}

/// The changes waiting for a net and the proc that applies them.
#[derive(Default, PartialEq, Eq, Hash, Fork)]
pub(super) struct Door {
    changes: Fifo<Change>,
    pub(super) proc: Option<ProcId>,
}

impl Door {
    pub(super) fn queue(&mut self, change: Change) {
        self.changes.push_back(change);
    }
}

/// Closes `end`, which belongs to no proc, as a step of `env`'s proc.
fn close_unowned<S, P>(env: &mut Env<'_, S, P>, end: LinkEnd) {
    env.take(end);
    env.close(end);
}

/// One walk round the keys of a table, from a start key to the key before
/// it, in key order. Each next key is looked up in the table as it is
/// then, so the walk sees what the steps between changed: a key removed
/// before its turn is not visited, and a key's place never shifts as an
/// index's would.
struct Round<K> {
    /// The key the walk started at.
    start: K,
    /// The key last given, if any since the walk began or wrapped.
    at: Option<K>,
    /// The walk has passed the last key and goes on from the first.
    wrapped: bool,
}

impl<K: Ord + Copy> Round<K> {
    /// A walk round `table` that starts at `from`, or at the first key after
    /// it when `from` is gone, wrapping to the first key; at the first key
    /// when there is no `from`. `None` for an empty table.
    fn at<V>(table: &Table<K, V>, from: Option<K>) -> Option<Round<K>> {
        let found = from.and_then(|from| table.range((Included(from), Unbounded)).next());
        let (&start, _) = found.or_else(|| table.first())?;
        Some(Round {
            start,
            at: None,
            wrapped: false,
        })
    }

    /// The key after this walk's start in `table`, where the next walk
    /// starts when this one is not cut short; `None` wraps to the first.
    fn following<V>(&self, table: &Table<K, V>) -> Option<K> {
        table
            .range((Excluded(self.start), Unbounded))
            .next()
            .map(|(&key, _)| key)
    }

    /// The next key of `table` in the walk.
    fn next<V>(&mut self, table: &Table<K, V>) -> Option<K> {
        if !self.wrapped {
            let from = self.at.map_or(Included(self.start), Excluded);
            if let Some((&key, _)) = table.range((from, Unbounded)).next() {
                self.at = Some(key);
                return Some(key);
            }
            self.wrapped = true;
            self.at = None;
        }
        let from = self.at.map_or(Unbounded, Excluded);
        let (&key, _) = table.range((from, Excluded(self.start))).next()?;
        self.at = Some(key);
        Some(key)
    }
}

#[derive(Clone, Copy, Fork)]
enum Input {
    Element(ElementId, Plug),
    Machine(MachineId),
}

/// What a [`Fabric`] holds: elements, the table of where each plug leads, and
/// the link ends it holds.
#[derive(Fork)]
struct Graph<E, M> {
    /// Its name in the world's state, from [`NetState::add_fabric`], once it
    /// is started.
    id: Option<FabricId>,
    elements: Table<ElementId, E>,
    /// The id the next element gets.
    next: u32,
    /// The next plug of each element.
    plugs: Table<ElementId, u32>,
    /// Where each wired plug leads.
    graph: Table<(ElementId, Plug), Hop>,
    /// Where each attachment or machine inbox enters the fabric.
    ends: Table<LinkEnd, Input>,
    /// The time each node asked to be woken at, by time and node.
    wakes: Table<(Instant, Node), ()>,
    /// The time each node asked to be woken at, by node.
    wake_of: Table<Node, Instant>,
    /// Each machine the fabric has opened.
    machines: Table<MachineId, M>,
    /// Where what each attached machine sends goes.
    wire_of: Table<MachineId, Hop>,
    /// The read end of each open machine's inbox.
    inbox_of: Table<MachineId, LinkEnd>,
    /// Each element opened while the net runs ([`Change::Open`]): when
    /// any of its ends closes, the element goes.
    opened: Table<ElementId, Option<MachineId>>,
    /// The inbox and the end the next step starts its reading at, by key:
    /// the one after where the last step started, so that, when a link
    /// they lead to fills, no inbox or end always comes first, or the one
    /// a step cut short left a packet waiting at. A key keeps its place
    /// when others are attached or detached. `None` starts at the first.
    ends_from: Option<LinkEnd>,
    /// The packets this step has handed on, out of the net on an end or
    /// to a machine, since it began to read: once one more packet could
    /// take it past [`TURN`], the step takes no more.
    sent: usize,
    /// Whether the initial wiring has been opened.
    started: bool,
    /// The packets on their way through the elements in this step.
    work: Fifo<Work>,
    /// What each element did as it took a plug before the net ran, which
    /// its first step carries out, in order, as it does what an element
    /// does while it runs.
    pending: Vec<(ElementId, Out)>,
}

/// A packet on its way to a node.
#[derive(Fork)]
enum Work {
    /// In at a plug of an element, having passed this many nodes.
    Element(ElementId, Plug, Packet, u32),
    /// To a machine, having passed this many nodes.
    Machine(MachineId, Packet, u32),
}

/// The network proc: elements and machines, the table of where each plug
/// leads, and the link ends it holds. See the [module](self).
///
/// What it holds is behind one `Box`, so the proc slot stays the size of
/// a pointer for this arm.
#[derive(Fork)]
pub struct Fabric<E = Elem, M = NoMachine>(Box<Graph<E, M>>);

impl<E: Element, M> Default for Fabric<E, M> {
    fn default() -> Fabric<E, M> {
        Fabric::new()
    }
}

impl<E: Element, M> Fabric<E, M> {
    /// A net with no elements. It runs once started, as a proc of its
    /// own: with [`Start`] from a proc, or with [`start`] by the world's
    /// owner.
    pub fn new() -> Fabric<E, M> {
        Fabric(Box::new(Graph::new()))
    }

    /// The machine `id`, once the fabric has opened it.
    pub fn machine(&self, id: MachineId) -> Option<&M> {
        self.0.machines.get(&id)
    }

    /// Attaches machine `machine` of the world's state to `element` in
    /// `role`: packets the element sends out of the plug it gives the
    /// machine go to the machine, and what the machine sends goes in at
    /// that plug. The fabric makes the machine ([`Machine::open`]) in its
    /// first step, and unwires it then if the world has no such machine.
    /// False, and the machine is not attached, when the element refuses
    /// the role.
    ///
    /// # Panics
    ///
    /// If the fabric has no element `element`, or the machine is attached
    /// already.
    pub fn attach(&mut self, machine: MachineId, element: ElementId, role: Role) -> bool {
        assert!(
            self.0.wire_of.get(&machine).is_none(),
            "a machine is attached once"
        );
        let mut out = Out::default();
        let Some(plug) = self.0.wire(element, Hop::Machine(machine), role, &mut out) else {
            return false;
        };
        self.0.wire_of.insert(machine, Hop::Element(element, plug));
        self.0.pending.push((element, out));
        true
    }

    /// Its name in the world's state, once it is started.
    pub fn id(&self) -> Option<FabricId> {
        self.0.id
    }

    /// Adds `element`, with no plugs.
    pub fn add(&mut self, element: impl Into<E>) -> ElementId {
        self.0.add(element)
    }

    /// The element `id`, if the net has it.
    pub fn element(&self, id: ElementId) -> Option<&E> {
        self.0.elements.get(&id)
    }

    /// Wires `end`, which belongs to no proc, to `element` in `role`. The
    /// net takes the end in its first step. False, and the end is not
    /// wired, when the element refuses the role; the caller still has the
    /// end.
    ///
    /// # Panics
    ///
    /// If the net has no element `element`.
    pub fn plug(&mut self, element: ElementId, end: LinkEnd, role: Role) -> bool {
        self.0.plug(element, end, role)
    }

    /// Wires elements `a` and `b` to each other, each in its role. False,
    /// and nothing is wired, when either refuses.
    ///
    /// # Panics
    ///
    /// If the net has no element `a` or `b`.
    pub fn join(&mut self, a: ElementId, a_role: Role, b: ElementId, b_role: Role) -> bool {
        self.0.join(a, a_role, b, b_role)
    }
}

impl<S: Network, P, E: Element + Open<S, P>, M: Machine<S, P>> Step<S, P> for Fabric<E, M> {
    type Output = ();

    fn step(&mut self, env: &mut Env<'_, S, P>) -> Poll<()> {
        self.0.step(env)
    }

    /// Forgets the net in the world's state, and closes the ends of the
    /// changes it did not apply. The ends it holds close as it retires.
    fn cancel(self, env: &mut Env<'_, S, P>) {
        self.0.cancel(env);
    }
}

impl<E: Element, M> Graph<E, M> {
    /// What a net starts with: no elements.
    fn new() -> Graph<E, M> {
        Graph {
            id: None,
            elements: Table::default(),
            next: 0,
            plugs: Table::default(),
            graph: Table::default(),
            ends: Table::default(),
            wakes: Table::default(),
            wake_of: Table::default(),
            machines: Table::default(),
            wire_of: Table::default(),
            inbox_of: Table::default(),
            opened: Table::default(),
            ends_from: None,
            sent: 0,
            started: false,
            work: Fifo::default(),
            pending: Vec::new(),
        }
    }

    /// Names the net in `network`, and returns its name.
    fn name<C>(&mut self, network: &mut NetState<C>) -> FabricId {
        assert!(self.id.is_none(), "a net is started once");
        let id = network.add_fabric();
        self.id = Some(id);
        id
    }

    /// Adds `element`, with no plugs.
    pub fn add(&mut self, element: impl Into<E>) -> ElementId {
        let id = ElementId(self.next);
        self.next = self
            .next
            .checked_add(1)
            .expect("a net has fewer than 2^32 elements");
        self.elements.insert(id, element.into());
        id
    }

    /// Wires `end`, which belongs to no proc, to `element` in `role`. The
    /// net takes the end in its first step. False, and the end is not
    /// wired, when the element refuses the role; the caller still has the
    /// end.
    ///
    /// # Panics
    ///
    /// If the net has no element `element`.
    pub fn plug(&mut self, element: ElementId, end: LinkEnd, role: Role) -> bool {
        let mut out = Out::default();
        let Some(plug) = self.wire(element, Hop::End(end), role, &mut out) else {
            return false;
        };
        self.ends.insert(end, Input::Element(element, plug));
        self.pending.push((element, out));
        true
    }

    /// Wires elements `a` and `b` to each other, each in its role. False,
    /// and nothing is wired, when either refuses.
    ///
    /// # Panics
    ///
    /// If the net has no element `a` or `b`.
    pub fn join(&mut self, a: ElementId, a_role: Role, b: ElementId, b_role: Role) -> bool {
        let (a_plug, b_plug) = (self.next_plug(a), self.next_plug(b));
        // Each element's unplugs are its own plugs, so each gets an `Out`.
        let (mut a_out, mut b_out) = (Out::default(), Out::default());
        if !self.element_mut(a).plug(a_plug, a_role, &mut a_out) {
            return false;
        }
        if !self.element_mut(b).plug(b_plug, b_role, &mut b_out) {
            // What `a` gave up to take the plug is gone from it either way.
            self.element_mut(a)
                .closed(Instant::ZERO, a_plug, &Ending::NONE);
            self.pending.push((a, a_out));
            return false;
        }
        self.graph.insert((a, a_plug), Hop::Element(b, b_plug));
        self.graph.insert((b, b_plug), Hop::Element(a, a_plug));
        self.pending.push((a, a_out));
        self.pending.push((b, b_out));
        true
    }

    /// The element `id`, to change.
    fn element_mut(&mut self, id: ElementId) -> &mut E {
        self.elements
            .get_mut(&id)
            .expect("a net wires only its own elements")
    }

    /// The next plug of `element`.
    fn next_plug(&mut self, element: ElementId) -> Plug {
        let next = self.plugs.get(&element).copied().unwrap_or(0);
        self.plugs.insert(
            element,
            next.checked_add(1)
                .expect("an element has fewer than 2^32 plugs"),
        );
        Plug(next)
    }

    /// Gives `element` a new plug in `role` that leads to `to`. `None`
    /// when the element refuses the role.
    fn wire(&mut self, element: ElementId, to: Hop, role: Role, out: &mut Out) -> Option<Plug> {
        let plug = self.next_plug(element);
        if !self.element_mut(element).plug(plug, role, out) {
            return None;
        }
        self.graph.insert((element, plug), to);
        Some(plug)
    }

    /// Forgets the far side of a plug that was unwired: an end, or the
    /// element plug wired to it, which is told its plug closed. What it
    /// gives up in turn is unwired too.
    fn forget<S, P>(&mut self, env: &mut Env<'_, S, P>, hop: Hop) -> Option<LinkEnd>
    where
        M: Machine<S, P>,
    {
        match hop {
            Hop::End(end) => {
                self.ends.remove(&end);
                Some(end)
            }
            Hop::Element(element, plug) => {
                self.graph.remove(&(element, plug));
                if let Some(e) = self.elements.get_mut(&element) {
                    e.closed(env.now(), plug, &Ending::NONE);
                }
                None
            }
            Hop::Machine(machine) => self.drop_machine(env, machine),
        }
    }

    /// Drops machine `machine`, which its element no longer has a plug
    /// for, and returns the read end of its inbox, for the net to close.
    fn drop_machine<S, P>(&mut self, env: &mut Env<'_, S, P>, machine: MachineId) -> Option<LinkEnd>
    where
        M: Machine<S, P>,
    {
        self.wire_of.remove(&machine);
        if let Some(machine) = self.machines.remove(&machine) {
            machine.cancel(env);
        }
        if let Some(at) = self.wake_of.remove(&Node::Machine(machine)) {
            self.wakes.remove(&(at, Node::Machine(machine)));
        }
        let inbox = self.inbox_of.remove(&machine)?;
        self.ends.remove(&inbox);
        Some(inbox)
    }

    /// Detaches machine `machine` while the net runs: its element is told
    /// its plug closed, and the machine is dropped with its inbox.
    fn detach<S, P>(&mut self, env: &mut Env<'_, S, P>, machine: MachineId)
    where
        M: Machine<S, P>,
    {
        let mut owned = None;
        if let Some(Hop::Element(element, plug)) = self.wire_of.get(&machine).copied() {
            if self.opened.get(&element) == Some(&Some(machine)) {
                owned = Some(element);
            }
            self.graph.remove(&(element, plug));
            if let Some(e) = self.elements.get_mut(&element) {
                e.closed(env.now(), plug, &Ending::NONE);
            }
        }
        if let Some(inbox) = self.drop_machine(env, machine) {
            env.close(inbox);
        }
        if let Some(element) = owned {
            self.retire(env, element);
        }
    }

    /// Unplugs `plug` of `element` while the net runs: closes the end
    /// wired there, or tells the element wired there.
    fn unplug<S, P>(&mut self, env: &mut Env<'_, S, P>, element: ElementId, plug: Plug)
    where
        M: Machine<S, P>,
    {
        if let Some(hop) = self.graph.remove(&(element, plug))
            && let Some(end) = self.forget(env, hop)
        {
            env.close(end);
        }
    }

    /// What `element` sent and asked for in its last call, which took a
    /// packet that had passed `hops` nodes: the packets go on, the plugs it
    /// gave up are unplugged, and its wake is kept. Each route it asks for
    /// ([`Out::route`]) is given to the element joined at that plug, in
    /// [`Role::Route`], and what that element does as it takes it is
    /// carried out the same way, its packets having passed the same nodes.
    /// The asks wait on a list, so a chain of them runs no deeper than one
    /// call.
    fn take_out<S: Network, P>(
        &mut self,
        env: &mut Env<'_, S, P>,
        element: ElementId,
        out: &mut Out,
        hops: u32,
    ) where
        M: Machine<S, P>,
    {
        let mut asks = std::collections::VecDeque::new();
        let mut from = element;
        loop {
            for (plug, packet) in out.sent.drain(..) {
                if let Some(hop) = self.graph.get(&(from, plug)).copied() {
                    self.send(env, hop, packet, hops);
                }
            }
            for plug in std::mem::take(&mut out.unplugged) {
                self.unplug(env, from, plug);
            }
            asks.extend(
                out.routes
                    .drain(..)
                    .map(|(plug, prefixes)| (from, plug, prefixes)),
            );
            self.keep_wake(Node::Element(from), out.wake.take());
            let peer = loop {
                let Some((asker, plug, prefixes)) = asks.pop_front() else {
                    return;
                };
                if let Some(Hop::Element(peer, peer_plug)) = self.graph.get(&(asker, plug)).copied()
                    && let Some(e) = self.elements.get_mut(&peer)
                {
                    e.plug(peer_plug, Role::Route(prefixes), out);
                    break peer;
                }
            };
            from = peer;
        }
    }

    /// What `machine` sent and asked for in its last call, as
    /// [`take_out`](Self::take_out) does: the packets go in through its
    /// wire.
    fn take_machine_out<S: Network, P>(
        &mut self,
        env: &mut Env<'_, S, P>,
        machine: MachineId,
        out: &mut MachineOut,
        hops: u32,
    ) {
        let wire = self.wire_of.get(&machine).copied();
        for packet in out.sent.drain(..) {
            if let Some(hop) = wire {
                self.send(env, hop, packet, hops);
            }
        }
        self.keep_wake(Node::Machine(machine), out.wake.take());
    }

    /// Sends `packet`, which has passed `hops` nodes, to `hop`: on the work
    /// list for a node, or on its link for an end.
    fn send<S: Network, P>(
        &mut self,
        env: &mut Env<'_, S, P>,
        hop: Hop,
        packet: Packet,
        hops: u32,
    ) {
        match hop {
            Hop::Element(next, at) => self.work.push_back(Work::Element(next, at, packet, hops)),
            Hop::Machine(machine) => {
                self.sent += 1;
                self.work.push_back(Work::Machine(machine, packet, hops));
            }
            Hop::End(end) => {
                self.sent += 1;
                // A packet the end's link has no room for is dropped, as a
                // full queue drops it, and the peer sends it again. The
                // world's state counts it.
                if env.send(end, packet).is_err() {
                    env.state().network().count_full();
                }
            }
        }
    }

    /// Hands `packet`, which `machine`'s connections posted to its inbox,
    /// to the machine on its way out ([`Machine::depart`]), and follows what
    /// the machine sends in through its wire. Returns how many packets it
    /// led the net to hand on.
    fn depart<S: Network, P>(
        &mut self,
        env: &mut Env<'_, S, P>,
        machine: MachineId,
        packet: Packet,
        out: &mut Out,
    ) -> usize
    where
        M: Machine<S, P>,
    {
        let before = self.sent;
        let Some(m) = self.machines.get_mut(&machine) else {
            return 0;
        };
        let mut machine_out = MachineOut::default();
        m.depart(env, packet, &mut machine_out);
        self.take_machine_out(env, machine, &mut machine_out, 0);
        self.follow(env, out);
        self.sent - before
    }

    /// Takes `packet`, read from an end, to `hop` and follows it through
    /// the net. Returns how many packets it led the net to hand on.
    fn take<S: Network, P>(
        &mut self,
        env: &mut Env<'_, S, P>,
        hop: Hop,
        packet: Packet,
        out: &mut Out,
    ) -> usize
    where
        M: Machine<S, P>,
    {
        let before = self.sent;
        self.send(env, hop, packet, 0);
        self.follow(env, out);
        self.sent - before
    }

    /// Keeps the wake `node` asked for in its last call, in place of the
    /// one it asked for before.
    fn keep_wake(&mut self, node: Node, wake: Option<Instant>) {
        if let Some(at) = wake {
            if let Some(old) = self.wake_of.insert(node, at) {
                self.wakes.remove(&(old, node));
            }
            self.wakes.insert((at, node), ());
        }
    }

    /// Follows the packets on the work list through the nodes until none
    /// is left. A packet that has passed more nodes than the net has wires
    /// went around a loop, such as of routes that keep its TTL: it is
    /// dropped and counted ([`NetState::looped`]), so it ends in the step
    /// it started in.
    fn follow<S: Network, P>(&mut self, env: &mut Env<'_, S, P>, out: &mut Out)
    where
        M: Machine<S, P>,
    {
        let now = env.now();
        let mut machine_out = MachineOut::default();
        while let Some(work) = self.work.pop_front() {
            let wires = self.graph.len() + self.wire_of.len();
            match work {
                Work::Element(_, _, _, hops) | Work::Machine(_, _, hops)
                    if hops as usize > wires =>
                {
                    env.state().network().count_looped();
                }
                Work::Element(element, plug, packet, hops) => {
                    if let Some(e) = self.elements.get_mut(&element) {
                        e.forward(now, plug, packet, &mut env.room(), out);
                        self.take_out(env, element, out, hops + 1);
                    }
                }
                Work::Machine(machine, packet, hops) => {
                    if let Some(m) = self.machines.get_mut(&machine) {
                        m.arrive(env, packet, &mut machine_out);
                        self.take_machine_out(env, machine, &mut machine_out, hops + 1);
                    }
                }
            }
        }
    }

    /// Takes the ends wired before the net ran, carries out what the
    /// elements did as they took their plugs, opens the machines attached
    /// before it ran that are still attached, and publishes its bell.
    fn open<S: Network, P>(&mut self, env: &mut Env<'_, S, P>)
    where
        M: Machine<S, P>,
    {
        for (&end, _) in self.ends.iter() {
            env.take(end);
        }
        // A packet sent to a machine waits on the work list until the
        // step follows it, after the machine is open.
        for (element, mut out) in std::mem::take(&mut self.pending) {
            self.take_out(env, element, &mut out, 0);
        }
        let mut machines = Round::at(&self.wire_of, None);
        while let Some(machine) = machines
            .as_mut()
            .and_then(|round| round.next(&self.wire_of))
        {
            self.open_machine(env, machine);
        }
        self.started = true;
        let proc = env.id();
        env.state()
            .network()
            .door(self.id.expect("a net runs once started"))
            .expect("a net runs under its registered name")
            .proc = Some(proc);
    }

    /// Makes machine `machine`, which is wired already, from the world's
    /// state, with an inbox for its connections. A machine the world does
    /// not have is unwired, and its attach is counted as refused.
    fn open_machine<S: Network, P>(&mut self, env: &mut Env<'_, S, P>, machine: MachineId)
    where
        M: Machine<S, P>,
    {
        let (read, post) = env.inbox(None);
        match M::open(env, machine, post) {
            Some(opened) => {
                self.machines.insert(machine, opened);
                self.inbox_of.insert(machine, read);
                self.ends.insert(read, Input::Machine(machine));
            }
            None => {
                env.close(read);
                self.detach(env, machine);
                env.state()
                    .network()
                    .count_refused_attach(AttachRefused::NoMachine);
            }
        }
    }

    /// Makes the element the world keeps under `key`, joins it to `join`
    /// if it names one, and wires each end in `plugs` to it, as
    /// [`Change::Open`] says. A refusal is counted, and every end closes,
    /// with what the new element sent and asked for as it took its plugs.
    fn open_element<S: Network, P>(
        &mut self,
        env: &mut Env<'_, S, P>,
        key: ElementKey,
        join: Option<(ElementId, Role)>,
        plugs: Vec<(LinkEnd, Role)>,
    ) -> Option<ElementId>
    where
        M: Machine<S, P>,
        E: Open<S, P>,
    {
        let refuse = |env: &mut Env<'_, S, P>, plugs: Vec<(LinkEnd, Role)>, why: OpenRefused| {
            env.state().network().count_refused_open(why);
            for (end, _) in plugs {
                close_unowned(env, end);
            }
            None
        };
        let Some(mut element) = E::open(env, key) else {
            return refuse(env, plugs, OpenRefused::NoElement);
        };
        if let Some((join, _)) = &join
            && self.elements.get(join).is_none()
        {
            element.retire(env.now(), &mut env.room());
            return refuse(env, plugs, OpenRefused::NoJoin);
        }
        let id = self.add(element);
        // What each element does is its own, so each gets an `Out`.
        let (mut opened, mut joined) = (Out::default(), Out::default());
        // Its way to `join` first, then its ends, then `join`'s plug for
        // it: a refusal by `join` comes last, so nothing of `join`'s needs
        // undoing.
        let mine = join.as_ref().map(|_| self.next_plug(id));
        let mut accepted =
            mine.is_none_or(|mine| self.element_mut(id).plug(mine, Role::Gateway, &mut opened));
        let mut wired = Vec::with_capacity(plugs.len());
        for (end, role) in &plugs {
            if !accepted {
                break;
            }
            let at = self.next_plug(id);
            accepted = self.element_mut(id).plug(at, role.clone(), &mut opened);
            wired.push((*end, at));
        }
        let theirs = match (&join, accepted) {
            (Some((join, role)), true) => {
                let theirs = self.next_plug(*join);
                accepted = self
                    .element_mut(*join)
                    .plug(theirs, role.clone(), &mut joined);
                Some((*join, theirs))
            }
            _ => None,
        };
        if !accepted {
            // An element that refuses changes nothing, and the new one
            // goes, with what it did in `opened`.
            if let Some(mut element) = self.elements.remove(&id) {
                element.retire(env.now(), &mut env.room());
            }
            self.plugs.remove(&id);
            return refuse(env, plugs, OpenRefused::Role);
        }
        if let (Some(mine), Some((join, theirs))) = (mine, theirs) {
            self.graph.insert((id, mine), Hop::Element(join, theirs));
            self.graph.insert((join, theirs), Hop::Element(id, mine));
        }
        for (end, at) in wired {
            self.graph.insert((id, at), Hop::End(end));
            env.take(end);
            self.ends.insert(end, Input::Element(id, at));
        }
        self.opened.insert(id, None);
        if let Some((join, _)) = theirs {
            self.take_out(env, join, &mut joined, 0);
        }
        self.take_out(env, id, &mut opened, 0);
        Some(id)
    }

    /// Takes out `element`, opened while the net ran, one of whose ends
    /// has closed: each of its other plugs is unwired, which closes their
    /// ends and tells the element at the far side of a join, and it is
    /// forgotten with its wake.
    fn retire<S, P>(&mut self, env: &mut Env<'_, S, P>, element: ElementId)
    where
        M: Machine<S, P>,
    {
        self.opened.remove(&element);
        let plugs = self.plugs.get(&element).copied().unwrap_or(0);
        for plug in 0..plugs {
            self.unplug(env, element, Plug(plug));
        }
        if let Some(mut e) = self.elements.remove(&element) {
            e.retire(env.now(), &mut env.room());
        }
        self.plugs.remove(&element);
        if let Some(at) = self.wake_of.remove(&Node::Element(element)) {
            self.wakes.remove(&(at, Node::Element(element)));
        }
    }

    /// Applies queued changes. True when one of them stops the net.
    fn apply<S: Network, P>(&mut self, env: &mut Env<'_, S, P>, out: &mut Out) -> bool
    where
        M: Machine<S, P>,
        E: Open<S, P>,
    {
        while let Some(change) = env
            .state()
            .network()
            .door(self.id.expect("a net runs once started"))
            .and_then(|door| door.changes.pop_front())
        {
            match change {
                Change::Run {
                    machine: machine_id,
                } => {
                    if let Some(machine) = self.machines.get_mut(&machine_id) {
                        let mut sent = MachineOut::default();
                        machine.run(env, &mut sent);
                        self.take_machine_out(env, machine_id, &mut sent, 0);
                    }
                }
                Change::Plug { element, end, role } => {
                    if self.elements.get(&element).is_none() {
                        close_unowned(env, end);
                        continue;
                    }
                    env.take(end);
                    match self.wire(element, Hop::End(end), role, out) {
                        Some(plug) => {
                            self.ends.insert(end, Input::Element(element, plug));
                        }
                        None => env.close(end),
                    }
                    self.take_out(env, element, out, 0);
                }
                Change::Attach {
                    machine,
                    element,
                    role,
                    through,
                } => {
                    let network = env.state().network();
                    if self.elements.get(&element).is_none() {
                        network.count_refused_attach(AttachRefused::NoElement);
                        if let Some(key) = through {
                            if let Some(mut element) = E::open(env, key) {
                                element.retire(env.now(), &mut env.room());
                            }
                        }
                        continue;
                    }
                    if self.wire_of.get(&machine).is_some() {
                        network.count_refused_attach(AttachRefused::Attached);
                        if let Some(key) = through {
                            if let Some(mut element) = E::open(env, key) {
                                element.retire(env.now(), &mut env.room());
                            }
                        }
                        continue;
                    }
                    let (element, role) = if let Some(key) = through {
                        let Some(opened) =
                            self.open_element(env, key, Some((element, role)), Vec::new())
                        else {
                            continue;
                        };
                        self.opened.insert(opened, Some(machine));
                        (opened, Role::Attachment)
                    } else {
                        (element, role)
                    };
                    match self.wire(element, Hop::Machine(machine), role, out) {
                        Some(plug) => {
                            self.wire_of.insert(machine, Hop::Element(element, plug));
                            self.open_machine(env, machine);
                        }
                        None => {
                            env.state()
                                .network()
                                .count_refused_attach(AttachRefused::Role);
                            if through.is_some() {
                                self.retire(env, element);
                            }
                        }
                    }
                    self.take_out(env, element, out, 0);
                }
                Change::Open { key, join, plugs } => {
                    self.open_element(env, key, join, plugs);
                }
                Change::Detach { machine } => self.detach(env, machine),
                Change::Stop => return true,
            }
        }
        false
    }

    /// Forgets the net in the world's state, and closes the ends of the
    /// changes it did not apply.
    fn close_door<S: Network, P>(&self, env: &mut Env<'_, S, P>)
    where
        E: Open<S, P>,
    {
        let Some(mut door) = env
            .state()
            .network()
            .close_door(self.id.expect("a fabric runs once started"))
        else {
            return;
        };
        while let Some(change) = door.changes.pop_front() {
            let key = match &change {
                Change::Open { key, .. } => Some(*key),
                Change::Attach { through, .. } => *through,
                _ => None,
            };
            if let Some(mut element) = key.and_then(|key| E::open(env, key)) {
                element.retire(env.now(), &mut env.room());
            }
            for end in change.into_ends() {
                close_unowned(env, end);
            }
        }
    }
}

impl<E: Element, M> Graph<E, M> {
    /// One step of the net: see the [module](self).
    fn step<S: Network, P>(&mut self, env: &mut Env<'_, S, P>) -> Poll<()>
    where
        M: Machine<S, P>,
        E: Open<S, P>,
    {
        let mut out = Out::default();
        if !self.started {
            self.open(env);
        }
        if self.apply(env, &mut out) {
            // The ends the net holds close as it retires.
            self.retire_all(env);
            self.close_door(env);
            return Poll::Ready(());
        }
        // A connection gives its unread inbox back before retiring. Its
        // bell wakes this proc without a separate change or packet queue.
        let mut machines = Round::at(&self.machines, None);
        while let Some(machine) = machines
            .as_mut()
            .and_then(|round| round.next(&self.machines))
        {
            if env.state().network().returned_connection(machine).is_some() {
                let mut sent = MachineOut::default();
                self.machines
                    .get_mut(&machine)
                    .expect("a current machine")
                    .run(env, &mut sent);
                self.take_machine_out(env, machine, &mut sent, 0);
            }
        }
        let now = env.now();
        // What the changes sent.
        self.follow(env, &mut out);
        // The wakes that have come, taken before any is called: a node that
        // asks again for now is woken in the next step, not in this one.
        let mut due = Vec::new();
        while let Some((&(at, node), _)) = self.wakes.first() {
            if at > now {
                break;
            }
            self.wakes.remove(&(at, node));
            self.wake_of.remove(&node);
            due.push((at, node));
        }
        // Each is called, and what it sends followed, while the wakes have
        // handed on fewer than [`TURN`] packets in this step. The rest stay
        // due, for the next step in this turn, so many nodes woken at once
        // do not hold the world.
        self.sent = 0;
        let mut due = due.into_iter();
        for (at, node) in due.by_ref() {
            if self.sent >= TURN {
                self.keep_wake(node, Some(at));
                break;
            }
            match node {
                Node::Element(element) => {
                    if let Some(e) = self.elements.get_mut(&element) {
                        e.on_wake(now, &mut env.room(), &mut out);
                        self.take_out(env, element, &mut out, 0);
                    }
                }
                Node::Machine(machine) => {
                    if let Some(m) = self.machines.get_mut(&machine) {
                        let mut machine_out = MachineOut::default();
                        m.on_wake(env, &mut machine_out);
                        self.take_machine_out(env, machine, &mut machine_out, 0);
                    }
                }
            }
            self.follow(env, &mut out);
        }
        for (at, node) in due {
            self.keep_wake(node, Some(at));
        }
        let mut more = false;
        // What the step reads from here hands on at most about [`TURN`]
        // packets: it takes another only while one that hands on as many
        // as the widest so far still fits. A packet a LAN floods to every
        // member counts once for each, so one busy sender's broadcasts do
        // not hold the members that take them. The next step starts at the
        // first inbox or end this one left a packet waiting at.
        self.sent = 0;
        let mut widest = 0;
        let mut full = false;
        let mut ends = Round::at(&self.ends, self.ends_from);
        self.ends_from = ends.as_ref().and_then(|round| round.following(&self.ends));
        while let Some(end) = ends.as_mut().and_then(|round| round.next(&self.ends)) {
            let input = self.ends.get(&end).copied().expect("the walk gives keys");
            let mut taken = 0;
            loop {
                if taken == TURN {
                    more = true;
                    break;
                }
                if self.sent + widest > TURN && env.queued(end) > 0 {
                    self.ends_from = Some(end);
                    more = true;
                    full = true;
                    break;
                }
                // Following a packet may detach this input and close it.
                if self.ends.get(&end).is_none() {
                    break;
                }
                match env.recv(end) {
                    Ok(Some(packet)) => {
                        taken += 1;
                        let sent = match input {
                            Input::Element(element, plug) => {
                                self.take(env, Hop::Element(element, plug), packet, &mut out)
                            }
                            Input::Machine(machine) => self.depart(env, machine, packet, &mut out),
                        };
                        widest = widest.max(sent);
                    }
                    Ok(None) => break,
                    Err(_closed) => {
                        let ending = env.state().network().ended(end);
                        env.close(end);
                        self.ends.remove(&end);
                        match input {
                            Input::Element(element, plug) => {
                                self.graph.remove(&(element, plug));
                                if let Some(e) = self.elements.get_mut(&element) {
                                    e.closed(now, plug, &ending);
                                }
                                if self.opened.get(&element).is_some() {
                                    self.retire(env, element);
                                }
                            }
                            Input::Machine(machine) => self.detach(env, machine),
                        }
                        break;
                    }
                }
            }
            if full {
                break;
            }
        }
        if let Some((&(at, _), _)) = self.wakes.first() {
            if at > now {
                env.wake_at(at).expect("a time after now");
            } else {
                more = true;
            }
        }
        if more {
            env.again();
        }
        Poll::Pending
    }

    /// Forgets the net in the world's state, and closes the ends of the
    /// changes it did not apply. The ends it holds close as it retires.
    fn cancel<S: Network, P>(mut self, env: &mut Env<'_, S, P>)
    where
        E: Open<S, P>,
        M: Machine<S, P>,
    {
        self.retire_all(env);
        self.close_door(env);
    }

    /// Takes out every element as the net ends, so each gives back what
    /// it charged.
    fn retire_all<S, P>(&mut self, env: &mut Env<'_, S, P>)
    where
        M: Machine<S, P>,
    {
        while let Some((_, machine)) = self.machines.pop_first() {
            machine.cancel(env);
        }
        while let Some((_, mut e)) = self.elements.pop_first() {
            e.retire(env.now(), &mut env.room());
        }
    }
}

/// A step that queues a change for net `net` and rings it, done at once:
/// what a proc does to wire an end it made, such as an attachment's, into
/// a running net. The end must belong to no proc.
#[derive(Debug, Fork)]
pub struct Ring {
    net: FabricId,
    change: Option<Change>,
}

impl Ring {
    /// A ring of `net` with `change`.
    pub fn new(net: FabricId, change: Change) -> Ring {
        Ring {
            net,
            change: Some(change),
        }
    }
}

impl<S: Network, P> Step<S, P> for Ring {
    type Output = ();

    fn step(&mut self, env: &mut Env<'_, S, P>) -> Poll<()> {
        let change = self.change.take().expect("a ring is stepped once");
        let Some(door) = env.state().network().door(self.net) else {
            // The net has ended: the change's ends close.
            for end in change.into_ends() {
                close_unowned(env, end);
            }
            return Poll::Ready(());
        };
        door.queue(change);
        if let Some(proc) = door.proc {
            env.ring(proc);
        }
        Poll::Ready(())
    }
}

/// A step that starts a net as a proc of its own, done at once: it names
/// the net in the world's state. By default it spawns under no proc and
/// runs until cancelled. [`Start::within`] instead binds its budget and
/// lifetime to the caller.
/// Its output is the net's name, for the changes made while it runs.
#[derive(Fork)]
pub struct Start<E, M = NoMachine> {
    net: Option<Fabric<E, M>>,
    budget: Option<BudgetId>,
}

impl<E, M> Start<E, M> {
    /// A start of `net`.
    pub fn new(net: Fabric<E, M>) -> Start<E, M> {
        Start {
            net: Some(net),
            budget: None,
        }
    }

    /// Starts as a child of the caller, charging the named budget node.
    /// The caller owns that node and keeps it alive while the fabric runs.
    pub fn within(mut self, budget: BudgetId) -> Self {
        self.budget = Some(budget);
        self
    }
}

impl<S: Network, P: From<Fabric<E, M>>, E: Element, M: Machine<S, P>> Step<S, P> for Start<E, M> {
    type Output = FabricId;

    fn step(&mut self, env: &mut Env<'_, S, P>) -> Poll<FabricId> {
        let mut net = self.net.take().expect("a start is stepped once");
        let id = net.0.name(env.state().network());
        let proc = match self.budget {
            Some(node) => env.spawn_in(node, net),
            None => env.spawn_free(net),
        };
        env.state().network().door(id).expect("a named fabric").proc = Some(proc);
        Poll::Ready(id)
    }
}

/// Starts `net` as a proc of its own, as the world's owner: names it in
/// the world's state and spawns it under no proc. Returns its name, for
/// the changes made while it runs.
pub fn start<S: Network, P, E: Element, M: Machine<S, P>>(
    world: &mut World<S, P>,
    mut net: Fabric<E, M>,
) -> FabricId
where
    P: Step<S, P, Output = ()> + From<Fabric<E, M>>,
{
    let id = net.0.name(world.state_mut().network());
    let proc = world.spawn(None, net);
    world
        .state_mut()
        .network()
        .door(id)
        .expect("a named fabric")
        .proc = Some(proc);
    id
}

/// Queues `change` for net `net` and rings it, as the world's owner: what
/// the owner does to wire an attachment's end, made with
/// [`World::attach`], into a running net. A net that has ended closes the
/// change's ends.
pub fn change<S: Network, P>(world: &mut World<S, P>, net: FabricId, change: Change) {
    let Some(door) = world.state_mut().network().door(net) else {
        for end in change.into_ends() {
            world.close(end);
        }
        return;
    };
    door.queue(change);
    if let Some(proc) = door.proc {
        world.ring(proc);
    }
}
