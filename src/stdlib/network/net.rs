//! [`Net`]: the network proc, which forwards packets through a graph of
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
//! [`Net::step`](Step::step) takes the packets waiting at each of its
//! ends and follows each through the table, calling one element after
//! another, until it leaves on an end or an element keeps or drops it. A
//! packet an element sends goes on a work list inside the net, never into
//! a call of the next element, so a loop of elements runs no deeper than
//! one call. After [`TURN`] packets from one end it yields with
//! [`Env::again`], so one busy sandbox does not hold the world.
//!
//! # Wiring
//!
//! A net is built before it runs: [`Net::add`] adds an element, and
//! [`Net::plug`] wires a link end to it in a [`Role`], such as a route of
//! a router, which gives the end a plug of that element. [`Net::join`]
//! wires two elements to each other. An end wired before the net runs
//! must belong to no proc: the net takes each in its first step.
//!
//! # Changes while it runs
//!
//! An end made while the net runs, such as an attachment's, reaches it
//! as a [`Change`] in the world's [`NetState`], under the net's
//! [`NetId`]. A change is plain data, so it forks with the world. The
//! net applies the changes waiting for it at the start of each step, and
//! two things ring it to step:
//!
//! - A proc, such as an async task, rings it with the [`Change`] step,
//!   which queues the change and posts an empty packet to the net's door,
//!   an inbox any proc may send to. The packet carries nothing: what
//!   changed is in the state.
//! - The world's owner, which makes attachments with
//!   [`World::attach`](fictionet::world::World::attach), rings it with
//!   [`change`], which queues the change and answers the net's open
//!   [ask](fictionet::world::AskId). The owner cannot send on a link, and
//!   a proc cannot answer an ask, so the net keeps one door of each kind.
//!
//! An end in a change belongs to no proc, as an end wired before the net
//! runs does: the net takes it when it applies the change.
//!
//! # Elements
//!
//! [`Elem`] is the stdlib's elements as one enum, and the type a `Net`
//! takes by default. A world with elements of its own writes its own enum
//! and implements [`Element`] for it, so the net calls each element with
//! no erasure.

mod lan;
mod router;
#[cfg(test)]
mod tests;

use std::net::IpAddr;
use std::task::Poll;

use crate::run::{AsyncState, RunProc};
use fictionet::time::Instant;
use fictionet::world::{AskId, Env, LinkEnd, Step, World};
use fictionet::{Cx, End, Packet};
use fictionet_buf::{Fifo, Fork, Table};

use super::route::Prefix;
use super::state::{NetState, Network};

pub use lan::Lan;
pub use router::Router;

/// The most packets the net takes from one end in one step before it
/// lets the rest of the world run, and steps again in the same turn.
pub const TURN: usize = 64;

/// One of an element's numbered connections: a packet comes in at a plug
/// and is sent out of one. The net gives an element its plugs, in the
/// order they are wired, starting at 0.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Fork)]
pub struct Plug(pub u16);

/// One element of a net, named by [`Net::add`].
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Fork)]
pub struct ElementId(u32);

/// One net in a world, named by [`NetState::add_net`]: what a [`Change`]
/// is queued under.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Fork)]
pub struct NetId(u32);

impl NetId {
    /// The `n`th net of a world.
    pub(super) fn new(n: u32) -> NetId {
        NetId(n)
    }
}

/// Where a packet sent out of a plug goes next.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash, Fork)]
pub enum Hop {
    /// In at a plug of an element.
    Element(ElementId, Plug),
    /// Out of the net, on a link end the net holds.
    End(LinkEnd),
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
}

/// What an element sends in one call, and what it asks of the net.
#[derive(Default)]
pub struct Out {
    /// Each packet sent, and the plug it goes out of.
    sent: Vec<(Plug, Packet)>,
    /// The plugs the element no longer uses, whose ends the net closes.
    unplugged: Vec<Plug>,
    /// When the element asks to be woken, the earliest asked.
    wake: Option<Instant>,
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
}

/// A part of a net that forwards packets: given each packet that comes in
/// at one of its plugs, it sends what it lets through out of its plugs.
pub trait Element {
    /// Takes `packet`, which came in at `from`, at time `now`.
    fn forward(&mut self, now: Instant, from: Plug, packet: Packet, out: &mut Out);

    /// Called at the time the element last asked for with
    /// [`Out::wake_at`], for an element that holds packets.
    fn on_wake(&mut self, now: Instant, out: &mut Out) {
        let _ = (now, out);
    }

    /// Wires `plug` to the element in `role`. False, and the plug is
    /// unwired, when the element has no such role or refuses it. A role
    /// that takes a plug's place, such as a route for a prefix routed
    /// already, unplugs the plug it replaces when nothing else uses it.
    fn plug(&mut self, plug: Plug, role: Role, out: &mut Out) -> bool;

    /// What was wired at `plug` closed: the element forgets the plug.
    fn closed(&mut self, plug: Plug);
}

/// The stdlib's elements, as one enum: the element type a [`Net`] takes
/// by default.
#[derive(Fork)]
pub enum Elem {
    /// A router: see [`Router`].
    Router(Router),
    /// A LAN: see [`Lan`].
    Lan(Lan),
}

impl Element for Elem {
    fn forward(&mut self, now: Instant, from: Plug, packet: Packet, out: &mut Out) {
        match self {
            Elem::Router(router) => router.forward(now, from, packet, out),
            Elem::Lan(lan) => lan.forward(now, from, packet, out),
        }
    }

    fn on_wake(&mut self, now: Instant, out: &mut Out) {
        match self {
            Elem::Router(router) => router.on_wake(now, out),
            Elem::Lan(lan) => lan.on_wake(now, out),
        }
    }

    fn plug(&mut self, plug: Plug, role: Role, out: &mut Out) -> bool {
        match self {
            Elem::Router(router) => router.plug(plug, role, out),
            Elem::Lan(lan) => lan.plug(plug, role, out),
        }
    }

    fn closed(&mut self, plug: Plug) {
        match self {
            Elem::Router(router) => router.closed(plug),
            Elem::Lan(lan) => lan.closed(plug),
        }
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
    /// Wire `end`, which belongs to no proc, to `element` in `role`.
    Plug {
        /// The element.
        element: ElementId,
        /// The end, which the net takes.
        end: LinkEnd,
        /// What the end is to the element.
        role: Role,
    },
    /// End the net: it forgets itself in the world's state and finishes,
    /// and every end it holds closes as it retires.
    Stop,
}

impl Change {
    /// The end the change hands the net, if any.
    fn into_end(self) -> Option<LinkEnd> {
        match self {
            Change::Plug { end, .. } => Some(end),
            Change::Stop => None,
        }
    }
}

/// What the world's state keeps for one net: the changes waiting for it,
/// and its two doors.
#[derive(Default, PartialEq, Eq, Hash, Fork)]
pub(super) struct Door {
    /// The changes the net has not applied.
    changes: Fifo<Change>,
    /// The post end of the net's door inbox, once it has made it.
    post: Option<LinkEnd>,
    /// The ask the net keeps open for the world's owner, once it has
    /// made it.
    ask: Option<AskId>,
}

impl Door {
    /// Queues `change`.
    pub(super) fn queue(&mut self, change: Change) {
        self.changes.push_back(change);
    }

    /// The post end a proc rings the net through, once the net has run.
    pub(super) fn post(&self) -> Option<LinkEnd> {
        self.post
    }

    /// The ask the world's owner answers to ring the net, once the net
    /// has run.
    pub(super) fn ask(&self) -> Option<AskId> {
        self.ask
    }

    /// The ends in the changes the net did not apply, for a net that has
    /// ended.
    pub(super) fn into_ends(mut self) -> Vec<LinkEnd> {
        let mut ends = Vec::new();
        while let Some(change) = self.changes.pop_front() {
            ends.extend(change.into_end());
        }
        ends
    }
}

/// Closes `end`, which belongs to no proc, as a step of `env`'s proc.
fn close_unowned<S, P>(env: &mut Env<'_, S, P>, end: LinkEnd) {
    env.take(end);
    env.close(end);
}

/// What a [`Net`] holds: elements, the table of where each plug leads, and
/// the link ends it holds.
#[derive(Fork)]
struct Graph<E> {
    /// Its name in the world's state, from [`NetState::add_net`], once it
    /// is started.
    id: Option<NetId>,
    elements: Table<ElementId, E>,
    /// The id the next element gets.
    next: u32,
    /// The next plug of each element.
    plugs: Table<ElementId, u16>,
    /// Where each wired plug leads.
    graph: Table<(ElementId, Plug), Hop>,
    /// The plug each end the net holds is wired to.
    ends: Table<LinkEnd, (ElementId, Plug)>,
    /// The time each element asked to be woken at, by time and element.
    wakes: Table<(Instant, ElementId), ()>,
    /// The time each element asked to be woken at, by element.
    wake_of: Table<ElementId, Instant>,
    /// The read end of the door inbox, once the net has run.
    door: Option<LinkEnd>,
    /// The ask the world's owner answers to ring the net.
    ask: Option<AskId>,
    /// The packets on their way through the elements in this step.
    work: Fifo<(ElementId, Plug, Packet)>,
    /// The ends wired before the net ran, which it takes in its first
    /// step.
    unowned: Vec<LinkEnd>,
    /// The ends unplugged before the net ran, which it closes in its
    /// first step.
    unplugged: Vec<LinkEnd>,
}

/// The network proc: elements, the table of where each plug leads, and
/// the link ends it holds. See the [module](self).
///
/// What it holds is behind one `Box`, so the proc slot stays the size of
/// a pointer for this arm.
#[derive(Fork)]
pub struct Net<E = Elem>(Box<Graph<E>>);

impl<E: Element> Default for Net<E> {
    fn default() -> Net<E> {
        Net::new()
    }
}

impl<E: Element> Net<E> {
    /// A net with no elements. It runs once started, as a proc of its
    /// own: with [`Start`] from a proc, or with [`start`] by the world's
    /// owner.
    pub fn new() -> Net<E> {
        Net(Box::new(Graph::new()))
    }

    /// Its name in the world's state, once it is started.
    pub fn id(&self) -> Option<NetId> {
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

impl<S: Network, P, E: Element> Step<S, P> for Net<E> {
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

impl<E: Element> Graph<E> {
    /// What a net starts with: no elements.
    fn new() -> Graph<E> {
        Graph {
            id: None,
            elements: Table::default(),
            next: 0,
            plugs: Table::default(),
            graph: Table::default(),
            ends: Table::default(),
            wakes: Table::default(),
            wake_of: Table::default(),
            door: None,
            ask: None,
            work: Fifo::default(),
            unowned: Vec::new(),
            unplugged: Vec::new(),
        }
    }

    /// Names the net in `network`, and returns its name.
    fn name(&mut self, network: &mut NetState) -> NetId {
        assert!(self.id.is_none(), "a net is started once");
        let id = network.add_net();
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
        self.ends.insert(end, (element, plug));
        self.unowned.push(end);
        self.unplug_before_run(element, out);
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
        let mut out = Out::default();
        if !self.element_mut(a).plug(a_plug, a_role, &mut out) {
            return false;
        }
        if !self.element_mut(b).plug(b_plug, b_role, &mut out) {
            self.element_mut(a).closed(a_plug);
            return false;
        }
        self.graph.insert((a, a_plug), Hop::Element(b, b_plug));
        self.graph.insert((b, b_plug), Hop::Element(a, a_plug));
        self.unplug_before_run(a, out);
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
                .expect("an element has fewer than 2^16 plugs"),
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

    /// Unplugs, before the net runs, the plugs `element` gave up: their
    /// ends belong to no proc, so the net closes them in its first step.
    fn unplug_before_run(&mut self, element: ElementId, out: Out) {
        for plug in out.unplugged {
            if let Some(hop) = self.graph.remove(&(element, plug))
                && let Some(end) = self.forget(hop)
            {
                self.unplugged.push(end);
            }
        }
    }

    /// Forgets the far side of a plug that was unwired: an end, or the
    /// element plug wired to it, which is told its plug closed. What it
    /// gives up in turn is unwired too.
    fn forget(&mut self, hop: Hop) -> Option<LinkEnd> {
        match hop {
            Hop::End(end) => {
                self.ends.remove(&end);
                self.unowned.retain(|&left| left != end);
                Some(end)
            }
            Hop::Element(element, plug) => {
                self.graph.remove(&(element, plug));
                if let Some(e) = self.elements.get_mut(&element) {
                    e.closed(plug);
                }
                None
            }
        }
    }

    /// Unplugs `plug` of `element` while the net runs: closes the end
    /// wired there, or tells the element wired there.
    fn unplug<S, P>(&mut self, env: &mut Env<'_, S, P>, element: ElementId, plug: Plug) {
        if let Some(hop) = self.graph.remove(&(element, plug))
            && let Some(end) = self.forget(hop)
        {
            env.close(end);
        }
    }

    /// What `element` sent and asked for in its last call: the packets go
    /// on the work list, the plugs it gave up are unplugged, and its wake
    /// is kept.
    fn take_out<S, P>(&mut self, env: &mut Env<'_, S, P>, element: ElementId, out: &mut Out) {
        for (plug, packet) in out.sent.drain(..) {
            match self.graph.get(&(element, plug)).copied() {
                Some(Hop::Element(next, at)) => self.work.push_back((next, at, packet)),
                Some(Hop::End(end)) => {
                    // A packet the end's link has no room for is dropped,
                    // as a full queue drops it, and the peer sends it again.
                    let _ = env.send(end, packet);
                }
                None => {}
            }
        }
        for plug in std::mem::take(&mut out.unplugged) {
            self.unplug(env, element, plug);
        }
        if let Some(at) = out.wake.take() {
            if let Some(old) = self.wake_of.insert(element, at) {
                self.wakes.remove(&(old, element));
            }
            self.wakes.insert((at, element), ());
        }
    }

    /// Follows `packet`, which came in at `plug` of `element`, and every
    /// packet it leads to, through the elements.
    fn follow<S, P>(
        &mut self,
        env: &mut Env<'_, S, P>,
        element: ElementId,
        plug: Plug,
        packet: Packet,
        out: &mut Out,
    ) {
        self.work.push_back((element, plug, packet));
        let now = env.now();
        while let Some((element, plug, packet)) = self.work.pop_front() {
            let Some(e) = self.elements.get_mut(&element) else {
                continue;
            };
            e.forward(now, plug, packet, out);
            self.take_out(env, element, out);
        }
    }

    /// Takes the ends wired before the net ran, makes its door inbox and
    /// its ask, and says where they are in the world's state.
    fn open<S: Network, P>(&mut self, env: &mut Env<'_, S, P>) {
        for end in std::mem::take(&mut self.unowned) {
            env.take(end);
        }
        for end in std::mem::take(&mut self.unplugged) {
            close_unowned(env, end);
        }
        let (read, post) = env.inbox(None);
        let ask = env.ask();
        self.door = Some(read);
        self.ask = Some(ask);
        let door = env
            .state()
            .network()
            .door(self.id.expect("a net runs once started"))
            .expect("a net runs under a name from NetState::add_net, once");
        door.post = Some(post);
        door.ask = Some(ask);
    }

    /// Empties the door inbox, notes an answer to the ask, and applies the
    /// changes queued for the net. True when one of them stops it.
    fn apply<S: Network, P>(&mut self, env: &mut Env<'_, S, P>, out: &mut Out) -> bool {
        if let Some(door) = self.door {
            while let Ok(Some(ring)) = env.recv(door) {
                drop(ring);
            }
        }
        if let Some(ask) = self.ask {
            let _ = env.ask_again(ask);
        }
        while let Some(change) = env
            .state()
            .network()
            .door(self.id.expect("a net runs once started"))
            .and_then(|door| door.changes.pop_front())
        {
            match change {
                Change::Plug { element, end, role } => {
                    if self.elements.get(&element).is_none() {
                        close_unowned(env, end);
                        continue;
                    }
                    env.take(end);
                    match self.wire(element, Hop::End(end), role, out) {
                        Some(plug) => {
                            self.ends.insert(end, (element, plug));
                        }
                        None => env.close(end),
                    }
                    self.take_out(env, element, out);
                }
                Change::Stop => return true,
            }
        }
        false
    }

    /// Forgets the net in the world's state, and closes the ends of the
    /// changes it did not apply.
    fn close_door<S: Network, P>(&self, env: &mut Env<'_, S, P>) {
        for end in env
            .state()
            .network()
            .close_door(self.id.expect("a net runs once started"))
        {
            close_unowned(env, end);
        }
    }
}

impl<E: Element> Graph<E> {
    /// One step of the net: see the [module](self).
    fn step<S: Network, P>(&mut self, env: &mut Env<'_, S, P>) -> Poll<()> {
        let mut out = Out::default();
        if self.door.is_none() {
            self.open(env);
        }
        if self.apply(env, &mut out) {
            // The ends the net holds close as it retires.
            self.close_door(env);
            return Poll::Ready(());
        }
        let now = env.now();
        while let Some((&(at, element), _)) = self.wakes.first() {
            if at > now {
                break;
            }
            self.wakes.remove(&(at, element));
            self.wake_of.remove(&element);
            if let Some(e) = self.elements.get_mut(&element) {
                e.on_wake(now, &mut out);
                self.take_out(env, element, &mut out);
            }
        }
        let mut more = false;
        let ends: Vec<(LinkEnd, (ElementId, Plug))> =
            self.ends.iter().map(|(&end, &at)| (end, at)).collect();
        for (end, (element, plug)) in ends {
            let mut taken = 0;
            loop {
                if taken == TURN {
                    more = true;
                    break;
                }
                match env.recv(end) {
                    Ok(Some(packet)) => {
                        taken += 1;
                        self.follow(env, element, plug, packet, &mut out);
                    }
                    Ok(None) => break,
                    Err(_closed) => {
                        self.ends.remove(&end);
                        self.graph.remove(&(element, plug));
                        if let Some(e) = self.elements.get_mut(&element) {
                            e.closed(plug);
                        }
                        break;
                    }
                }
            }
        }
        if let Some((&(at, _), _)) = self.wakes.first() {
            env.wake_at(at)
                .expect("a wake that had come was taken out above");
        }
        if more {
            env.again();
        }
        Poll::Pending
    }

    /// Forgets the net in the world's state, and closes the ends of the
    /// changes it did not apply. The ends it holds close as it retires.
    fn cancel<S: Network, P>(self, env: &mut Env<'_, S, P>) {
        self.close_door(env);
    }
}

/// A step that queues a change for net `net` and rings it, done at once:
/// what a proc does to wire an end it made, such as an attachment's, into
/// a running net. The end must belong to no proc.
#[derive(Debug, Fork)]
pub struct Ring {
    net: NetId,
    change: Option<Change>,
}

impl Ring {
    /// A ring of `net` with `change`.
    pub fn new(net: NetId, change: Change) -> Ring {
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
            // The net has ended: the change's end closes.
            if let Some(end) = change.into_end() {
                close_unowned(env, end);
            }
            return Poll::Ready(());
        };
        door.queue(change);
        if let Some(post) = door.post() {
            // The inbox has no limit, so it takes the ring; one in a
            // closed inbox is dropped, and so is the change with its net.
            let _ = env.send(post, Packet::new(Vec::new()));
        }
        Poll::Ready(())
    }
}

/// A step that starts a net as a proc of its own, done at once: it names
/// the net in the world's state and spawns it under no proc, so it runs
/// until it is cancelled, whatever becomes of the proc that started it.
/// Its output is the net's name, for the changes made while it runs.
#[derive(Fork)]
pub struct Start<E> {
    net: Option<Net<E>>,
}

impl<E> Start<E> {
    /// A start of `net`.
    pub fn new(net: Net<E>) -> Start<E> {
        Start { net: Some(net) }
    }
}

impl<S: Network, P: From<Net<E>>, E: Element> Step<S, P> for Start<E> {
    type Output = NetId;

    fn step(&mut self, env: &mut Env<'_, S, P>) -> Poll<NetId> {
        let mut net = self.net.take().expect("a start is stepped once");
        let id = net.0.name(env.state().network());
        env.spawn_free(net);
        Poll::Ready(id)
    }
}

/// Starts `net` as a proc of its own, as the world's owner: names it in
/// the world's state and spawns it under no proc. Returns its name, for
/// the changes made while it runs.
pub fn start<S: Network, P, E: Element>(world: &mut World<S, P>, mut net: Net<E>) -> NetId
where
    P: Step<S, P, Output = ()> + From<Net<E>>,
{
    let id = net.0.name(world.state_mut().network());
    world.spawn(None, net);
    id
}

/// Queues `change` for net `net` and rings it, as the world's owner: what
/// the owner does to wire an attachment's end, made with
/// [`World::attach`], into a running net. A net that has ended closes the
/// change's end.
pub fn change<S: Network, P>(world: &mut World<S, P>, net: NetId, change: Change) {
    let Some(door) = world.state_mut().network().door(net) else {
        if let Some(end) = change.into_end() {
            world.close(end);
        }
        return;
    };
    door.queue(change);
    if let Some(ask) = door.ask() {
        world.answer(ask);
    }
}

/// Starts `net` in `fcx`'s run, as a step of the task being polled, and
/// returns its name, for [`wire`]. It runs until `fcx`'s region is
/// cancelled: it then stops, and every end it holds closes.
///
/// # Panics
///
/// Outside the tasks of `fcx`'s run.
pub fn run(fcx: &Cx, net: Net) -> NetId {
    let id = now(fcx, Start::new(net));
    fcx.spawn(move |fcx| async move {
        fcx.cancelled().await;
        now(&fcx, Ring::new(id, Change::Stop));
        Ok(())
    });
    id
}

/// Wires `end`, a task's end in `fcx`'s run, to `element` of net `net`
/// in `role`, as a step of the task being polled: the net applies it
/// before it takes any packet sent after this call. The far end of `end`'s
/// pair stays with the task that holds it. An end the element refuses is
/// closed, as is one wired to a net that has ended.
///
/// # Panics
///
/// Outside the tasks of `fcx`'s run, and when another task waits to
/// receive at `end`.
pub fn wire(fcx: &Cx, net: NetId, element: ElementId, end: End, role: Role) {
    let end = now(fcx, end.into_link(fcx));
    now(fcx, Ring::new(net, Change::Plug { element, end, role }));
}

/// Takes `step`, which is done in one step, as a step of the task being
/// polled in `fcx`'s run, and returns its output.
fn now<T: Step<AsyncState, RunProc>>(fcx: &Cx, mut step: T) -> T::Output {
    match fcx.run.lend.borrow(|env| step.step(env)) {
        Some(Poll::Ready(out)) => out,
        Some(Poll::Pending) => unreachable!("a start, a hand-over and a ring are done in one step"),
        None => panic!("a net in a run is started and wired from the run's tasks"),
    }
}
