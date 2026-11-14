//! [`Env`]: what a step reaches the world through.

use super::budget::Want;
use super::core::{Core, Declared, Put, Refused, SPAWNED, Taken};
use fictionet_buf::Fifo;

use super::{AskId, BudgetId, Charge, Closed, LinkEnd, ProcId};
use crate::Packet;
use crate::time::Instant;

#[cfg(all(verus_keep_ghost, verus_world))]
use vstd::prelude::*;

/// A wake time that is not later than now:
/// [`Env::wake_at`] refused it. The time has come.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[cfg_attr(all(verus_keep_ghost, verus_world), verus_verify)]
pub struct NotAfterNow {
    /// The time asked for.
    pub at: Instant,
    /// The time of the step.
    pub now: Instant,
}

impl std::fmt::Display for NotAfterNow {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(
            f,
            "a wake at {:?} is not later than now, {:?}",
            self.at.since_start(),
            self.now.since_start()
        )
    }
}

impl std::error::Error for NotAfterNow {}

/// What a [`Step`](super::Step) reaches the world through, for one step
/// of one proc: the world's state `S`, and the core it shares with every
/// other proc, whose type is `P`.
///
/// Time stands still for the length of a step: [`now`](Self::now) is the
/// time [`World::step`](super::World::step) was called with. Each call
/// that finds nothing to do now (a [`recv`](Self::recv) of an empty
/// link, a refused [`send`](Self::send) or [`charge`](Self::charge), an
/// ask not yet [`answered`](Self::answered)) declares a wait at the same
/// time, and the world readies the proc when what it waits for comes. So
/// does [`wake_at`](Self::wake_at). What a step declared is forgotten the
/// next time it is stepped.
#[cfg_attr(all(verus_keep_ghost, verus_world), verus_verify)]
pub struct Env<'w, S, P> {
    core: &'w mut Core,
    state: &'w mut S,
    /// Procs spawned in this step, in spawn order, until the world puts
    /// them in place.
    spawned: &'w mut Fifo<(ProcId, P), SPAWNED>,
    me: ProcId,
    budget: BudgetId,
    declared: &'w mut Declared,
    cancelling: bool,
}

/// A proc's budget node, as one step of the proc reaches it: for code
/// that charges for what it holds but sees neither the world's state nor
/// its procs, such as a layer of a connection's stack, which reaches it
/// through its own environment. It is [`Env::charge`] and
/// [`Env::release`] with no type parameters, and what it declares is the
/// step's: a refused charge makes the proc wait for room.
pub struct Room<'w> {
    core: &'w mut Core,
    me: ProcId,
    budget: BudgetId,
    declared: &'w mut Declared,
}

impl Room<'_> {
    /// The time of the step.
    pub fn now(&self) -> Instant {
        self.core.now
    }

    /// A charge of `bytes` to the proc's budget node, as
    /// [`Env::charge`]: `None` when it does not fit, which declares a wait
    /// for room for `bytes`.
    pub fn charge(&mut self, bytes: usize) -> Option<Charge> {
        match self.core.charge(self.me, bytes) {
            Some(charge) => {
                self.declared.worked |= bytes > 0;
                Some(charge)
            }
            None => {
                self.core
                    .wait_room(self.me, Want::Charge, self.budget, bytes);
                None
            }
        }
    }

    /// Gives back a charge, as [`Env::release`].
    ///
    /// # Panics
    ///
    /// If the charge was given back already, or was made in another
    /// world.
    pub fn release(&mut self, charge: Charge) {
        self.declared.worked |= self.core.release(charge);
    }

    /// This view again, for a shorter time: what a call that hands it on
    /// and keeps it after gives away.
    pub fn reborrow(&mut self) -> Room<'_> {
        Room {
            core: &mut *self.core,
            me: self.me,
            budget: self.budget,
            declared: &mut *self.declared,
        }
    }
}

// Verus reads this block, and not the one after it, whose methods a proc's
// step calls.
#[cfg_attr(all(verus_keep_ghost, verus_world), verus_verify)]
impl<'w, S, P> Env<'w, S, P> {
    /// An env for one step of `me`, or for its cancel, which declares
    /// what the step waits for in `declared`.
    #[cfg_attr(all(verus_keep_ghost, verus_world), verus_spec(made =>
        requires old(core).kept(), old(core).has_proc(me),
        ensures made.kept(), made.time() == old(core).now,
            made.landing() == (*final(core), *final(state), *final(spawned), *final(declared)),
    ))]
    pub(super) fn new(
        core: &'w mut Core,
        state: &'w mut S,
        spawned: &'w mut Fifo<(ProcId, P), SPAWNED>,
        declared: &'w mut Declared,
        me: ProcId,
        cancelling: bool,
    ) -> Env<'w, S, P> {
        let budget = core
            .budget_of(me)
            .expect("an env is made for a proc that has not retired");
        Env {
            core,
            state,
            spawned,
            me,
            budget,
            declared,
            cancelling,
        }
    }
}

impl<'w, S, P> Env<'w, S, P> {
    /// The proc's budget node, for code that charges it without the
    /// world's state or procs.
    pub fn room(&mut self) -> Room<'_> {
        Room {
            core: &mut *self.core,
            me: self.me,
            budget: self.budget,
            declared: &mut *self.declared,
        }
    }

    /// The time of this step.
    #[cfg_attr(all(verus_keep_ghost, verus_world), vstd::prelude::verus_spec(result =>
        ensures result == self.time(),
    ))]
    pub fn now(&self) -> Instant {
        self.core.now
    }

    /// Asks to be stepped at `at`, which must be later than now. A proc
    /// has one wake time: called more than once in a step, the earliest
    /// time asked for is kept.
    #[cfg_attr(all(verus_keep_ghost, verus_world), vstd::prelude::verus_spec(result =>
        requires old(self).kept(),
        ensures final(self).kept(), old(self).framed(&*final(self)),
            final(self).reached().0 == old(self).reached().0,
            super::verus_proofs::wake_request(
                old(self).time(),
                old(self).declared_wake(),
                at,
                final(self).declared_wake(),
                result,
            ),
    ))]
    pub fn wake_at(&mut self, at: Instant) -> Result<(), NotAfterNow> {
        if at <= self.core.now {
            return Err(NotAfterNow {
                at,
                now: self.core.now,
            });
        }
        #[cfg(all(verus_keep_ghost, verus_world))]
        proof! { super::verus_proofs::instants_equal(); }
        let wake = self.declared.wake.get_or_insert(at);
        *wake = (*wake).min(at);
        Ok(())
    }

    /// Asks to be stepped again in this turn: "I did work and have more".
    /// A step that did no work does not call it: the world ends a proc that
    /// does, and reports it as [`Misstep::AgainWithoutWork`] in the
    /// [`Turn`](super::Turn) that [`World::step`](super::World::step)
    /// returns.
    ///
    /// [`Misstep::AgainWithoutWork`]: super::Misstep::AgainWithoutWork
    #[cfg_attr(all(verus_keep_ghost, verus_world), vstd::prelude::verus_spec(
        requires old(self).kept(),
        ensures final(self).kept(), old(self).framed(&*final(self)),
    ))]
    pub fn again(&mut self) {
        self.declared.again = true;
    }

    /// Whether this step has done work that permits [`Self::again`].
    /// Taking or queuing a packet, creating a resource, handing on or
    /// closing an end, consuming an answer, and taking or releasing a
    /// charge count as work. A timer firing or a dropped send alone does
    /// not.
    #[cfg_attr(all(verus_keep_ghost, verus_world), vstd::prelude::verus_verify)]
    pub fn worked(&self) -> bool {
        self.declared.worked
    }

    /// The world's state.
    #[cfg_attr(all(verus_keep_ghost, verus_world), vstd::prelude::verus_spec(
        requires old(self).kept(),
        ensures final(self).kept(), final(self).reached().0 == old(self).reached().0,
    ))]
    pub fn state(&mut self) -> &mut S {
        &mut *self.state
    }

    /// Checks that `end` is this proc's to use.
    fn mine(&self, end: LinkEnd) {
        assert!(
            self.core.may_use(self.me, end),
            "a proc uses only an end that belongs to it"
        );
    }

    /// The bytes waiting to be read at `end`, as its link's limit counts
    /// them: each packet's capacity and [`PACKET_COST`](crate::PACKET_COST).
    /// Zero once the link is gone.
    #[cfg_attr(all(verus_keep_ghost, verus_world), vstd::prelude::verus_verify)]
    pub fn queued(&self, end: LinkEnd) -> usize {
        match self.core.links.rest(end.link) {
            Some(ends) => ends.end(end.side).held,
            None => 0,
        }
    }

    /// The next packet sent to `end`. `Ok(None)` when there is none yet,
    /// which declares a wait for one. [`Closed`] once the link is closed
    /// and every packet sent to `end` has been read.
    ///
    /// # Panics
    ///
    /// If `end` does not belong to this proc.
    pub fn recv(&mut self, end: LinkEnd) -> Result<Option<Packet>, Closed> {
        self.mine(end);
        match self.core.take(end) {
            Taken::Packet(packet) => {
                self.declared.worked = true;
                Ok(Some(packet))
            }
            Taken::Empty => {
                if !without!(self.core, RecvForgetsWait) {
                    self.core.wait_recv(self.me, end);
                }
                Ok(None)
            }
            Taken::Closed => Err(Closed),
        }
    }

    /// The proc that waits to receive at `end`, if one does: for an async
    /// run, which wakes that proc's task when it sends to the end.
    #[cfg_attr(all(verus_keep_ghost, verus_world), vstd::prelude::verus_verify)]
    pub(crate) fn recv_waiter(&self, end: LinkEnd) -> Option<ProcId> {
        self.core.recv_waiter(end)
    }

    /// Sends `packet` from `end` to the other end of its link.
    ///
    /// When the other end's queue has no room for it now, the packet is
    /// handed back and a wait for room for it is declared: room under the
    /// link's limit, or room in the budget node that pays for the link,
    /// which the packet waits for as a charge does
    /// ([`charge`](Self::charge)), by the same rule for reservations. A
    /// packet sent into a closed link is dropped, and so is a packet larger
    /// than the link's whole limit, which could never fit: both count as
    /// sent.
    ///
    /// `end` may also be the post end of an inbox ([`inbox`](Self::inbox)),
    /// which any proc sends through. A post the inbox has no room for
    /// waits on this proc, in the inbox's line of posters, and the proc
    /// is readied, oldest poster first, when the reader takes from it.
    ///
    /// # Panics
    ///
    /// If `end` does not belong to this proc, and is no inbox's post end.
    pub fn send(&mut self, end: LinkEnd, packet: Packet) -> Result<(), Packet> {
        let post = self.core.is_post(end);
        if !post {
            self.mine(end);
        }
        match self.core.put(self.me, end, packet) {
            Ok(Put::Queued) => {
                self.declared.worked = true;
                Ok(())
            }
            Ok(Put::Dropped) => Ok(()),
            Err(Refused::Link { packet, need }) => {
                if post {
                    self.core.wait_post(self.me, end, need);
                } else {
                    self.core.wait_send(self.me, end, need);
                }
                Err(packet)
            }
            Err(Refused::Room {
                packet,
                need,
                want,
                through,
            }) => {
                self.core.wait_room(self.me, want, through, need);
                Err(packet)
            }
        }
    }

    /// A new link between two ends, each of whose queues holds at most
    /// `limit` bytes if there is a limit, counting each packet's capacity
    /// and [`PACKET_COST`](crate::PACKET_COST). What its queues hold counts
    /// against this proc's budget node, and a send waits while it has no
    /// room. Both ends belong to this proc until it hands them on with
    /// [`give`](Self::give).
    pub fn link(&mut self, limit: Option<usize>) -> (LinkEnd, LinkEnd) {
        self.link_in(self.budget, limit)
    }

    /// A new link as [`link`](Self::link) makes, whose queues count
    /// against `node`, this proc's node or one under it, such as the node
    /// of a proc it spawns into it with [`spawn_in`](Self::spawn_in): what
    /// waits in a link to a connection counts against the connection.
    ///
    /// # Panics
    ///
    /// If `node` is neither this proc's node nor under it.
    pub fn link_in(&mut self, node: BudgetId, limit: Option<usize>) -> (LinkEnd, LinkEnd) {
        assert!(
            node == self.budget || self.core.budgets.is_under(node, self.budget),
            "a proc's links are paid for by its own node or one under it"
        );
        self.declared.worked = true;
        let (a, b) = self.core.link(limit, Some(node));
        self.core.give(a, self.me);
        self.core.give(b, self.me);
        (a, b)
    }

    /// A new inbox that this proc reads and any proc may send to: its read
    /// end, which belongs to this proc, and its post end, which belongs to
    /// no proc and which others send through with [`send`](Self::send).
    /// It holds at most `limit` bytes if there is a limit, counting each
    /// packet as a link does, and what it holds counts against this
    /// proc's node, which is what it costs the reader to keep. It closes
    /// with its read end.
    pub fn inbox(&mut self, limit: Option<usize>) -> (LinkEnd, LinkEnd) {
        self.inbox_in(self.budget, limit)
    }

    /// A new inbox as [`inbox`](Self::inbox) makes, whose queue counts
    /// against `node`, this proc's node or one under it: for a proc this
    /// one spawns into `node` with [`spawn_in`](Self::spawn_in) and hands
    /// the read end with [`give`](Self::give), so what waits for it counts
    /// against it from the step that made it.
    ///
    /// # Panics
    ///
    /// If `node` is neither this proc's node nor under it.
    pub fn inbox_in(&mut self, node: BudgetId, limit: Option<usize>) -> (LinkEnd, LinkEnd) {
        assert!(
            node == self.budget || self.core.budgets.is_under(node, self.budget),
            "a proc's links are paid for by its own node or one under it"
        );
        self.declared.worked = true;
        let (read, post) = self.core.inbox(limit, node);
        self.core.give(read, self.me);
        (read, post)
    }

    /// Closes `end`, and the link with it. The end stays this proc's: it
    /// reads what was sent to it before, then [`Closed`].
    ///
    /// # Panics
    ///
    /// If `end` does not belong to this proc.
    pub fn close(&mut self, end: LinkEnd) {
        self.mine(end);
        if self.core.close(end) {
            self.declared.worked = true;
        }
    }

    /// Hands `end`, which belongs to this proc, to proc `to`: it closes
    /// when `to` retires, and no longer when this proc does. An end handed
    /// to a proc that has retired closes.
    ///
    /// # Panics
    ///
    /// If `end` does not belong to this proc.
    pub fn give(&mut self, end: LinkEnd, to: ProcId) {
        self.mine(end);
        self.declared.worked = true;
        self.core.give(end, to);
    }

    /// Makes `end` this proc's if it belongs to no proc or to this proc
    /// already. What it waited for there is forgotten, and the end closes
    /// when this proc retires. A closed end stays closed.
    ///
    /// To move an end between procs, its owner first calls
    /// [`let_go`](Self::let_go), or hands it over with [`give`](Self::give).
    ///
    /// # Panics
    ///
    /// If `end` belongs to another proc.
    pub fn take(&mut self, end: LinkEnd) {
        self.core.adopt(end, self.me);
    }

    /// Makes `end` this proc's from whichever proc it belongs to, ending
    /// that proc's waits there: for an async run, whose pair ends move
    /// with their handles from task to task. It goes away with the async
    /// run, once every proc owns its ends for its whole life.
    pub(crate) fn take_over(&mut self, end: LinkEnd) {
        self.core.let_go(end);
        self.core.adopt(end, self.me);
    }

    /// Whether `end` belongs to this proc: for an async run, whose tasks
    /// take a pair's end over from one another.
    #[cfg_attr(all(verus_keep_ghost, verus_world), vstd::prelude::verus_verify)]
    pub(crate) fn holds(&self, end: LinkEnd) -> bool {
        match self.core.links.get(end.link) {
            Some(link) => link.owner(end.side) == Some(self.me),
            None => false,
        }
    }

    /// Hands `end`, which belongs to this proc, to no proc: this proc no
    /// longer waits there, and the end no longer closes when it retires.
    /// A proc takes it back with [`take`](Self::take) to use it.
    ///
    /// # Panics
    ///
    /// If `end` does not belong to this proc.
    pub fn let_go(&mut self, end: LinkEnd) {
        self.mine(end);
        self.core.let_go(end);
    }

    /// Ends proc `id`, a proc under this one: once this step returns, the
    /// world cancels it, its own children first, and retires it, as it
    /// would on this proc's retirement. A proc that has retired already is
    /// passed over.
    ///
    /// # Panics
    ///
    /// If `id` is a live proc that is not under this one.
    pub fn cancel(&mut self, id: ProcId) {
        if !self.core.is_live(id) {
            return;
        }
        assert!(
            self.core.is_under(id, self.me),
            "a proc ends only a proc under it"
        );
        self.declared.worked = true;
        self.declared.ended.push(id);
    }

    /// A charge of `bytes` to this proc's budget node, the only node a
    /// proc charges. `None` when it or a node above it has no room, which
    /// declares a wait for room for `bytes`: the proc is readied once that
    /// many bytes go through, and not before.
    ///
    /// A charge that fits goes through, even while older procs wait for
    /// more room than is left: the proc that asked for too much waits
    /// alone. A release readies the waits whose bytes now go through,
    /// oldest first. Against starvation, once charges have passed the
    /// oldest wait a node with a limit has no room for as many times as
    /// the world's room skip bound
    /// ([`World::with_room_skip_bound`](super::World::with_room_skip_bound)),
    /// that wait holds the node's reservation: a charge through the node
    /// that would eat into the room it needs is refused, and one that
    /// leaves that room goes through, until the wait is served or its proc
    /// ends. A wait keeps its age across steps while each step asks again,
    /// and ends with a step that does not. A charge larger than a node's
    /// whole limit waits until the step's own timer ends the wait, and
    /// holds no one back.
    pub fn charge(&mut self, bytes: usize) -> Option<Charge> {
        self.room().charge(bytes)
    }

    /// Gives back a charge, and readies whoever waits for the room it
    /// frees, oldest wait first.
    ///
    /// # Panics
    ///
    /// If the charge was given back already, or was made in another
    /// world: its node holds fewer bytes than it.
    pub fn release(&mut self, charge: Charge) {
        self.room().release(charge);
    }

    /// A new budget node under this proc's, of at most `limit` bytes.
    /// What is charged to it counts in this proc's node too.
    pub fn child_budget(&mut self, limit: usize) -> BudgetId {
        self.declared.worked = true;
        self.core.add_budget(Some(self.budget), limit)
    }

    /// Retires `budget`, a node this proc made with
    /// [`child_budget`](Self::child_budget) or one under it, and every
    /// node under that. What they held is given back to the nodes above,
    /// and a charge made against them gives nothing back after. An
    /// attachment one of them paid for is paid for by the world's root
    /// from then on.
    ///
    /// # Panics
    ///
    /// If `budget` is not under this proc's own node, or if a proc spawned
    /// into it, or into a node under it, has not retired: a proc charges
    /// its node for as long as it runs.
    pub fn retire(&mut self, budget: BudgetId) {
        assert!(
            self.core.budgets.is_under(budget, self.budget),
            "a proc retires only budget nodes under its own"
        );
        assert!(
            !self.core.charged(budget),
            "a budget node is retired only once no proc charges it"
        );
        self.declared.worked = true;
        self.core.retire_budget(budget);
    }

    /// Spawns `part` as a child of this proc, and returns its id. It is
    /// stepped once this step ends, after the procs already ready. It is
    /// cancelled when this proc retires, if it has not finished first.
    ///
    /// # Panics
    ///
    /// In a step's [`cancel`](super::Step::cancel): a proc being retired
    /// starts nothing.
    pub fn spawn(&mut self, part: impl Into<P>) -> ProcId {
        self.spawn_charging(None, part.into())
    }

    /// Spawns `part` as [`spawn`](Self::spawn) does, with its charges going
    /// to `budget`, this proc's own node or one under it, such as one made
    /// with [`child_budget`](Self::child_budget): the child's
    /// [`charge`](Self::charge) waits while `budget` has no room.
    ///
    /// # Panics
    ///
    /// If `budget` is neither this proc's node nor under it, and in a
    /// step's [`cancel`](super::Step::cancel).
    pub fn spawn_in(&mut self, budget: BudgetId, part: impl Into<P>) -> ProcId {
        assert!(
            budget == self.budget || self.core.budgets.is_under(budget, self.budget),
            "a proc spawns only into its own budget node or one under it"
        );
        self.spawn_charging(Some(budget), part.into())
    }

    /// Spawns `part` as a proc under no proc, as
    /// [`World::spawn`](super::World::spawn) with no parent does, and
    /// returns its id. It is stepped once this step ends, after the procs
    /// already ready. For a proc whose life follows something this proc
    /// hands on, such as a link end.
    ///
    /// Its budget node is under the world's root, not under this proc's,
    /// so what it charges counts against the root alone, and this proc's
    /// node and its limits never refuse it. No proc cancels it: not this
    /// proc's retiring, and not [`cancel`](Self::cancel), which ends only
    /// procs under the caller. It retires when its own step finishes, or
    /// when the world's owner cancels it ([`World::cancel`](super::World::cancel)).
    ///
    /// # Panics
    ///
    /// In a step's [`cancel`](super::Step::cancel).
    pub fn spawn_free(&mut self, part: impl Into<P>) -> ProcId {
        assert!(!self.cancelling, "a step being cancelled spawns nothing");
        self.declared.worked = true;
        let id = self.core.add_proc(None, None);
        self.spawned.push_back((id, part.into()));
        id
    }

    fn spawn_charging(&mut self, budget: Option<BudgetId>, part: P) -> ProcId {
        assert!(!self.cancelling, "a step being cancelled spawns nothing");
        self.declared.worked = true;
        let id = self.core.add_proc(Some(self.me), budget);
        self.spawned.push_back((id, part));
        id
    }

    /// Makes a request of the outside, and returns its id. The request
    /// itself goes in the world's state, under this id, for the world's
    /// owner to find; [`AskId`] says how the answer comes back.
    pub fn ask(&mut self) -> AskId {
        self.declared.worked = true;
        self.core.ask(self.me)
    }

    /// Whether the answer to `id` has come. False while it has not, which
    /// declares a wait for it. Once it has, the core forgets the ask, and
    /// asking again is true with nothing to wait for.
    #[cfg_attr(all(verus_keep_ghost, verus_world), vstd::prelude::verus_spec(
        requires old(self).kept(),
        ensures final(self).kept(), old(self).framed(&*final(self)),
    ))]
    pub fn answered(&mut self, id: AskId) -> bool {
        match self.core.answered(id) {
            Some(true) => {
                self.declared.worked = true;
                true
            }
            Some(false) => {
                self.core.wait_answer(self.me, id);
                false
            }
            None => true,
        }
    }

    /// Forgets ask `id` of this proc, answered or not: the core keeps it
    /// no longer, and an answer to it that comes later is dropped. A step
    /// cancelled while it waits for an answer forgets its ask, so a proc
    /// that outlives many such steps keeps none of their asks. An ask of
    /// another proc, or one the core no longer keeps, is passed over.
    #[cfg_attr(all(verus_keep_ghost, verus_world), vstd::prelude::verus_spec(
        requires old(self).kept(),
        ensures final(self).kept(), old(self).framed(&*final(self)),
    ))]
    pub fn forget(&mut self, id: AskId) {
        self.core.forget(self.me, id);
    }

    /// Waits for the next answer to `id`, which keeps its id: an answer
    /// that has come is taken, and is true; false while none has come.
    /// Either way this proc is readied by the next answer. `None` if the
    /// core keeps no such ask: its answer was read with
    /// [`answered`](Self::answered), and a new ask is needed.
    ///
    /// A proc that waits on one ask again and again, as an async task's
    /// waker does, keeps one ask this way, where reading each answer and
    /// asking anew makes and forgets one for every answer.
    #[cfg_attr(all(verus_keep_ghost, verus_world), vstd::prelude::verus_spec(
        requires old(self).kept(),
        ensures final(self).kept(), old(self).framed(&*final(self)),
    ))]
    pub fn ask_again(&mut self, id: AskId) -> Option<bool> {
        let answered = self.core.ask_again(self.me, id)?;
        if answered {
            self.declared.worked = true;
        }
        Some(answered)
    }
}

#[cfg(all(verus_keep_ghost, verus_world))]
#[path = "../../verification/verus/world/env.rs"]
mod verus_proofs;
