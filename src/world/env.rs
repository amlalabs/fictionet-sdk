//! [`Env`]: what a step reaches the world through.

use std::collections::VecDeque;

use fictionet_buf::{Arena, Charge, Id};

use super::ProcId;
use super::ask::{Ask, AskId, Queue};
use super::attach::AttachId;
use super::budget::BudgetId;
use super::core::{Core, Declared, Refused, Taken};
use super::kind::{Data, Erased, Kind, Opaque, Part, Shelf};
use super::link::{Closed, LinkEnd};
use crate::Packet;
use crate::entropy::Stream;
use crate::time::Instant;

/// A wake time that is not later than now:
/// [`Env::wake_at`] refused it. The time has come.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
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

/// What a world holds by kind: its typed values, its asks, and the procs
/// a step spawned, until the world puts them in place.
pub(super) struct Typed<K: Kind> {
    /// States, events, and an opaque world's asks.
    pub(super) shelf: Shelf<K>,
    /// Procs spawned by the step being run, in spawn order.
    pub(super) spawned: Vec<(ProcId, Box<dyn Erased<K>>)>,
}

impl<K: Kind> Typed<K> {
    pub(super) fn new() -> Typed<K> {
        Typed {
            shelf: Shelf::new(),
            spawned: Vec::new(),
        }
    }
}

/// What a [`Step`](super::Step) reaches the world through, for one step
/// of one proc.
///
/// Time stands still for the length of a step: [`now`](Self::now) is the
/// time [`World::step`](super::World::step) was called with. Each call
/// that finds nothing to do now (a [`recv`](Self::recv) of an empty
/// link, a refused [`send`](Self::send) or [`charge`](Self::charge), a
/// [`reply`](Self::reply) not yet come) declares a wait at the same time,
/// and the world readies the proc when what it waits for comes. So does
/// [`wake_at`](Self::wake_at). What a step declared is forgotten the next
/// time it is stepped.
///
/// `K` is the kind of the world, and with it what the step may add to it.
pub struct Env<'w, K: Kind = Opaque> {
    core: &'w mut Core,
    typed: &'w mut Typed<K>,
    me: ProcId,
    budget: BudgetId,
    declared: Declared,
    cancelling: bool,
}

impl<'w, K: Kind> Env<'w, K> {
    /// An env for one step of `me`, or for its cancel.
    pub(super) fn new(
        core: &'w mut Core,
        typed: &'w mut Typed<K>,
        me: ProcId,
        cancelling: bool,
    ) -> Env<'w, K> {
        let budget = core
            .budget_of(me)
            .expect("an env is made for a proc that has not retired");
        Env {
            core,
            typed,
            me,
            budget,
            declared: Declared::default(),
            cancelling,
        }
    }

    /// What the step declared.
    pub(super) fn finish(self) -> Declared {
        self.declared
    }

    /// The time of this step.
    pub fn now(&self) -> Instant {
        self.core.now
    }

    /// Asks to be stepped at `at`, which must be later than now. A proc
    /// has one wake time: called more than once in a step, the earliest
    /// time asked for is kept.
    pub fn wake_at(&mut self, at: Instant) -> Result<(), NotAfterNow> {
        if at <= self.core.now {
            return Err(NotAfterNow {
                at,
                now: self.core.now,
            });
        }
        let wake = self.declared.wake.get_or_insert(at);
        *wake = (*wake).min(at);
        Ok(())
    }

    /// Asks to be stepped again in this turn: "I did work and have more".
    /// A step that did nothing does not call it.
    pub fn again(&mut self) {
        self.declared.again = true;
    }

    /// The next packet sent to `end`. `Ok(None)` when there is none yet,
    /// which declares a wait for one. [`Closed`] once the link is closed
    /// and every packet sent to `end` has been read.
    ///
    /// `end` belongs to this proc from now on.
    pub fn recv(&mut self, end: LinkEnd) -> Result<Option<Packet>, Closed> {
        self.core.claim(end, self.me);
        match self.core.take(end) {
            Taken::Packet(packet) => {
                self.declared.worked = true;
                Ok(Some(packet))
            }
            Taken::Empty => {
                self.declared.recv.push(end);
                Ok(None)
            }
            Taken::Closed => Err(Closed),
        }
    }

    /// Sends `packet` from `end` to the other end of its link.
    ///
    /// When the other end's queue has no room for it now, the packet is
    /// handed back and a wait for room is declared. A packet sent into a
    /// closed link is dropped, and so is a packet larger than the link's
    /// whole limit, which could never fit: both count as sent.
    ///
    /// `end` belongs to this proc from now on.
    pub fn send(&mut self, end: LinkEnd, packet: Packet) -> Result<(), Packet> {
        self.core.claim(end, self.me);
        match self.core.put(end, packet) {
            Ok(()) => {
                self.declared.worked = true;
                Ok(())
            }
            Err((packet, Refused::Limit(need))) => {
                self.declared.send.push((end, need));
                Err(packet)
            }
            Err((packet, Refused::Room(node, need))) => {
                self.declared.send.push((end, need));
                self.declared.rooms.push((node, need));
                Err(packet)
            }
        }
    }

    /// A new link between two ends, each of whose queues holds at most
    /// `limit` bytes if there is a limit, counting each packet's capacity
    /// and [`PACKET_COST`](crate::PACKET_COST).
    pub fn link(&mut self, limit: Option<usize>) -> (LinkEnd, LinkEnd) {
        self.declared.worked = true;
        self.core.link(limit, None)
    }

    /// Closes `end`, and the link with it.
    pub fn close(&mut self, end: LinkEnd) {
        self.declared.worked = true;
        self.core.close(end);
    }

    /// A charge of `bytes` to this proc's budget node. `None` when it has
    /// no room, which declares a wait for room: the proc is readied once
    /// that many bytes fit. A charge larger than the node's whole limit
    /// never fits, and its wait never ends.
    ///
    /// The charge is today's [`Charge`], which a forking world's parts
    /// cannot hold, since it is not [`Fork`](fictionet_buf::Fork). The
    /// ledger's merge replaces it, and adds the calls that keep, admit and
    /// split paid bytes.
    pub fn charge(&mut self, bytes: usize) -> Option<Charge> {
        match self.core.budget(self.budget).try_charge(bytes) {
            Some(charge) => {
                self.declared.worked = true;
                Some(charge)
            }
            None => {
                self.declared.rooms.push((self.budget, bytes));
                None
            }
        }
    }

    /// Gives back a charge. The world readies whoever waits for the room
    /// once the step ends.
    ///
    /// Until the ledger's merge a [`Charge`] also gives its bytes back when
    /// it is dropped. This is the release a step makes on purpose.
    pub fn release(&mut self, charge: Charge) {
        self.declared.worked = true;
        drop(charge);
    }

    /// A new budget node under this proc's, with a count of its own of at
    /// most `limit` bytes. Until the ledger's merge, what is charged to it
    /// is not also counted in this proc's node.
    pub fn child_budget(&mut self, limit: usize) -> BudgetId {
        self.declared.worked = true;
        self.core.budgets.own(Some(self.budget), limit)
    }

    /// Retires `budget`, a node this proc made with
    /// [`child_budget`](Self::child_budget) or one under it, and every
    /// node under that. Charges already made stay valid. An attachment it
    /// paid for is paid by the world's root from then on.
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

    /// Pays for `attachment`'s frames from `budget` from now on, both the
    /// frames it sends in, which [`World::input`](super::World::input)
    /// refuses while the node has no room, and the frames sent to it,
    /// whose send is refused while it has none. The world's root pays
    /// until this is called, and again once the node retires.
    pub fn pay_from(&mut self, attachment: AttachId, budget: BudgetId) {
        self.declared.worked = true;
        self.core.pay_from(attachment, budget);
    }

    /// The world's random stream. Every proc draws from the one stream,
    /// seeded when the world was made, until the merge that gives each
    /// proc and connection a stream of its own.
    pub fn entropy(&mut self) -> &mut Stream {
        &mut self.core.entropy
    }

    /// The state `id` names.
    ///
    /// # Panics
    ///
    /// If `id` was not made by this world.
    pub fn state<T: 'static>(&mut self, id: Id<T>) -> &mut T {
        self.typed
            .shelf
            .get_mut::<Arena<T>>()
            .and_then(|states| states.get_mut(id))
            .expect("a state id names a state of its own world")
    }

    /// Adds `value` to the world's states, and returns its id.
    pub fn add_state<T: Data<K>>(&mut self, value: T) -> Id<T> {
        self.declared.worked = true;
        self.typed
            .shelf
            .get_or_make::<Arena<T>>(|| T::states(Arena::new()))
            .insert(value)
    }

    /// Spawns `part` as a child of this proc, and returns its id. It is
    /// stepped once this step ends, after the procs already ready. It is
    /// cancelled when this proc retires, if it has not finished first.
    ///
    /// A forking world takes only a part that is [`Fork`](fictionet_buf::Fork):
    /// `Part<Forks>` has no implementation for any other, so the call does
    /// not compile.
    ///
    /// # Panics
    ///
    /// In a step's [`cancel`](super::Step::cancel): a proc being retired
    /// starts nothing.
    pub fn spawn(&mut self, part: impl Part<K>) -> ProcId {
        self.spawn_charging(None, part)
    }

    /// Spawns `part` as [`spawn`](Self::spawn) does, with its charges going
    /// to `budget`, this proc's own node or one under it, such as one made
    /// with [`child_budget`](Self::child_budget): the child's
    /// [`charge`](Self::charge) is refused, and waits, while `budget` has
    /// no room.
    ///
    /// # Panics
    ///
    /// If `budget` is neither this proc's node nor under it, and in a
    /// step's [`cancel`](super::Step::cancel).
    pub fn spawn_in(&mut self, budget: BudgetId, part: impl Part<K>) -> ProcId {
        assert!(
            budget == self.budget || self.core.budgets.is_under(budget, self.budget),
            "a proc spawns only into its own budget node or one under it"
        );
        self.spawn_charging(Some(budget), part)
    }

    fn spawn_charging(&mut self, budget: Option<BudgetId>, part: impl Part<K>) -> ProcId {
        assert!(!self.cancelling, "a step being cancelled spawns nothing");
        self.declared.worked = true;
        let id = self.core.add_proc(Some(self.me), budget);
        self.typed.spawned.push((id, part.erase()));
        id
    }

    /// Emits `event`, for the world's owner to take with
    /// [`World::event`](super::World::event).
    pub fn emit<E: Data<K>>(&mut self, event: E) {
        self.declared.worked = true;
        self.typed
            .shelf
            .get_or_make::<VecDeque<E>>(|| E::events(VecDeque::new()))
            .push_back(event);
    }
}

impl Env<'_, Opaque> {
    /// Asks the outside for `ask`, and returns its id, to read the reply
    /// with [`reply`](Self::reply).
    pub fn ask<A: Ask>(&mut self, ask: A) -> AskId<A> {
        self.declared.worked = true;
        let number = self.core.new_ask(self.me);
        self.typed
            .shelf
            .get_or_make::<Queue<A>>(|| Box::new(Queue::<A>::new()))
            .waiting
            .push_back((number, ask));
        AskId::new(number)
    }

    /// The reply to `id`, once. `None` while it has not come, which
    /// declares a wait for it. A reply that is read is gone, and so is the
    /// ask: reading it again gives `None` with nothing to wait for.
    pub fn reply<A: Ask>(&mut self, id: AskId<A>) -> Option<A::Reply> {
        let reply = self
            .typed
            .shelf
            .get_mut::<Queue<A>>()
            .and_then(|queue| queue.replies.remove(&id.number));
        if reply.is_some() {
            self.declared.worked = true;
            self.core.asks.remove(&id.number);
        } else if self.core.asks.contains_key(&id.number) {
            self.declared.replies.push(id.number);
        }
        reply
    }
}
