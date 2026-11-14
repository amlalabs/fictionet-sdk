//! [`Env`]: what a step reaches the world through.

use super::budget::Want;
use super::core::{Core, Declared, Refused, SPAWNED, Taken};
use fictionet_buf::Fifo;

use super::{Arena, AskId, BudgetId, Charge, Closed, LinkEnd, Misstep, ProcId};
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

    /// The core, for the buffer table's calls ([`buffers`](super::buffers)).
    pub(super) fn core(&mut self) -> &mut Core {
        self.core
    }

    /// The proc whose step this is.
    pub(super) fn me(&self) -> ProcId {
        self.me
    }

    /// The proc's own budget node.
    pub(super) fn node(&self) -> BudgetId {
        self.budget
    }

    /// Notes a misstep of the step's.
    pub(super) fn misstep(&mut self, misstep: Misstep) {
        self.declared.misstep(misstep);
    }

    /// A charge of `bytes` to the proc's budget node, as
    /// [`Env::charge`]: `None` when it does not fit, which declares a wait
    /// for room for `bytes`.
    ///
    /// # Missteps
    ///
    /// [`Misstep::ArmingMaximum`] if it does not fit once the world has
    /// armed the most waits it numbers: `None`, and no wait.
    /// [`Misstep::ArenaFull`] if the world holds the most charges it
    /// can: `None`, and no wait.
    pub fn charge(&mut self, bytes: usize) -> Option<Charge> {
        if self.core.budgets.charges_full() {
            self.declared.misstep(Misstep::ArenaFull(Arena::Charges));
            return None;
        }
        let charge = self.charge_node(bytes);
        if charge.is_none() && self.core.budgets.contains(self.budget) {
            if self.core.arming_left() {
                self.core
                    .wait_room(self.me, Want::Charge, self.budget, bytes);
            } else {
                self.declared.misstep(Misstep::ArmingMaximum);
            }
        }
        charge
    }

    /// A charge of `bytes` to the proc's budget node, as
    /// [`charge`](Self::charge) makes it, by the same rule for room, but
    /// one that does not fit declares no wait: `None`, and the proc is
    /// not readied when room comes. For code that drops what it has no
    /// room for, such as a link's queue, rather than waiting for room.
    ///
    /// # Missteps
    ///
    /// [`Misstep::ArenaFull`] if the world holds the most charges it
    /// can: `None`.
    pub fn try_charge(&mut self, bytes: usize) -> Option<Charge> {
        if self.core.budgets.charges_full() {
            self.declared.misstep(Misstep::ArenaFull(Arena::Charges));
            return None;
        }
        self.charge_node(bytes)
    }

    /// A charge of `bytes` to the node this view charges, by the rule for
    /// room: the proc's own node, or a node under it
    /// ([`within`](Self::within)).
    fn charge_node(&mut self, bytes: usize) -> Option<Charge> {
        if self.core.budget_of(self.me) == Some(self.budget) {
            self.core.charge(self.me, bytes)
        } else {
            self.core.charge_in(self.me, self.budget, bytes)
        }
    }

    /// A new budget node under the node this view charges, of at most
    /// `limit` bytes, as [`Env::child_budget`]: what a layer makes for
    /// each child it carries, such as an HTTP/2 stream or an SSH channel,
    /// so that the child's bytes have a limit of their own and count in
    /// the connection's node too. The layer charges it through
    /// [`within`](Self::within) and ends it with [`retire`](Self::retire).
    ///
    /// # Missteps
    ///
    /// [`Misstep::ArenaFull`] if the nodes' arena is full: an id of no
    /// node, which every charge is refused by.
    pub fn child_budget(&mut self, limit: usize) -> BudgetId {
        if let Some(arena) = self.core.nodes_full() {
            self.declared.misstep(Misstep::ArenaFull(arena));
            return BudgetId::detached();
        }
        self.core.add_budget(Some(self.budget), limit)
    }

    /// This view, charging `node`, a node under the one it charges now
    /// ([`child_budget`](Self::child_budget)): every call on it counts
    /// against `node`, and so against every node above it. A charge, a
    /// block, a copy or a pooled block is `node`'s to pay for, an
    /// [`admit`](Self::admit) moves a buffer's payment to `node`, a
    /// window or a pool made through it is paid for by `node`, and a
    /// release takes charges on `node` and under it. A charge that does
    /// not fit, in `node` or in a node above it, is refused as any charge
    /// is, and declares the proc's wait for room in `node`: a layer that
    /// refuses a new child at once for it, with its protocol's reason,
    /// does so and is stepped again when the room comes, which costs
    /// nothing. Once `node` has retired, every charge through its view is
    /// refused and nothing waits.
    ///
    /// # Missteps
    ///
    /// [`Misstep::NodeOutsideTree`] if `node` is a node that is not under
    /// the node this view charges: the view returned charges no node, and
    /// every charge through it is refused.
    pub fn within(&mut self, node: BudgetId) -> Room<'_> {
        let budget = if self.core.budgets.is_under(node, self.budget) {
            node
        } else {
            if self.core.budgets.contains(node) {
                self.declared.misstep(Misstep::NodeOutsideTree(node));
            }
            BudgetId::detached()
        };
        Room {
            core: &mut *self.core,
            me: self.me,
            budget,
            declared: &mut *self.declared,
        }
    }

    /// Retires `node`, a node made with
    /// [`child_budget`](Self::child_budget) or one under it, and every
    /// node under that, as [`Env::retire`]: what they held is given back
    /// to the nodes above, and whoever waits for that room is readied. A
    /// charge made against them gives nothing back after. The buffers
    /// they paid for, their windows and their pools go out of the buffer
    /// table in the same call: a [`Kept`](fictionet_buf::Kept) piece of
    /// one names nothing from then on, so letting it go does nothing and
    /// admitting it pays for its block afresh, and credit such a buffer
    /// owed a window that is still there returns to it. So a layer ends a
    /// child with this one call, and walks none of the child's bytes.
    ///
    /// # Missteps
    ///
    /// [`Misstep::NodeOutsideTree`] if `node` is not under the node this
    /// view charges, and [`Misstep::RetiredCharged`] if a proc spawned
    /// into it, or into a node under it, has not retired: no node retires.
    pub fn retire(&mut self, node: BudgetId) {
        if !self.core.budgets.is_under(node, self.budget) {
            self.declared.misstep(Misstep::NodeOutsideTree(node));
            return;
        }
        if self.core.charged(node) {
            self.declared.misstep(Misstep::RetiredCharged(node));
            return;
        }
        self.core.retire_budget(node);
    }

    /// Gives back a charge, as [`Env::release`].
    ///
    /// # Missteps
    ///
    /// [`Misstep::ForeignCharge`] if the charge was given back already, was
    /// made in another world, or counts against a node other than this
    /// proc's own node and the nodes under it: nothing is given back.
    pub fn release(&mut self, charge: Charge) {
        if !self.core.budgets.returnable(&charge, self.budget) {
            self.declared.misstep(Misstep::ForeignCharge);
            return;
        }
        self.core.release(charge);
    }

    /// Makes `charge`, a charge on the proc's own node, stand for `bytes`,
    /// as [`Env::resize`]: false when more bytes do not fit, which leaves
    /// the charge as it was and declares a wait for room for the
    /// difference.
    ///
    /// # Missteps
    ///
    /// [`Misstep::ForeignCharge`] if the charge was given back already, was
    /// made in another world, or counts against a node other than this
    /// proc's own: false, and nothing changes. [`Misstep::ArmingMaximum`]
    /// if more bytes do not fit once the world has armed the most waits it
    /// numbers: false, and no wait.
    pub fn resize(&mut self, charge: &mut Charge, bytes: usize) -> bool {
        if charge.node() != self.budget || !self.core.budgets.holds_charge(charge) {
            self.declared.misstep(Misstep::ForeignCharge);
            return false;
        }
        if self.core.resize(self.me, charge, bytes) {
            return true;
        }
        if !self.core.arming_left() {
            self.declared.misstep(Misstep::ArmingMaximum);
            return false;
        }
        self.core
            .wait_room(self.me, Want::Charge, self.budget, bytes - charge.bytes());
        false
    }

    /// Folds `from` into `into`, as [`Env::absorb`].
    ///
    /// # Missteps
    ///
    /// [`Misstep::ForeignCharge`] unless both are charges the world holds
    /// on this proc's own node, and two charges: `from` is handed back,
    /// and nothing changes.
    pub fn absorb(&mut self, into: &mut Charge, from: Charge) -> Result<(), Charge> {
        if into.node() != self.budget || !self.core.absorb(into, &from) {
            self.declared.misstep(Misstep::ForeignCharge);
            return Err(from);
        }
        Ok(())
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

    /// The core, for a test that checks what a call leaves of it.
    #[cfg(test)]
    pub(super) fn core(&self) -> &Core {
        self.core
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

    /// Asks to be stepped again in this turn, behind the procs that are
    /// ready now: "I made progress and have more". The step says so
    /// itself, since only it knows what progress is: work between its own
    /// parts, such as bytes moved from a socket to the stack above it,
    /// changes nothing the world sees. A step that calls it every time
    /// keeps the turn from settling, as two procs that send each other
    /// packets with no delay do.
    #[cfg_attr(all(verus_keep_ghost, verus_world), vstd::prelude::verus_spec(
        requires old(self).kept(),
        ensures final(self).kept(), old(self).framed(&*final(self)),
    ))]
    pub fn again(&mut self) {
        self.declared.again = true;
    }

    /// The proc this step is of: what another proc rings it by
    /// ([`ring`](Self::ring)), once this one has left its id in the state.
    #[cfg_attr(all(verus_keep_ghost, verus_world), vstd::prelude::verus_spec(result =>
        ensures result == self.proc(),
    ))]
    pub fn id(&self) -> ProcId {
        self.me
    }

    /// This proc's budget node: what its charges count against, and the
    /// node a link, an inbox or a child it makes with no node named counts
    /// in. A proc names it to put those in its own node where a call takes
    /// a node.
    #[cfg_attr(all(verus_keep_ghost, verus_world), vstd::prelude::verus_spec(result =>
        ensures result == self.node_spec(),
    ))]
    pub fn node(&self) -> BudgetId {
        self.budget
    }

    /// Lends proc `proc` a step inside this one, whose moves `body` makes,
    /// and returns what `body` gives, or `None`, with `body` not called,
    /// if the proc has retired. It is for what outlives the proc that
    /// uses it: work or a handle that moves from proc to proc is held by
    /// a proc of its own, which whoever has the handle enters.
    ///
    /// Inside `body` the env is `proc`'s, as in any step of it, and
    /// nothing in it is this proc's: [`id`](Self::id) is `proc`. A charge
    /// counts against `proc`'s node, and only `proc`, in a step of its own
    /// or one lent to it, gives it back. An end made or taken is `proc`'s,
    /// a proc spawned is its child, and an ask is its ask. Every wait
    /// `body` declares, at a link, for room, for an answer or for a time,
    /// and [`again`](Self::again), is `proc`'s: when it comes, `proc` is
    /// readied and its own step runs, not this proc's, so `proc`'s step is
    /// what tells the proc that has the handle, with a
    /// [`ring`](Self::ring). And as in any step, what `proc` waited for
    /// before is forgotten: `body` declares what it waits for from here
    /// on. This proc's own waits are as they were.
    ///
    /// Entering this proc itself runs `body` with this env.
    ///
    /// # Missteps
    ///
    /// A rule of the env that `body` breaks is this proc's misstep: the
    /// call was this step's.
    pub fn enter<T>(
        &mut self,
        proc: ProcId,
        body: impl FnOnce(&mut Env<'_, S, P>) -> T,
    ) -> Option<T> {
        if proc == self.me {
            return Some(body(self));
        }
        let budget = self.core.budget_of(proc)?;
        self.core.clear_waits(proc);
        let mut declared = Declared::default();
        let out = body(&mut Env {
            core: &mut *self.core,
            state: &mut *self.state,
            spawned: &mut *self.spawned,
            me: proc,
            budget,
            declared: &mut declared,
            cancelling: self.cancelling,
        });
        for at in 0..declared.ended.len() {
            self.declared
                .ended
                .push(*declared.ended.get(at).expect("within the length"));
        }
        if let Some(misstep) = declared.misstep.take() {
            self.declared.misstep(misstep);
        }
        if !self.core.install(proc, declared.wake, declared.again) {
            self.declared.misstep(Misstep::ArmingMaximum);
        }
        Some(out)
    }

    /// Rings proc `proc`: it is stepped in this turn, behind the procs
    /// that are ready now, whatever it waits for. It is how one proc tells
    /// another that something in the world's state is there for it, such
    /// as a connection queued for a listener. The bell carries nothing: what
    /// was rung for is in the state, and a proc that is rung looks there. A
    /// proc that is ready already is stepped once, and a proc that has
    /// retired hears nothing.
    #[cfg_attr(all(verus_keep_ghost, verus_world), vstd::prelude::verus_spec(
        requires old(self).kept(),
        ensures final(self).kept(), old(self).framed(&*final(self)),
            final(self).reached().3 == old(self).reached().3,
    ))]
    pub fn ring(&mut self, proc: ProcId) {
        self.core.ready(proc);
    }

    /// The world's state.
    #[cfg_attr(all(verus_keep_ghost, verus_world), vstd::prelude::verus_spec(
        requires old(self).kept(),
        ensures final(self).kept(), final(self).reached().0 == old(self).reached().0,
    ))]
    pub fn state(&mut self) -> &mut S {
        &mut *self.state
    }

    /// Whether `end` is this proc's to use. If it is not, the step has
    /// misstepped with [`Misstep::ForeignEnd`].
    #[cfg_attr(all(verus_keep_ghost, verus_world), vstd::prelude::verus_spec(result =>
        ensures result == old(self).core.uses(old(self).me, end),
            result ==> old(self).unmoved(&*final(self)),
            !result ==> old(self).misstepped(&*final(self), Misstep::ForeignEnd(end)),
    ))]
    fn mine(&mut self, end: LinkEnd) -> bool {
        let mine = self.core.may_use(self.me, end);
        if !mine {
            self.declared.misstep(Misstep::ForeignEnd(end));
        }
        mine
    }

    /// Whether `node` is this proc's budget node or one under it. If it is
    /// not, the step has misstepped with [`Misstep::NodeOutsideTree`].
    #[cfg_attr(all(verus_keep_ghost, verus_world), vstd::prelude::verus_spec(result =>
        ensures result == (node.identity() == old(self).budget.identity()
                || old(self).core.budgets.parents_reach(
                    node, old(self).budget, old(self).core.budgets.node_count())),
            result ==> old(self).unmoved(&*final(self)),
            !result ==> old(self).misstepped(&*final(self), Misstep::NodeOutsideTree(node)),
    ))]
    fn in_tree(&mut self, node: BudgetId) -> bool {
        let inside = node == self.budget || self.core.budgets.is_under(node, self.budget);
        if !inside {
            self.declared.misstep(Misstep::NodeOutsideTree(node));
        }
        inside
    }

    /// Whether `full`, the arena found full if any, is none. If it names
    /// one, the step has misstepped with [`Misstep::ArenaFull`].
    #[cfg_attr(all(verus_keep_ghost, verus_world), vstd::prelude::verus_spec(result =>
        ensures result == full.is_none(),
            result ==> old(self).unmoved(&*final(self)),
            !result ==> old(self).misstepped(&*final(self), Misstep::ArenaFull(full.unwrap())),
    ))]
    fn room_in(&mut self, full: Option<Arena>) -> bool {
        match full {
            Some(arena) => {
                self.declared.misstep(Misstep::ArenaFull(arena));
                false
            }
            None => true,
        }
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

    /// How many packets wait to be read at `end`, an end this proc owns or
    /// the other end of one it owns: what it has not read yet, or what it
    /// sent that the other end has not taken. Zero once the link is gone.
    /// It declares no wait: it takes `&mut self` only to note the misstep.
    ///
    /// # Missteps
    ///
    /// [`Misstep::ForeignEnd`] if neither `end` nor the other end of its
    /// link belongs to this proc: zero.
    pub fn waiting(&mut self, end: LinkEnd) -> usize {
        if !self.core.may_use(self.me, end.other()) && !self.mine(end) {
            return 0;
        }
        match self.core.links.rest(end.link) {
            Some(ends) => ends.end(end.side).inbox.len(),
            None => 0,
        }
    }

    /// The next packet sent to `end`. `Ok(None)` when there is none yet,
    /// which declares a wait for one. [`Closed`] once the link is closed
    /// and every packet sent to `end` has been read.
    ///
    /// # Missteps
    ///
    /// [`Misstep::ForeignEnd`] if `end` belongs to another proc:
    /// [`Closed`], and nothing is taken.
    pub fn recv(&mut self, end: LinkEnd) -> Result<Option<Packet>, Closed> {
        if !self.mine(end) {
            return Err(Closed);
        }
        match self.core.take(end) {
            Taken::Packet(packet) => Ok(Some(packet)),
            Taken::Empty => {
                if !without!(self.core, RecvForgetsWait) {
                    self.core.wait_recv(self.me, end);
                }
                Ok(None)
            }
            Taken::Closed => Err(Closed),
        }
    }

    /// The next packet sent to `end`, with a charge on this proc's node for
    /// the bytes the link's queue counted for it, which this proc gives back
    /// when it lets the packet go. The bytes move from the link's paying
    /// node to this proc's: the queue's count is given back as the charge
    /// is made, so a packet that moves within one node's subtree is always
    /// taken. A packet is taken only with its charge. When the charge would
    /// not go through, the packet stays at the front, in its order, and the
    /// proc waits for that room as a refused [`charge`](Self::charge) does:
    /// `Ok(None)`. `Ok(None)` also when there is no packet yet, which
    /// declares a wait for one, and [`Closed`] as [`recv`](Self::recv)
    /// gives it.
    ///
    /// # Missteps
    ///
    /// [`Misstep::ForeignEnd`] if `end` belongs to another proc:
    /// [`Closed`], and nothing is taken. [`Misstep::ArenaFull`] and
    /// [`Misstep::ArmingMaximum`] as [`charge`](Self::charge) has them: `Ok(None)`,
    /// nothing is taken, and no wait.
    pub fn recv_paid(&mut self, end: LinkEnd) -> Result<Option<(Packet, Charge)>, Closed> {
        if !self.mine(end) {
            return Err(Closed);
        }
        if self.core.budgets.charges_full() {
            self.declared.misstep(Misstep::ArenaFull(Arena::Charges));
            return Ok(None);
        }
        match self.core.take_paid(self.me, end) {
            Ok(Taken::Packet(paid)) => Ok(Some(paid)),
            Ok(Taken::Empty) => {
                if !without!(self.core, RecvForgetsWait) {
                    self.core.wait_recv(self.me, end);
                }
                Ok(None)
            }
            Ok(Taken::Closed) => Err(Closed),
            Err(need) => {
                if self.core.arming_left() {
                    self.core
                        .wait_room(self.me, Want::Charge, self.budget, need);
                } else {
                    self.declared.misstep(Misstep::ArmingMaximum);
                }
                Ok(None)
            }
        }
    }

    /// Waits for the other end of `end`'s link to take a packet from its
    /// queue: a take there readies this proc, as a close of the link does.
    /// It is the wait a refused send declares, with no packet refused, for
    /// a proc that holds back what it would send until the other end takes
    /// what it sent before. It keeps any other wait at `end`, such as one
    /// for a packet sent to it.
    ///
    /// # Missteps
    ///
    /// [`Misstep::ForeignEnd`] if `end` belongs to another proc: no wait is
    /// declared.
    #[cfg_attr(all(verus_keep_ghost, verus_world), vstd::prelude::verus_spec(
        requires old(self).kept(),
        ensures final(self).kept(), old(self).framed(&*final(self)),
            !old(self).may_use(end)
                ==> old(self).misstepped(&*final(self), Misstep::ForeignEnd(end)),
            old(self).may_use(end) ==> final(self).reached().3 == old(self).reached().3,
    ))]
    pub fn wait_taken(&mut self, end: LinkEnd) {
        if self.mine(end) {
            self.core.wait_taken(self.me, end);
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
    /// # Missteps
    ///
    /// [`Misstep::ForeignEnd`] if `end` belongs to another proc and is no
    /// inbox's post end: `Ok`, and the packet is dropped.
    /// [`Misstep::ArmingMaximum`] if the packet waits to post or for room
    /// once the world has armed the most waits it numbers: the packet is
    /// handed back, and no wait is declared.
    pub fn send(&mut self, end: LinkEnd, packet: Packet) -> Result<(), Packet> {
        let post = self.core.is_post(end);
        if !post && !self.mine(end) {
            return Ok(());
        }
        let cost = super::link::cost(&packet);
        match self.core.put(self.me, end, packet, cost) {
            Ok(()) => Ok(()),
            Err(Refused::Link { packet, need }) if !post => {
                self.core.wait_send(self.me, end, need);
                Err(packet)
            }
            Err(Refused::Link { packet, .. } | Refused::Room { packet, .. })
                if !self.core.arming_left() =>
            {
                self.declared.misstep(Misstep::ArmingMaximum);
                Err(packet)
            }
            Err(Refused::Link { packet, need }) => {
                self.core.wait_post(self.me, end, need);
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
    /// # Missteps
    ///
    /// [`Misstep::NodeOutsideTree`] if `node` is neither this proc's node
    /// nor under it, and [`Misstep::ArenaFull`] if the links' arena is
    /// full: two ends of no link, which read [`Closed`].
    pub fn link_in(&mut self, node: BudgetId, limit: Option<usize>) -> (LinkEnd, LinkEnd) {
        if !self.in_tree(node) || !self.room_in(self.core.links_full()) {
            return LinkEnd::detached();
        }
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
    /// # Missteps
    ///
    /// As [`link_in`](Self::link_in).
    pub fn inbox_in(&mut self, node: BudgetId, limit: Option<usize>) -> (LinkEnd, LinkEnd) {
        if !self.in_tree(node) || !self.room_in(self.core.links_full()) {
            return LinkEnd::detached();
        }
        let (read, post) = self.core.inbox(limit, node);
        self.core.give(read, self.me);
        (read, post)
    }

    /// Attaches a sandbox called `name`, whose largest packet is `mtu`
    /// bytes, as [`World::attach`](super::World::attach) does, paid for by
    /// a new node of `limit` bytes under the world's root: for a run, whose
    /// tasks take sandboxes as they arrive and stand in for the world's
    /// owner there. Returns the attachment, its node, and its world end,
    /// which belongs to no proc. The caller holds the sandbox's name
    /// outside the world, so an attachment still here under that name is
    /// one whose sandbox has gone: it is detached first, and its node is
    /// left for whoever made it to retire.
    ///
    /// # Missteps
    ///
    /// [`Misstep::ArenaFull`] if the budget nodes', the links' or the
    /// attachments' arena is full, the last unless a stale attachment
    /// gives up its place: nothing changes, and the error names the arena.
    ///
    /// Verus proves the two steps it is made of, `attach_room` and
    /// `attach_paid`, and leaves it out, with the core's `detach` and
    /// `retire_budget` it calls between them, until those have contracts
    /// (groups 2 and 3 in `verification/verus/README.md`).
    #[cfg(all(feature = "listen", not(target_arch = "wasm32")))]
    #[cfg_attr(all(verus_keep_ghost, verus_world), verifier::external)]
    pub(crate) fn attach_outside(
        &mut self,
        name: &str,
        mtu: u16,
        limit: usize,
    ) -> Result<(super::AttachId, BudgetId, LinkEnd), crate::AttachError> {
        if let Some(stale) = self.attach_room(name)? {
            self.core.detach(stale);
        }
        match self.attach_paid(name, mtu, limit) {
            Ok(made) => Ok(made),
            Err((node, error)) => {
                self.core.retire_budget(node);
                Err(error)
            }
        }
    }

    /// The stale attachment called `name`, if one is, once the budget
    /// nodes', the links' and the attachments' arenas have room for an
    /// attachment from outside, the last unless the stale one gives up its
    /// place. If one is full, the step has misstepped with
    /// [`Misstep::ArenaFull`], and the error names the arena.
    #[cfg(all(feature = "listen", not(target_arch = "wasm32")))]
    #[cfg_attr(all(verus_keep_ghost, verus_world), vstd::prelude::verus_spec(result =>
        requires old(self).kept(),
        ensures final(self).kept(), old(self).attach_roomed(&*final(self), name, result),
    ))]
    fn attach_room(&mut self, name: &str) -> Result<Option<super::AttachId>, crate::AttachError> {
        let stale = self.core.attached_as(name);
        if let Some(arena) = self.core.outside_full(stale.is_some()) {
            self.declared.misstep(Misstep::ArenaFull(arena));
            return Err(crate::AttachError::ArenaFull(arena));
        }
        Ok(stale)
    }

    /// A new node of `limit` bytes under the root, and an attachment
    /// called `name`, whose largest packet is `mtu` bytes, paid for by it:
    /// the attachment, the node, and the attachment's world end. If the
    /// core refuses the attachment, the node and the refusal, for the
    /// caller to retire the node.
    #[cfg(all(feature = "listen", not(target_arch = "wasm32")))]
    #[cfg_attr(all(verus_keep_ghost, verus_world), vstd::prelude::verus_spec(result =>
        requires old(self).kept(), old(self).core.budgets.can_add(),
        ensures final(self).kept(),
            old(self).attach_paid_done(&*final(self), name, mtu, limit, result),
    ))]
    fn attach_paid(
        &mut self,
        name: &str,
        mtu: u16,
        limit: usize,
    ) -> Result<(super::AttachId, BudgetId, LinkEnd), (BudgetId, crate::AttachError)> {
        let node = self.core.add_budget(None, limit);
        match self.core.attach(name, mtu, node) {
            Ok(id) => {
                let end = self.core.end(id).expect("the attachment was just made");
                Ok((id, node, end))
            }
            Err(error) => Err((node, error)),
        }
    }

    /// What the world's core holds, read only, for a test of a run.
    #[cfg(test)]
    pub(crate) fn view(&self) -> super::View<'_> {
        super::View::of(self.core)
    }

    /// Closes `end`, and the link with it. The end stays this proc's: it
    /// reads what was sent to it before, then [`Closed`].
    ///
    /// # Missteps
    ///
    /// [`Misstep::ForeignEnd`] if `end` belongs to another proc: it stays
    /// open.
    pub fn close(&mut self, end: LinkEnd) {
        if !self.mine(end) {
            return;
        }
        self.core.close(end);
    }

    /// Hands `end`, which belongs to this proc, to proc `to`: it closes
    /// when `to` retires, and no longer when this proc does. An end handed
    /// to a proc that has retired closes.
    ///
    /// # Missteps
    ///
    /// [`Misstep::ForeignEnd`] if `end` belongs to another proc: it stays
    /// that proc's.
    pub fn give(&mut self, end: LinkEnd, to: ProcId) {
        if !self.mine(end) {
            return;
        }
        self.core.give(end, to);
    }

    /// Makes `end` this proc's if it belongs to no proc or to this proc
    /// already. What it waited for there is forgotten, and the end closes
    /// when this proc retires. A closed end stays closed.
    ///
    /// To move an end between procs, its owner first calls
    /// [`let_go`](Self::let_go), or hands it over with [`give`](Self::give).
    ///
    /// # Missteps
    ///
    /// [`Misstep::PostEndTaken`] if `end` is an inbox's post end, and
    /// [`Misstep::ForeignEnd`] if it belongs to another proc: it stays as
    /// it was.
    pub fn take(&mut self, end: LinkEnd) {
        if self.post_taken(end) {
            return;
        }
        if !self.core.may_take(self.me, end) {
            self.declared.misstep(Misstep::ForeignEnd(end));
            return;
        }
        self.core.hand_over(end, Some(self.me));
    }

    /// Makes `end` this proc's from whichever proc it belongs to, ending
    /// that proc's waits there: for an async run, whose pair ends move
    /// with their handles from task to task. It goes away with the async
    /// run, once every proc owns its ends for its whole life.
    ///
    /// # Missteps
    ///
    /// [`Misstep::PostEndTaken`] if `end` is an inbox's post end: it
    /// stays as it was.
    pub(crate) fn take_over(&mut self, end: LinkEnd) {
        if self.post_taken(end) {
            return;
        }
        self.core.hand_over(end, Some(self.me));
    }

    /// Whether `end` is an inbox's post end, which no proc takes. If it
    /// is, the step has misstepped with [`Misstep::PostEndTaken`].
    #[cfg_attr(all(verus_keep_ghost, verus_world), vstd::prelude::verus_spec(result =>
        ensures result == old(self).core.posts_to(end),
            !result ==> old(self).unmoved(&*final(self)),
            result ==> old(self).misstepped(&*final(self), Misstep::PostEndTaken(end)),
    ))]
    fn post_taken(&mut self, end: LinkEnd) -> bool {
        let post = self.core.is_post(end);
        if post {
            self.declared.misstep(Misstep::PostEndTaken(end));
        }
        post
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
    /// # Missteps
    ///
    /// [`Misstep::ForeignEnd`] if `end` belongs to another proc: it stays
    /// that proc's.
    pub fn let_go(&mut self, end: LinkEnd) {
        if self.mine(end) {
            self.core.let_go(end);
        }
    }

    /// Ends proc `id`, a proc under this one: once this step returns, the
    /// world cancels it, its own children first, and retires it, as it
    /// would on this proc's retirement. A proc that has retired already is
    /// passed over.
    ///
    /// # Missteps
    ///
    /// [`Misstep::CancelOutsideTree`] if `id` is a live proc that is not
    /// under this one: it goes on.
    pub fn cancel(&mut self, id: ProcId) {
        if !self.core.is_live(id) {
            return;
        }
        if !self.core.is_under(id, self.me) {
            self.declared.misstep(Misstep::CancelOutsideTree(id));
            return;
        }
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
    /// oldest wait a node with a limit has no room for
    /// [`ROOM_SKIP_BOUND`](super::ROOM_SKIP_BOUND) times, that wait holds
    /// the node's one reservation: a charge of another proc through the
    /// node that would eat into the room it needs is refused, and one that
    /// leaves that room goes through, until the wait is served or ends. The
    /// bound is a count of passes, not a time, so a world with no traffic
    /// reserves nothing, and its reservations follow from its calls alone.
    /// A wait keeps its age across steps while each step asks again, and
    /// ends with a step that does not, or when its proc retires. A charge
    /// larger than a node's whole limit waits until the step's own timer
    /// ends the wait, and holds no one back.
    ///
    /// A reservation stands until its wait ends. So a proc that waits for
    /// room with no timer of its own, at a node where room frees only when
    /// another proc's charge goes through, holds that node for good once
    /// it has the reservation: give such a wait a timer
    /// ([`timeout`](super::timeout)).
    ///
    /// # Missteps
    ///
    /// As [`Room::charge`].
    pub fn charge(&mut self, bytes: usize) -> Option<Charge> {
        self.room().charge(bytes)
    }

    /// Gives back a charge, and readies whoever waits for the room it
    /// frees, oldest wait first.
    ///
    /// # Missteps
    ///
    /// As [`Room::release`].
    pub fn release(&mut self, charge: Charge) {
        self.room().release(charge);
    }

    /// Makes `charge`, a charge on this proc's own node, stand for `bytes`:
    /// one charge for what a proc holds as that grows and shrinks, such as
    /// the bytes a connection keeps. Fewer bytes are given back, as
    /// [`release`](Self::release) gives a charge back. More go through by
    /// the rule [`charge`](Self::charge) has, as a charge of the
    /// difference: false when they do not fit, which leaves the charge as
    /// it was and declares a wait for room for the difference.
    ///
    /// # Missteps
    ///
    /// As [`Room::resize`].
    pub fn resize(&mut self, charge: &mut Charge, bytes: usize) -> bool {
        self.room().resize(charge, bytes)
    }

    /// Folds `from` into `into`, two charges on this proc's own node:
    /// `into` then stands for the bytes of both, and `from` is gone. No
    /// count changes in any node, so the fold never waits, is never
    /// refused for room, and readies no proc that waits for room: unlike
    /// giving `from` back and growing `into`, which lets an older wait
    /// take the bytes in between.
    ///
    /// # Missteps
    ///
    /// As [`Room::absorb`].
    pub fn absorb(&mut self, into: &mut Charge, from: Charge) -> Result<(), Charge> {
        self.room().absorb(into, from)
    }

    /// A new budget node under this proc's, of at most `limit` bytes.
    /// What is charged to it counts in this proc's node too.
    ///
    /// # Missteps
    ///
    /// [`Misstep::ArenaFull`] if the nodes' arena is full: an id of no
    /// node.
    pub fn child_budget(&mut self, limit: usize) -> BudgetId {
        if !self.room_in(self.core.nodes_full()) {
            return BudgetId::detached();
        }
        self.core.add_budget(Some(self.budget), limit)
    }

    /// Retires `budget`, a node this proc made with
    /// [`child_budget`](Self::child_budget) or one under it, and every
    /// node under that. What they held is given back to the nodes above,
    /// and a charge made against them gives nothing back after. An
    /// attachment one of them paid for is paid for by the world's root
    /// from then on.
    ///
    /// # Missteps
    ///
    /// [`Misstep::NodeOutsideTree`] if `budget` is not under this proc's
    /// own node, and [`Misstep::RetiredCharged`] if a proc spawned into
    /// it, or into a node under it, has not retired, since a proc charges
    /// its node for as long as it runs: no node retires.
    pub fn retire(&mut self, budget: BudgetId) {
        if !self.core.budgets.is_under(budget, self.budget) {
            self.declared.misstep(Misstep::NodeOutsideTree(budget));
            return;
        }
        if self.core.charged(budget) {
            self.declared.misstep(Misstep::RetiredCharged(budget));
            return;
        }
        self.core.retire_budget(budget);
    }

    /// Spawns `part` as a child of this proc, and returns its id. It is
    /// stepped once this step ends, after the procs already ready. It is
    /// cancelled when this proc retires, if it has not finished first.
    ///
    /// # Missteps
    ///
    /// [`Misstep::SpawnWhileCancelling`] in a step's
    /// [`cancel`](super::Step::cancel), since a proc being retired starts
    /// nothing, and [`Misstep::ArenaFull`] if the procs' or the nodes'
    /// arena is full: an id of no proc, and `part` is dropped.
    pub fn spawn(&mut self, part: impl Into<P>) -> ProcId {
        self.spawn_charging(Some(self.me), None, part.into())
    }

    /// Spawns `part` as [`spawn`](Self::spawn) does, with its charges going
    /// to `budget`, this proc's own node or one under it, such as one made
    /// with [`child_budget`](Self::child_budget): the child's
    /// [`charge`](Self::charge) waits while `budget` has no room.
    ///
    /// # Missteps
    ///
    /// As [`spawn`](Self::spawn), and [`Misstep::NodeOutsideTree`] if
    /// `budget` is neither this proc's node nor under it.
    pub fn spawn_in(&mut self, budget: BudgetId, part: impl Into<P>) -> ProcId {
        if !self.in_tree(budget) {
            return ProcId::detached();
        }
        self.spawn_charging(Some(self.me), Some(budget), part.into())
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
    /// # Missteps
    ///
    /// As [`spawn`](Self::spawn).
    pub fn spawn_free(&mut self, part: impl Into<P>) -> ProcId {
        self.spawn_charging(None, None, part.into())
    }

    /// Spawns `part` under `parent`, charging `budget` or else its
    /// parent's node or else the root, unless the step is a cancel or an
    /// arena is full.
    fn spawn_charging(
        &mut self,
        parent: Option<ProcId>,
        budget: Option<BudgetId>,
        part: P,
    ) -> ProcId {
        if self.cancelling {
            self.declared.misstep(Misstep::SpawnWhileCancelling);
            return ProcId::detached();
        }
        if !self.room_in(self.core.procs_full()) {
            return ProcId::detached();
        }
        let id = self.core.add_proc(parent, budget);
        self.spawned.push_back((id, part));
        id
    }

    /// Makes a request of the outside, and returns its id. The request
    /// itself goes in the world's state, under this id, for the world's
    /// owner to find; [`AskId`] says how the answer comes back.
    ///
    /// # Missteps
    ///
    /// [`Misstep::ArenaFull`] if the asks' arena is full: an id of no ask,
    /// which reads as answered.
    pub fn ask(&mut self) -> AskId {
        if !self.room_in(self.core.asks_full()) {
            return AskId::detached();
        }
        self.core.ask(self.me)
    }

    /// How many asks this proc keeps, answered or not: those it has not
    /// read the answer to, forgotten, or let the outside forget.
    pub fn asks(&self) -> usize {
        self.core.asks_of(self.me)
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
            Some(true) => true,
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
        self.core.ask_again(self.me, id)
    }
}

#[cfg(all(verus_keep_ghost, verus_world))]
#[path = "../../verification/verus/world/env.rs"]
mod verus_proofs;
