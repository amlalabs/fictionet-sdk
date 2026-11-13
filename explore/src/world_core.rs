//! The world core, `World<S, P>`, explored one proc's step at a time.
//!
//! The world here has a few small procs on the core primitives: a pinger
//! that sends four packets over a link with room for one, a ponger that
//! reads them with a timeout, a proc that naps, a proc that asks the
//! outside and gives up after a while, and a proc that makes a budget node
//! with room for one of two allocations and spawns two allocators into
//! it, so that the second waits for room with the `charge` step until the
//! first gives its bytes back, a proc that is done while its child
//! still waits to read a link nothing is sent on, and a tree: a root
//! with a branch under it, a twig under the branch and a twig of its own,
//! which ends the branch at 2 ms with [`Env::cancel`] and is done at 3 ms.
//! Every proc ends.
//!
//! The lab is the explorer's: a choice steps the next ready proc
//! ([`World::step_one`]), or, once none is ready, moves the clock to the
//! world's deadline or one or two milliseconds past it
//! ([`World::advance`]), as a late real loop may, or answers an ask still
//! in flight. These properties are checked on every state, through the
//! world's [`View`]:
//!
//! - **StepPost.** Once the ready queue is empty, which is when
//!   `World::step` would return, the deadline is none or later than now.
//! - **NoLostWake.** A proc that waits to read an end is ready once a
//!   packet is queued there, or the link is closed.
//! - **WakeOnce.** A wake that fires is taken out of its proc's slot at
//!   once, and the proc is stepped for it before time moves again.
//! - **NoStale.** No wait at a link end, and no ask, names a proc that
//!   has retired.
//! - **RoomFits.** A proc waiting for room is ready once its bytes fit:
//!   one refused a charge, one refused a send for room, and, by its own
//!   account in the world's state, the proc that allocates second.
//! - **CancelReaches.** A proc that has retired, by ending or by being
//!   ended, has no live proc under it: the tree's procs, as each that
//!   spawned another says in the world's state.
//! - **ChildrenFirst.** A parent ends after its children: of the tree's
//!   procs that are cancelled, each child's cancel comes before its
//!   parent's, by the order they note them in the world's state.
//! - **OuterIsWoken.** While a proc is ready, the deadline is now, so a
//!   loop that waits for the deadline steps it.
//! - **WakesInOrder.** Wakes that come with one advance ready their procs
//!   by wake time, and at one time in the order of the steps that armed
//!   them: a wake armed again counts from then.
//! - **Monotonic.** The world's clock never moves back, not even when a
//!   loop steps it at a time it read before the clock moved on.
//! - **CancelSeen.** A proc of the tree that retires without finishing
//!   was told it was cancelled, as it notes in the world's state.
//! - **EndsClose.** No open end belongs to a proc that has retired.
//!
//! "Ready" is read from the ready queue itself, never from the flag the
//! core keeps of it. NoLostWake also takes the ponger's own account of
//! its wait to read, as RoomFits takes the allocator's.
//!
//! On the graph, **TimeMoves**: with a wake armed, no cycle keeps the
//! clock still, and no state that has procs left has nothing to do.
//!
//! Besides stepping procs and moving time, the lab may answer the ask,
//! read the clock once and step the world at that reading after the
//! clock has moved on, and close either end of the watcher's link once
//! the watcher's child waits at its end.
//!
//! Each [`Variant`] but [`Variant::Holds`] is a control: one wrong proc,
//! a wrong lab, or a core with one rule taken out
//! ([`Variant::Without`]), that must break exactly the property it names.

use std::task::Poll;
use std::time::Duration;

use fictionet::time::{Instant, ms};
use fictionet::world::{
    AskId, Basis, Charge, Charging, Closed, Elapsed, Env, LinkEnd, Mutation, ProcId, Rebase, Recv,
    SendPacket, Sleep, Step, Timeout, View, World, charge, recv, send, sleep, timeout,
};
use fictionet::{PACKET_COST, Packet};
use fictionet_buf::Fork;

use crate::world::Snapshot;
use crate::{Model, StateKey};

/// The world as it holds, or with one wrong part.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Variant {
    /// The world as described: every property must hold.
    Holds,
    /// A proc that returns `Pending` having declared nothing. Once the
    /// rest are done, it is left with nothing to wake it: TimeMoves, as a
    /// deadlock.
    Silent,
    /// A proc that calls `again()` forever and gets nowhere: each step
    /// takes a charge of one byte and gives it back. Time stands still
    /// while it is ready, with the other procs' wakes armed: TimeMoves, as
    /// a cycle. A proc that does nothing at all before `again()` is
    /// stopped sooner, by the world's own debug check of that rule.
    Spins,
    /// [`Variant::Spins`], that also arms a wake 5 ms out on every step:
    /// each wake is armed after more waits than the last, which a key
    /// must not count. TimeMoves, as a cycle.
    ArmsAndSpins,
    /// A proc that calls `again()` forever and spawns a child that ends at
    /// once on every step: each child takes a slot that held more values
    /// before, which a key must not count. TimeMoves, as a cycle.
    SpawnsAndSpins,
    /// Two procs that each hold the only end the other could be sent
    /// a packet through, and both wait to read: TimeMoves, as a deadlock.
    Crossed,
    /// A lab that may move time while procs are ready: WakeOnce.
    HastyLab,
    /// The second allocator, refused, sleeps 3 ms and tries again instead
    /// of waiting for room with the `charge` step: RoomFits.
    Polls,
    /// The root spawns the branch's twig itself, under the root, and says
    /// it is the branch's, as a program that thinks it made a proc under
    /// another does: when the branch is ended, the twig goes on.
    /// CancelReaches.
    Strays,
    /// The branch ends itself at 1 ms: it notes its own end, then ends its
    /// twig, as a program that announces its end before it has ended its
    /// children does. ChildrenFirst.
    EndsFirst,
    /// The world as described, run by a core with one rule taken out: it
    /// must break the property [`CONTROLS`] names for that rule.
    Without(Mutation),
}

/// Each rule the core's [`Mutation`]s take out, with the property the
/// world as described breaks without it, and the deleted model's control
/// that took out the same rule.
pub const CONTROLS: [(Mutation, Property, &str); 11] = [
    (
        Mutation::DeadlineIgnoresReady,
        Property::OuterIsWoken,
        "Executor without_morewake",
    ),
    (
        Mutation::KeepsQueued,
        Property::WakeOnce,
        "Executor without_resetqueued",
    ),
    (
        Mutation::KeepsArming,
        Property::WakesInOrder,
        "LabClock without_freshid",
    ),
    (
        Mutation::MovesBack,
        Property::Monotonic,
        "LabClock without_max",
    ),
    (
        Mutation::DropsCancelled,
        Property::CancelSeen,
        "Region without_cancelfirst",
    ),
    (
        Mutation::EndsLeftOpen,
        Property::EndsClose,
        "Region without_donewake",
    ),
    (
        Mutation::ParentFirst,
        Property::ChildrenFirst,
        "Region without_finishfirst",
    ),
    (
        Mutation::CloseSkipsOwner,
        Property::NoLostWake,
        "Timers without_closenotify",
    ),
    (
        Mutation::FireSkipsReady,
        Property::WakeOnce,
        "Timers without_notify",
    ),
    (
        Mutation::CloseSkipsPeer,
        Property::NoLostWake,
        "Cable dropsilent",
    ),
    (
        Mutation::RecvForgetsWait,
        Property::NoLostWake,
        "Cable norecheck",
    ),
];

/// The world core with one [`Variant`] of the world.
pub struct WorldCore {
    /// Which world, or which control.
    pub variant: Variant,
}

/// What the procs saw, and what the allocator that goes second says it
/// waits for.
#[derive(Debug, Default, PartialEq, Eq, Hash, Fork)]
pub struct Seen {
    /// The bytes the ponger read, in order.
    pub read: Vec<u8>,
    /// The allocator that goes second, once spawned.
    pub wanter: Option<ProcId>,
    /// The bytes it waits to charge, by its own account, while it waits.
    pub wants: Option<usize>,
    /// The tree's root, its branch, the branch's twig and the root's own
    /// twig, as the procs that spawned them say.
    pub tree: [Option<ProcId>; 4],
    /// The tree's procs that were cancelled, in the order their cancels
    /// came: the branch and the two twigs note theirs.
    pub ended: Vec<Role>,
    /// Whether the ponger, by its own account, waits to read its end.
    pub pong_waits: bool,
}

/// A proc of the tree, by where it is in it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Fork)]
pub enum Role {
    /// The tree's root.
    Root,
    /// The branch under the root.
    Branch,
    /// The twig under the branch.
    BranchTwig,
    /// The root's own twig.
    RootTwig,
}

impl Role {
    /// Its place in [`Seen::tree`].
    fn at(self) -> usize {
        self as usize
    }

    /// Its parent.
    fn parent(self) -> Option<Role> {
        match self {
            Role::Root => None,
            Role::Branch | Role::RootTwig => Some(Role::Root),
            Role::BranchTwig => Some(Role::Branch),
        }
    }
}

/// The room in the allocators' node.
const ROOM: usize = 10;

/// What each allocator takes: only one fits at a time.
const TAKES: usize = 8;

/// The procs of the world.
#[derive(Debug, PartialEq, Eq, Hash, Fork)]
pub enum Part {
    /// Sends 0, naps 1 ms, sends 1 and 2, naps 1 ms, and sends 3.
    Ping(Ping),
    /// Reads until nothing comes for 2 ms, or the link closes.
    Pong(Pong),
    /// Naps 1 ms, `left` times.
    Naps {
        /// Naps still to take.
        left: u8,
        /// The nap under way.
        nap: Sleep,
    },
    /// Makes the allocators' node and spawns two allocators into it, then
    /// waits until they are surely done.
    Budgeter(Budgeter),
    /// Charges, holds what it took, and gives it back.
    Allocator(Allocator),
    /// The control for RoomFits.
    Poller(Poller),
    /// Asks the outside, and waits for the answer or 3 ms.
    Asker {
        /// Its ask, once made.
        ask: Option<AskId>,
        /// When it gives up.
        gives_up: Timeout<Never>,
    },
    /// The control that declares nothing.
    Silent,
    /// The control that spins.
    Spins,
    /// The control that spins and arms a wake 5 ms out on every step.
    ArmsAndSpins,
    /// The control that spins and spawns a child that ends at once on
    /// every step.
    SpawnsAndSpins,
    /// Ends at its first step: the child [`Part::SpawnsAndSpins`] spawns.
    Ends,
    /// Reads one packet: two of these are the crossed control, and one is
    /// the watcher's child.
    Reads(Recv),
    /// Hands `end` to a child that reads it, and is done at 3 ms, which
    /// cancels the child while it waits there: nothing is sent to it.
    Watcher {
        /// The end, until it is handed on.
        end: Option<LinkEnd>,
        /// When it is done.
        until: Sleep,
    },
    /// The tree's root.
    Root(Root),
    /// The tree's branch: spawns its twig, and waits 10 ms.
    Branch {
        /// Whether it has spawned its twig.
        grown: bool,
        /// How long it waits: 10 ms, or 1 ms for [`Variant::EndsFirst`].
        until: Sleep,
        /// Whether it ends itself when its wait is over.
        ends_first: bool,
    },
    /// A twig of the tree: waits 10 ms.
    Twig {
        /// Which twig.
        role: Role,
        /// Its wait.
        until: Sleep,
    },
}

/// Spawns the branch and its own twig, ends the branch at 2 ms, and is
/// done at 3 ms, which cancels its twig.
#[derive(Debug, PartialEq, Eq, Hash, Fork)]
pub struct Root {
    /// The branch, once spawned.
    branch: Option<ProcId>,
    /// Whether it has ended the branch.
    pruned: bool,
    /// Its wait for the next of 2 ms and 3 ms.
    until: Sleep,
    /// Whether it spawns the branch's twig itself.
    strays: bool,
    /// Whether the branch ends itself, at 1 ms.
    ends_first: bool,
}

impl Step<Seen, Part> for Root {
    type Output = ();

    fn step(&mut self, env: &mut Env<'_, Seen, Part>) -> Poll<()> {
        if self.branch.is_none() {
            let branch = env.spawn(Part::Branch {
                grown: self.strays,
                until: sleep(ms(if self.ends_first { 1 } else { 10 })),
                ends_first: self.ends_first,
            });
            self.branch = Some(branch);
            env.state().tree[Role::Branch.at()] = Some(branch);
            let twig = env.spawn(Part::Twig {
                role: Role::RootTwig,
                until: sleep(ms(10)),
            });
            env.state().tree[Role::RootTwig.at()] = Some(twig);
            if self.strays {
                // Under the root, though the root says it is the branch's.
                let twig = env.spawn(Part::Twig {
                    role: Role::BranchTwig,
                    until: sleep(ms(10)),
                });
                env.state().tree[Role::BranchTwig.at()] = Some(twig);
            }
        }
        loop {
            if self.until.step(env).is_pending() {
                return Poll::Pending;
            }
            if self.pruned {
                return Poll::Ready(());
            }
            self.pruned = true;
            env.cancel(self.branch.expect("spawned above"));
            self.until = sleep(ms(1));
        }
    }
}

impl Step<Seen, Part> for Part {
    type Output = ();

    fn step(&mut self, env: &mut Env<'_, Seen, Part>) -> Poll<()> {
        match self {
            Part::Ping(ping) => ping.step(env),
            Part::Pong(pong) => pong.step(env),
            Part::Naps { left, nap } => loop {
                if nap.step(env).is_pending() {
                    return Poll::Pending;
                }
                if *left == 0 {
                    return Poll::Ready(());
                }
                *left -= 1;
                *nap = sleep(ms(1));
            },
            Part::Budgeter(budgeter) => budgeter.step(env),
            Part::Allocator(allocator) => allocator.step(env),
            Part::Poller(poller) => poller.step(env),
            Part::Asker { ask, gives_up } => {
                let id = *ask.get_or_insert_with(|| env.ask());
                if env.answered(id) || gives_up.step(env).is_ready() {
                    return Poll::Ready(());
                }
                Poll::Pending
            }
            Part::Silent => Poll::Pending,
            Part::Spins => {
                let charge = env.charge(1).expect("a proc's own node has no limit");
                env.release(charge);
                env.again();
                Poll::Pending
            }
            Part::ArmsAndSpins => {
                let charge = env.charge(1).expect("a proc's own node has no limit");
                env.release(charge);
                env.wake_at(env.now() + ms(5))
                    .expect("a time later than now");
                env.again();
                Poll::Pending
            }
            Part::SpawnsAndSpins => {
                env.spawn(Part::Ends);
                env.again();
                Poll::Pending
            }
            Part::Ends => Poll::Ready(()),
            Part::Reads(reading) => reading.step(env).map(drop),
            Part::Watcher { end, until } => {
                if let Some(end) = end.take() {
                    let child = env.spawn(Part::Reads(recv(end)));
                    env.give(end, child);
                }
                until.step(env)
            }
            Part::Root(root) => root.step(env),
            Part::Branch {
                grown,
                until,
                ends_first,
            } => {
                if !*grown {
                    *grown = true;
                    let twig = env.spawn(Part::Twig {
                        role: Role::BranchTwig,
                        until: sleep(ms(10)),
                    });
                    env.state().tree[Role::BranchTwig.at()] = Some(twig);
                }
                if until.step(env).is_pending() {
                    return Poll::Pending;
                }
                if *ends_first {
                    env.state().ended.push(Role::Branch);
                    if let Some(twig) = env.state().tree[Role::BranchTwig.at()] {
                        env.cancel(twig);
                    }
                }
                Poll::Ready(())
            }
            Part::Twig { until, .. } => until.step(env),
        }
    }

    fn cancel(self, env: &mut Env<'_, Seen, Part>) {
        match self {
            Part::Allocator(allocator) => allocator.cancel(env),
            Part::Poller(poller) => poller.cancel(env),
            Part::Branch { .. } => env.state().ended.push(Role::Branch),
            Part::Twig { role, .. } => env.state().ended.push(role),
            Part::Root(_) => {}
            Part::Ping(_)
            | Part::Pong(_)
            | Part::Naps { .. }
            | Part::Budgeter(_)
            | Part::Asker { .. }
            | Part::Silent
            | Part::Spins
            | Part::ArmsAndSpins
            | Part::SpawnsAndSpins
            | Part::Ends
            | Part::Reads(_)
            | Part::Watcher { .. } => {}
        }
    }
}

/// The times the procs hold are the times their sleeps wait for, and
/// their ids are their link ends, charges and asks.
impl Rebase for Part {
    fn rebase(&mut self, basis: &mut Basis) {
        match self {
            Part::Ping(ping) => {
                ping.end.rebase(basis);
                match &mut ping.now {
                    Pinging::Sending(sending) => sending.rebase(basis),
                    Pinging::Napping(nap) => nap.rebase(basis),
                }
            }
            Part::Pong(pong) => {
                pong.end.rebase(basis);
                pong.reading.rebase(basis);
            }
            Part::Naps { nap, .. } => nap.rebase(basis),
            Part::Budgeter(budgeter) => budgeter.until.rebase(basis),
            Part::Allocator(allocator) => match &mut allocator.now {
                Allocating::Charging(_) => {}
                Allocating::Holding(charge, nap) => {
                    charge.rebase(basis);
                    nap.rebase(basis);
                }
                Allocating::Lingering(nap) => nap.rebase(basis),
            },
            Part::Poller(poller) => match poller {
                Poller::Trying | Poller::Done => {}
                Poller::Napping(nap) => nap.rebase(basis),
                Poller::Holding(charge, nap) => {
                    charge.rebase(basis);
                    nap.rebase(basis);
                }
            },
            Part::Asker { ask, gives_up } => {
                ask.rebase(basis);
                gives_up.rebase(basis);
            }
            Part::Watcher { end, until } => {
                end.rebase(basis);
                until.rebase(basis);
            }
            Part::Reads(reading) => reading.rebase(basis),
            Part::Root(root) => {
                root.branch.rebase(basis);
                root.until.rebase(basis);
            }
            Part::Branch { until, .. } | Part::Twig { until, .. } => until.rebase(basis),
            Part::Silent | Part::Spins | Part::ArmsAndSpins | Part::SpawnsAndSpins | Part::Ends => {
            }
        }
    }
}

/// What the procs saw names the allocator that goes second, and the
/// tree's procs.
impl Rebase for Seen {
    fn rebase(&mut self, basis: &mut Basis) {
        self.wanter.rebase(basis);
        self.tree.rebase(basis);
    }
}

/// A step that is never done: with [`timeout`], a plain wait of a
/// duration that can be cancelled.
#[derive(Debug, PartialEq, Eq, Hash, Fork)]
pub struct Never;

impl<S, P> Step<S, P> for Never {
    type Output = ();

    fn step(&mut self, _: &mut Env<'_, S, P>) -> Poll<()> {
        Poll::Pending
    }
}

impl Rebase for Never {
    fn rebase(&mut self, _: &mut Basis) {}
}

/// Sends 0, naps 1 ms, sends 1 and 2, naps 1 ms, and sends 3, each
/// waiting for room.
#[derive(Debug, PartialEq, Eq, Hash, Fork)]
pub struct Ping {
    end: LinkEnd,
    sent: u8,
    now: Pinging,
}

#[derive(Debug, PartialEq, Eq, Hash, Fork)]
enum Pinging {
    Sending(SendPacket),
    Napping(Sleep),
}

impl Ping {
    fn new(end: LinkEnd) -> Ping {
        Ping {
            end,
            sent: 0,
            now: Pinging::Sending(send(end, Packet::new([0]))),
        }
    }
}

impl Step<Seen, Part> for Ping {
    type Output = ();

    fn step(&mut self, env: &mut Env<'_, Seen, Part>) -> Poll<()> {
        loop {
            match &mut self.now {
                Pinging::Sending(sending) => {
                    if sending.step(env).is_pending() {
                        return Poll::Pending;
                    }
                    self.sent += 1;
                    self.now = match self.sent {
                        1 | 3 => Pinging::Napping(sleep(ms(1))),
                        4 => return Poll::Ready(()),
                        _ => Pinging::Sending(send(self.end, Packet::new([self.sent]))),
                    };
                }
                Pinging::Napping(nap) => {
                    if nap.step(env).is_pending() {
                        return Poll::Pending;
                    }
                    self.now = Pinging::Sending(send(self.end, Packet::new([self.sent])));
                }
            }
        }
    }
}

/// Reads its end until nothing comes for 2 ms or the link closes, and
/// notes each byte.
#[derive(Debug, PartialEq, Eq, Hash, Fork)]
pub struct Pong {
    end: LinkEnd,
    reading: Timeout<Recv>,
}

/// How long the ponger waits for each packet.
const PATIENCE: Duration = Duration::from_millis(2);

impl Step<Seen, Part> for Pong {
    type Output = ();

    fn step(&mut self, env: &mut Env<'_, Seen, Part>) -> Poll<()> {
        loop {
            match self.reading.step(env) {
                Poll::Pending => {
                    env.state().pong_waits = true;
                    return Poll::Pending;
                }
                Poll::Ready(Ok(Ok(packet))) => {
                    env.state().read.push(packet[0]);
                    self.reading = timeout(PATIENCE, recv(self.end));
                }
                Poll::Ready(Ok(Err(Closed)) | Err(Elapsed)) => {
                    env.state().pong_waits = false;
                    return Poll::Ready(());
                }
            }
        }
    }
}

/// Makes a node with room for one allocation and spawns two allocators
/// into it, the second of the kind `second` names, then waits 8 ms, by
/// which time both are done.
#[derive(Debug, PartialEq, Eq, Hash, Fork)]
pub struct Budgeter {
    /// The second allocator, until they are spawned.
    second: Option<Second>,
    until: Sleep,
}

/// Which allocator goes second.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Fork)]
pub enum Second {
    /// An [`Allocator`] that waits for room with the `charge` step.
    Charges,
    /// A [`Poller`].
    Polls,
}

impl Step<Seen, Part> for Budgeter {
    type Output = ();

    fn step(&mut self, env: &mut Env<'_, Seen, Part>) -> Poll<()> {
        if let Some(second) = self.second.take() {
            let node = env.child_budget(ROOM);
            env.spawn_in(node, Part::Allocator(Allocator::new(false)));
            let id = env.spawn_in(
                node,
                match second {
                    Second::Charges => Part::Allocator(Allocator::new(true)),
                    Second::Polls => Part::Poller(Poller::Trying),
                },
            );
            env.state().wanter = Some(id);
        }
        self.until.step(env)
    }
}

/// Charges `TAKES` bytes with the `charge` step, holds them 2 ms, gives
/// them back, and goes on 1 ms more before it ends, so that what readies
/// a proc waiting for that room is the release and not the end of the
/// proc that gave it back. One that says so notes in the world's state
/// what it waits for while it waits.
#[derive(Debug, PartialEq, Eq, Hash, Fork)]
pub struct Allocator {
    says: bool,
    now: Allocating,
}

#[derive(Debug, PartialEq, Eq, Hash, Fork)]
enum Allocating {
    Charging(Charging),
    Holding(Charge, Sleep),
    Lingering(Sleep),
}

impl Allocator {
    fn new(says: bool) -> Allocator {
        Allocator {
            says,
            now: Allocating::Charging(charge(TAKES)),
        }
    }
}

impl Step<Seen, Part> for Allocator {
    type Output = ();

    fn step(&mut self, env: &mut Env<'_, Seen, Part>) -> Poll<()> {
        loop {
            match &mut self.now {
                Allocating::Charging(charging) => {
                    let Poll::Ready(charge) = charging.step(env) else {
                        if self.says {
                            env.state().wants = Some(TAKES);
                        }
                        return Poll::Pending;
                    };
                    if self.says {
                        env.state().wants = None;
                    }
                    self.now = Allocating::Holding(charge, sleep(ms(2)));
                }
                Allocating::Holding(_, hold) => {
                    if hold.step(env).is_pending() {
                        return Poll::Pending;
                    }
                    let lingering = Allocating::Lingering(sleep(ms(1)));
                    if let Allocating::Holding(charge, _) =
                        std::mem::replace(&mut self.now, lingering)
                    {
                        env.release(charge);
                    }
                }
                Allocating::Lingering(linger) => return linger.step(env),
            }
        }
    }

    fn cancel(self, env: &mut Env<'_, Seen, Part>) {
        if let Allocating::Holding(charge, _) = self.now {
            env.release(charge);
        }
    }
}

/// The RoomFits control: an allocator that, refused, sleeps 3 ms and
/// tries again, instead of waiting for room. It says what it waits for,
/// as the allocator in its place does.
#[derive(Debug, PartialEq, Eq, Hash, Fork)]
pub enum Poller {
    /// Tries to charge at its next step.
    Trying,
    /// Refused; tries again when the nap ends.
    Napping(Sleep),
    /// Holds what it took until the nap ends.
    Holding(Charge, Sleep),
    /// Gave it back.
    Done,
}

impl Step<Seen, Part> for Poller {
    type Output = ();

    fn step(&mut self, env: &mut Env<'_, Seen, Part>) -> Poll<()> {
        loop {
            match self {
                Poller::Trying => match env.charge(TAKES) {
                    Some(charge) => {
                        env.state().wants = None;
                        *self = Poller::Holding(charge, sleep(ms(2)));
                    }
                    None => {
                        env.state().wants = Some(TAKES);
                        *self = Poller::Napping(sleep(ms(3)));
                    }
                },
                Poller::Napping(nap) => {
                    if nap.step(env).is_pending() {
                        return Poll::Pending;
                    }
                    *self = Poller::Trying;
                }
                Poller::Holding(_, hold) => {
                    if hold.step(env).is_pending() {
                        return Poll::Pending;
                    }
                    if let Poller::Holding(charge, _) = std::mem::replace(self, Poller::Done) {
                        env.release(charge);
                    }
                    return Poll::Ready(());
                }
                Poller::Done => return Poll::Ready(()),
            }
        }
    }

    fn cancel(self, env: &mut Env<'_, Seen, Part>) {
        if let Poller::Holding(charge, _) = self {
            env.release(charge);
        }
    }
}

/// What the environment does next.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Choice {
    /// Steps the proc at the front of the ready queue.
    Next,
    /// Moves the clock to this time, firing the wakes that are due.
    Advance(Instant),
    /// Answers this ask.
    Answer(AskId),
    /// Reads the world's clock, as a loop does before a turn, once in a
    /// run.
    Read,
    /// Steps the world at the time read before, which the clock has
    /// passed since: the turn of a loop whose reading went stale.
    Late(Instant),
    /// The outside closes an end of the watcher's link: the end the
    /// watcher's child waits at, or the other, which the outside holds.
    HangUp(LinkEnd),
}

/// The one clock reading the lab may take and use late.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Reading {
    /// Not taken yet.
    Unread,
    /// Taken at this time, not used yet.
    Read(Instant),
    /// Used.
    Used,
}

impl Rebase for Reading {
    fn rebase(&mut self, basis: &mut Basis) {
        if let Reading::Read(at) = self {
            at.rebase(basis);
        }
    }
}

/// Which property a state breaks, and where.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Broken {
    /// The ready queue is empty, and the deadline is not later than now.
    StepPost {
        /// The world's time.
        now: Instant,
        /// Its deadline.
        deadline: Instant,
    },
    /// A proc waits to read an end that has a packet, or whose link has
    /// closed, and is not ready.
    NoLostWake {
        /// The proc.
        reader: ProcId,
    },
    /// A wake that fired is still in its proc's slot.
    WakeKept {
        /// The proc.
        proc: ProcId,
        /// The wake's time.
        wake: Instant,
    },
    /// Time moved while a wake that fired was not yet delivered.
    WakeNotDelivered {
        /// The proc.
        proc: ProcId,
        /// The wake's time.
        wake: Instant,
        /// The time the clock moved to.
        moved_to: Instant,
    },
    /// A wait, or an ask, names a proc that has retired.
    NoStale {
        /// The retired proc, if the wait names one.
        by: Option<ProcId>,
    },
    /// A proc waits for room that it has, and is not ready.
    RoomFits {
        /// The proc.
        waiter: ProcId,
        /// The bytes it waits for.
        need: usize,
    },
    /// A proc of the tree has retired while a proc under it lives.
    CancelReaches {
        /// The proc that retired.
        parent: Role,
        /// The proc under it that lives.
        child: Role,
    },
    /// A proc of the tree was cancelled before its child.
    ChildrenFirst {
        /// The parent, cancelled first.
        parent: Role,
        /// Its child, cancelled after.
        child: Role,
    },
    /// A proc is ready, and the deadline is not now: a loop that waits for
    /// the deadline leaves it waiting.
    OuterIsWoken {
        /// The proc.
        ready: ProcId,
        /// The deadline.
        deadline: Option<Instant>,
    },
    /// Two wakes due at one time readied their procs against the order
    /// they were armed in.
    WakesInOrder {
        /// The proc whose wake was armed first, readied second.
        armed_first: ProcId,
        /// The proc readied first.
        readied_first: ProcId,
    },
    /// The world's clock moved back.
    Monotonic {
        /// The time before.
        from: Instant,
        /// The time after.
        to: Instant,
    },
    /// A proc of the tree retired without finishing and without being
    /// told it was cancelled.
    CancelSeen {
        /// The proc.
        role: Role,
    },
    /// An end is open whose owner has retired.
    EndsClose {
        /// The retired owner.
        owner: ProcId,
    },
}

/// The properties a state may break.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Property {
    /// See the module.
    StepPost,
    /// See the module.
    NoLostWake,
    /// See the module.
    WakeOnce,
    /// See the module.
    NoStale,
    /// See the module.
    RoomFits,
    /// See the module.
    CancelReaches,
    /// See the module.
    ChildrenFirst,
    /// See the module.
    OuterIsWoken,
    /// See the module.
    WakesInOrder,
    /// See the module.
    Monotonic,
    /// See the module.
    CancelSeen,
    /// See the module.
    EndsClose,
}

impl Broken {
    /// The property it breaks.
    pub fn property(&self) -> Property {
        match self {
            Broken::StepPost { .. } => Property::StepPost,
            Broken::NoLostWake { .. } => Property::NoLostWake,
            Broken::WakeKept { .. } | Broken::WakeNotDelivered { .. } => Property::WakeOnce,
            Broken::NoStale { .. } => Property::NoStale,
            Broken::RoomFits { .. } => Property::RoomFits,
            Broken::CancelReaches { .. } => Property::CancelReaches,
            Broken::ChildrenFirst { .. } => Property::ChildrenFirst,
            Broken::OuterIsWoken { .. } => Property::OuterIsWoken,
            Broken::WakesInOrder { .. } => Property::WakesInOrder,
            Broken::Monotonic { .. } => Property::Monotonic,
            Broken::CancelSeen { .. } => Property::CancelSeen,
            Broken::EndsClose { .. } => Property::EndsClose,
        }
    }
}

/// The world between two of the explorer's choices.
pub struct Lab {
    world: World<Seen, Part>,
    /// The wakes the last advance fired that have not been delivered: the
    /// proc, and the wake's time.
    fired: Vec<(ProcId, Instant)>,
    /// The procs with a wake armed, in the order of the steps that armed
    /// them: a step that arms a wake arms it anew.
    armed: Vec<ProcId>,
    /// The lab's one clock reading.
    reading: Reading,
    /// The watcher's end. The outside holds the other end of its link,
    /// and may close either.
    watched: LinkEnd,
    /// The ponger's end.
    pong: LinkEnd,
    /// What the last choice was seen to break, which the check reports.
    broken: Option<Broken>,
}

impl Lab {
    /// The world.
    pub fn world(&self) -> &World<Seen, Part> {
        &self.world
    }
}

/// What a state of the lab means: the world, and what the lab tracks of
/// it, read by one [`Basis`]: every time relative to the world's clock,
/// and every id relative to the values it names, so that two states that
/// differ only in when they are, or in how they came about, have one key. A state whose
/// last choice broke a property is kept apart from one that did not; what
/// it broke is read from the state itself.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Key {
    world: Snapshot<Seen, Part>,
    fired: Vec<(ProcId, Instant)>,
    armed: Vec<ProcId>,
    reading: Reading,
    broken: bool,
}

impl StateKey for Lab {
    type Key = Key;
    type Clock = Instant;

    fn key(&self) -> Key {
        let (world, (fired, armed, reading)) = Snapshot::with(
            &self.world,
            (self.fired.clone(), self.armed.clone(), self.reading),
        );
        Key {
            world,
            fired,
            armed,
            reading,
            broken: self.broken.is_some(),
        }
    }

    fn clock(&self) -> Instant {
        self.world.now()
    }
}

/// The cost a link counts for one packet of one byte.
fn one_packet() -> usize {
    Packet::new([0]).chunk().capacity() + PACKET_COST
}

/// Spawns `part` with no parent and hands it `end`.
fn spawn_with(world: &mut World<Seen, Part>, end: LinkEnd, part: Part) {
    let id = world.spawn(None, part);
    world.give(end, id);
}

/// The proc `id`, if it has not retired.
fn proc(view: &View<'_>, id: ProcId) -> Option<fictionet::world::ProcView> {
    view.procs().find(|proc| proc.id == id)
}

/// Whether `id` is in the ready queue: read from the queue itself, not
/// from the flag the core keeps of it.
fn queued(view: &View<'_>, id: ProcId) -> bool {
    view.ready().any(|ready| ready == id)
}

/// After an advance, with `before` the procs that were ready before it:
/// notes it if two procs the advance readied came in the wrong order,
/// which is by wake time and then by the order their wakes were armed in,
/// and takes the wakes that fired out of that order.
fn note_order(lab: &mut Lab, before: &[ProcId]) {
    let rank = |id: ProcId| {
        let wake = lab.fired.iter().find(|&&(proc, _)| proc == id);
        let armed = lab.armed.iter().position(|&proc| proc == id);
        (wake.map(|&(_, wake)| wake), armed)
    };
    let readied: Vec<ProcId> = lab
        .world
        .view()
        .ready()
        .filter(|id| !before.contains(id))
        .collect();
    let wrong = readied
        .windows(2)
        .find(|pair| rank(pair[1]) < rank(pair[0]))
        .map(|pair| Broken::WakesInOrder {
            armed_first: pair[1],
            readied_first: pair[0],
        });
    if let Some(wrong) = wrong {
        lab.broken.get_or_insert(wrong);
    }
    let fired = &lab.fired;
    lab.armed
        .retain(|&proc| !fired.iter().any(|&(id, _)| id == proc));
}

impl Model for WorldCore {
    type State = Lab;
    type Choice = Choice;
    type Violation = Broken;

    fn start(&self) -> Lab {
        let mut world = World::new(Seen::default());
        if let Variant::Without(mutation) = self.variant {
            world.set_mutation(mutation);
        }
        let (ping, pong) = world.link(Some(one_packet()));
        spawn_with(&mut world, ping, Part::Ping(Ping::new(ping)));
        spawn_with(
            &mut world,
            pong,
            Part::Pong(Pong {
                end: pong,
                reading: timeout(PATIENCE, recv(pong)),
            }),
        );
        world.spawn(
            None,
            Part::Naps {
                left: 1,
                nap: sleep(ms(1)),
            },
        );
        let second = match self.variant {
            Variant::Polls => Second::Polls,
            _ => Second::Charges,
        };
        world.spawn(
            None,
            Part::Budgeter(Budgeter {
                second: Some(second),
                until: sleep(ms(8)),
            }),
        );
        world.spawn(
            None,
            Part::Asker {
                ask: None,
                gives_up: timeout(ms(3), Never),
            },
        );
        let (watched, _held_outside) = world.link(None);
        spawn_with(
            &mut world,
            watched,
            Part::Watcher {
                end: Some(watched),
                until: sleep(ms(3)),
            },
        );
        match self.variant {
            Variant::Silent => {
                world.spawn(None, Part::Silent);
            }
            Variant::Spins => {
                world.spawn(None, Part::Spins);
            }
            Variant::ArmsAndSpins => {
                world.spawn(None, Part::ArmsAndSpins);
            }
            Variant::SpawnsAndSpins => {
                world.spawn(None, Part::SpawnsAndSpins);
            }
            Variant::Crossed => {
                let (one, other) = world.link(None);
                spawn_with(&mut world, one, Part::Reads(recv(one)));
                spawn_with(&mut world, other, Part::Reads(recv(other)));
            }
            Variant::Holds
            | Variant::HastyLab
            | Variant::Polls
            | Variant::Strays
            | Variant::EndsFirst
            | Variant::Without(_) => {}
        }
        let root = world.spawn(
            None,
            Part::Root(Root {
                branch: None,
                pruned: false,
                until: sleep(ms(2)),
                strays: self.variant == Variant::Strays,
                ends_first: self.variant == Variant::EndsFirst,
            }),
        );
        world.state_mut().tree[Role::Root.at()] = Some(root);
        Lab {
            world,
            fired: Vec::new(),
            armed: Vec::new(),
            reading: Reading::Unread,
            watched,
            pong,
            broken: None,
        }
    }

    fn choices(&self, lab: &Lab, out: &mut Vec<Choice>) {
        let view = lab.world.view();
        if view.ready().next().is_some() {
            out.push(Choice::Next);
            if self.variant == Variant::HastyLab
                && let Some(at) = view.procs().filter_map(|proc| proc.wake).min()
            {
                out.push(Choice::Advance(at));
            }
            return;
        }
        let deadline = lab.world.deadline();
        if let Some(at) = deadline {
            out.push(Choice::Advance(at));
            out.push(Choice::Advance(at + ms(1)));
            out.push(Choice::Advance(at + ms(2)));
        }
        out.extend(
            view.asks()
                .filter(|ask| !ask.answered)
                .map(|ask| Choice::Answer(ask.id)),
        );
        match lab.reading {
            Reading::Unread if deadline.is_some() => out.push(Choice::Read),
            Reading::Read(at) if at < lab.world.now() => out.push(Choice::Late(at)),
            Reading::Unread | Reading::Read(_) | Reading::Used => {}
        }
        // Once the watcher's child waits at its end with nothing to wake
        // it but a packet or the close, the outside may close either end:
        // the child's own, or the one the outside holds.
        let waiting = view.links().any(|link| {
            link.ends
                .iter()
                .any(|end| end.end == Some(lab.watched) && end.open && end.recv_wait)
        });
        if waiting {
            out.push(Choice::HangUp(lab.watched));
            out.push(Choice::HangUp(lab.watched.other()));
        }
    }

    fn apply(&self, lab: &mut Lab, choice: Choice) {
        match choice {
            Choice::Next => {
                if let Some(id) = lab.world.step_one() {
                    lab.fired.retain(|&(proc, _)| proc != id);
                    // Its step took out the wake it had, and armed any it
                    // has now.
                    lab.armed.retain(|&proc| proc != id);
                    if proc(&lab.world.view(), id).is_some_and(|proc| proc.wake.is_some()) {
                        lab.armed.push(id);
                    }
                }
                // A proc cancelled before it was stepped for its wake has
                // retired with it.
                let view = lab.world.view();
                lab.fired.retain(|&(proc, _)| view.is_live(proc));
                lab.armed.retain(|&proc| view.is_live(proc));
            }
            Choice::Advance(at) => {
                if let Some(&(proc, wake)) = lab.fired.first() {
                    lab.broken.get_or_insert(Broken::WakeNotDelivered {
                        proc,
                        wake,
                        moved_to: at,
                    });
                }
                let view = lab.world.view();
                lab.fired = view
                    .procs()
                    .filter_map(|proc| Some((proc.id, proc.wake.filter(|&wake| wake <= at)?)))
                    .collect();
                let before: Vec<ProcId> = view.ready().collect();
                lab.world
                    .advance(at)
                    .expect("the lab's clock never moves back");
                note_order(lab, &before);
            }
            Choice::Answer(id) => lab.world.answer(id),
            Choice::Read => lab.reading = Reading::Read(lab.world.now()),
            Choice::Late(at) => {
                lab.reading = Reading::Used;
                let from = lab.world.now();
                // A world refuses a time earlier than its last step's.
                if lab.world.advance(at).is_ok() && lab.world.now() < from {
                    lab.broken.get_or_insert(Broken::Monotonic {
                        from,
                        to: lab.world.now(),
                    });
                }
            }
            Choice::HangUp(end) => lab.world.close(end),
        }
    }

    fn check(&self, lab: &Lab) -> Result<(), Broken> {
        if let Some(broken) = lab.broken {
            return Err(broken);
        }
        let view = lab.world.view();
        let now = lab.world.now();
        if view.ready().next().is_none()
            && let Some(deadline) = lab.world.deadline().filter(|&at| at <= now)
        {
            return Err(Broken::StepPost { now, deadline });
        }
        if let Some(ready) = view.ready().find(|&id| view.is_live(id))
            && lab.world.deadline() != Some(now)
        {
            return Err(Broken::OuterIsWoken {
                ready,
                deadline: lab.world.deadline(),
            });
        }
        for &(id, wake) in &lab.fired {
            if proc(&view, id).is_some_and(|proc| proc.wake.is_some()) {
                return Err(Broken::WakeKept { proc: id, wake });
            }
        }
        for link in view.links() {
            for (side, end) in link.ends.iter().enumerate() {
                let other = &link.ends[1 - side];
                if (end.recv_wait || end.send_wait.is_some())
                    && !end.owner.is_some_and(|owner| view.is_live(owner))
                {
                    return Err(Broken::NoStale { by: end.owner });
                }
                let Some(owner) = end.owner else { continue };
                if end.open && !view.is_live(owner) {
                    return Err(Broken::EndsClose { owner });
                }
                let has_news = end.queued > 0 || !end.open || !other.open;
                // The core's account of the wait, or for the ponger, its
                // own.
                let waits =
                    end.recv_wait || (end.end == Some(lab.pong) && lab.world.state().pong_waits);
                if waits && has_news && !queued(&view, owner) {
                    return Err(Broken::NoLostWake { reader: owner });
                }
                if let (Some(need), Some(from)) = (end.send_wait, end.end)
                    && view.fits(from, need)
                    && !queued(&view, owner)
                {
                    return Err(Broken::RoomFits {
                        waiter: owner,
                        need,
                    });
                }
            }
        }
        if let Some(ask) = view.asks().find(|ask| !view.is_live(ask.by)) {
            return Err(Broken::NoStale { by: Some(ask.by) });
        }
        for proc in view.procs() {
            if let Some(need) = proc.room
                && view.room(proc.budget) >= need
                && !queued(&view, proc.id)
            {
                return Err(Broken::RoomFits {
                    waiter: proc.id,
                    need,
                });
            }
        }
        let seen = lab.world.state();
        if let (Some(id), Some(need)) = (seen.wanter, seen.wants)
            && let Some(waiter) = proc(&view, id)
            && view.room(waiter.budget) >= need
            && !queued(&view, id)
        {
            return Err(Broken::RoomFits { waiter: id, need });
        }
        for role in [Role::Branch, Role::BranchTwig, Role::RootTwig] {
            if let Some(id) = seen.tree[role.at()]
                && !view.is_live(id)
                && !seen.ended.contains(&role)
            {
                return Err(Broken::CancelSeen { role });
            }
        }
        for child in [Role::Branch, Role::BranchTwig, Role::RootTwig] {
            let parent = child.parent().expect("only the root has no parent");
            if let (Some(above), Some(under)) = (seen.tree[parent.at()], seen.tree[child.at()])
                && !view.is_live(above)
                && view.is_live(under)
            {
                return Err(Broken::CancelReaches { parent, child });
            }
        }
        for (at, &child) in seen.ended.iter().enumerate() {
            if let Some(parent) = child.parent()
                && seen.ended[..at].contains(&parent)
            {
                return Err(Broken::ChildrenFirst { parent, child });
            }
        }
        Ok(())
    }

    /// Every proc of every variant ends, but for the controls' own: a
    /// state with procs left that has nothing to do is a deadlock.
    fn settled(&self, lab: &Lab) -> bool {
        lab.world.live() == 0
    }
}

#[cfg(test)]
mod tests;
