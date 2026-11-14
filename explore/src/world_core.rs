//! The world core, `World<S, P>`, explored one proc's step at a time, with
//! every step of every proc a free choice among the core's primitives.
//!
//! The world starts with [`Bound::procs`] free procs ([`Free`]), the first
//! two holding the two ends of a link with room for one packet. At each
//! step of a free proc the explorer chooses what it does ([`Action`]):
//! sleep 1 or 2 ms, read or send on the link or close its end, charge 1
//! or 8 bytes or give the charge back, spawn a child (into a node of 10
//! bytes its children share, or into its own), read or close the inbox
//! its children post to, post to its parent's inbox, ask the outside or
//! look for the answer, or end, which cancels its children. A step that
//! made progress goes again; one that waits does so with a wake 2 ms
//! out, so that no free proc waits for good. All free procs together take at most
//! [`Bound::steps`] steps, after which ending is all they may do, and
//! spawn at most [`Bound::spawns`] children: every path ends.
//!
//! The lab is the explorer's too: a choice steps the proc at the front of
//! the ready queue ([`World::step_one`]) with the action chosen for it,
//! or, once none is ready, moves the clock to the world's deadline or one
//! or two milliseconds past it ([`World::advance`]), as a late real loop
//! may, or answers an ask in flight, at any turn. These properties are
//! checked on every state, through the world's [`View`]:
//!
//! - **StepPost.** Once the ready queue is empty, which is when
//!   `World::step` would return, the deadline is none or later than now.
//! - **NoLostWake.** A proc that waits to read an end is ready once a
//!   packet is queued there, or the link is closed; and the oldest proc
//!   that waits to post to an inbox is ready once its packet fits there,
//!   or the inbox has closed (PostLost).
//! - **WakeOnce.** A wake that fires is taken out of its proc's slot at
//!   once, and the proc is stepped for it before time moves again.
//! - **NoStale.** No wait at a link end, to post or for room, and no ask,
//!   names a proc that has retired.
//! - **RoomFits.** A proc waiting for room, for a charge or for a packet
//!   its link's paying node had no room for, is ready once the core says
//!   its bytes fit beside those of the older readied waits ahead of it
//!   ([`View::rooms`]), by the core's own rule with its reservations; one
//!   waiting to send on a full link is ready
//!   once the core says its packet fits ([`View::fits`]); and so is a
//!   proc that says in the world's state what it waits for.
//! - **NoStarvation.** In the shared node's variants, the large wait is
//!   served, or ended by its own timer, within [`SERVED_WITHIN`] ms. Its
//!   timer is [`LARGE_PATIENCE`] ms, so on a path where small charges
//!   keep passing it the check finds it still waiting.
//! - **CancelReaches.** In the tree's variants, a proc that has retired,
//!   by ending or by being ended, has no live proc under it: the tree's
//!   procs, as each that spawned another says in the world's state.
//! - **ChildrenFirst.** In the tree's variants, a parent ends after its
//!   children: of the tree's procs that are cancelled, each child's
//!   cancel comes before its parent's, by the order they note them in the
//!   world's state.
//!
//! - **OuterIsWoken.** While a proc is ready, the deadline is now, so a
//!   loop that waits for the deadline steps it.
//! - **WakesInOrder.** Wakes that come with one advance ready their procs
//!   by wake time, and at one time in the order of the steps that armed
//!   them: a wake armed again counts from then.
//! - **Monotonic.** The world's clock never moves back, not even when a
//!   loop steps it at a time it read before the clock moved on.
//! - **EndsClose.** No open end belongs to a proc that has retired.
//! - **CancelSeen.** In the tree's variants, a proc of the tree that
//!   retires without finishing was told it was cancelled, as it notes in
//!   the world's state.
//! - **CancelIsolated.** In the tree's variants, a twig is cancelled only
//!   once its parent has retired: ending one proc ends only the procs
//!   under it.
//! - **Counts.** Every budget node holds at least what each node under it
//!   holds, and no more than its limit ([`View::nodes`]).
//!
//! In the world the core's mutations run in, also:
//!
//! - **Delivered.** A proc told its packet went, on a link open both
//!   ways, finds one more packet waiting at the other end.
//! - **Paid.** A free proc's paid read takes a packet exactly when it
//!   gets that packet's charge: one packet fewer waits at its end if it
//!   holds more bytes after the step, folded into the charge it held if
//!   it held one, and as many wait as before, with what it held, if not.
//! - **Rollback.** A step in which a proc says a charge of its was refused
//!   changes no node's count.
//! - **FreshIds.** The id of a proc of the tree whose cancel was noted
//!   names no live proc.
//! - **NodesHeld.** Every live proc's budget node is there.
//! - **MisstepEnds.** A proc the world reports it ended for a misstep,
//!   such as a free proc that gives a charge back twice, has retired.
//!
//! "Ready" is read from the ready queue itself, never from the flag the
//! core keeps of it. NoLostWake also takes a free proc's own account of
//! the end it found empty and waits at.
//!
//! Besides stepping procs and moving time, the lab may, between turns,
//! read the clock once and step the world at that reading after the
//! clock has moved on, and close an end of the free procs' link whose
//! owner waits to read there.
//!
//! The tree is fixed procs beside the free ones: a root with a branch
//! under it, a twig under the branch and a twig of its own, which ends
//! the branch at 2 ms with [`Env::cancel`] and is done at 3 ms.
//!
//! On the graph, **TimeMoves**: with a wake armed, no cycle keeps the
//! clock still, and no state that has procs left has nothing to do. In
//! the shared node's variants every path also ends with both of the pair
//! served or timed out, since the world settles only once every proc has
//! ended, and the sharer ends only once both have.
//!
//! Each [`Variant`] but [`Variant::Holds`], [`Variant::Tree`], the two
//! shared node cases that hold and [`Variant::Without`] of
//! [`Mutation::None`] is a control: one wrong proc
//! beside the free ones, whose steps are fixed, a wrong lab, or a core
//! with one rule taken out ([`Variant::Without`]), that must break exactly
//! the property it names.

use std::task::Poll;
use std::time::Duration;

use fictionet::time::{Instant, ms};
use fictionet::world::{
    AskId, Basis, BudgetId, Charge, Charging, Elapsed, Env, LinkEnd, Mutation, ProcId, Rebase,
    Recv, Sleep, Step, Stepped, Timeout, View, World, charge, recv, sleep, timeout,
};
use fictionet::{PACKET_COST, Packet};
use fictionet_buf::Fork;

use crate::world::Snapshot;
use crate::{Model, StateKey};

pub mod buffers;
mod free;
pub use free::{Action, CHARGES, Free, ROOM, SLEEPS, WAIT};

/// How much the free procs may do.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Bound {
    /// The free procs the world starts with. The first two hold the ends
    /// of a link with room for one packet.
    pub procs: u8,
    /// The children all free procs together may spawn.
    pub spawns: u8,
    /// The steps all free procs together may take, each but an end: once
    /// they are taken, ending is all a free proc may do.
    pub steps: u8,
}

impl Bound {
    /// The bound the world must hold in: three procs, as many as the
    /// tasks and the harness of the runtime models' `LabClock_base`, two
    /// spawns, as `Executor_base` spawns its two tasks, and five steps,
    /// the most whose search finishes in a minute. How it stands beside
    /// the TLC configs is in `verification/world/README.md`.
    pub const HOLDS: Bound = Bound {
        procs: 3,
        spawns: 2,
        steps: 5,
    };

    /// The bound the core's mutations and the run that keeps every rule
    /// go in: two procs on the link, two spawns and four steps. That is
    /// enough for one proc to fill the link and send again while the other
    /// sleeps, and then for the other to read; and for a proc to spawn two
    /// children into its node of [`ROOM`] bytes, both of which charge 8.
    pub const MUTATIONS: Bound = Bound {
        procs: 2,
        spawns: 2,
        steps: 4,
    };

    /// The bound the run with children that read an inbox goes in: two
    /// procs on the link and two spawns, so a child that reads its inbox
    /// can have a child of its own that posts to it, in four steps.
    pub const READING: Bound = Bound {
        procs: 2,
        spawns: 2,
        steps: 4,
    };

    /// The bound the controls run in: enough for the free procs to arm
    /// wakes, wait and spawn around the wrong part.
    pub const CONTROLS: Bound = Bound {
        procs: 2,
        spawns: 1,
        steps: 2,
    };
}

/// The world as it holds, or with one wrong part.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Variant {
    /// The free procs alone: every property must hold.
    Holds,
    /// A proc that returns `Pending` having declared nothing. Once the
    /// rest are done, it is left with nothing to wake it: TimeMoves, as a
    /// deadlock.
    Silent,
    /// A proc that calls `again()` forever and gets nowhere: each step
    /// takes a charge of one byte and gives it back. Time stands still
    /// while it is ready, with the free procs' wakes armed: TimeMoves, as
    /// a cycle.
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
    /// A proc that makes a node of 10 bytes and spawns into it an
    /// allocator that holds 8 for 2 ms and one that, refused, sleeps 3 ms
    /// and tries again instead of waiting for room with the `charge`
    /// step, and says what it waits for: RoomFits.
    Polls,
    /// A waiter at a shared node and a second proc that must charge to
    /// give back what it holds, in a world whose skip bound is 0: the
    /// large wait holds the node's reservation at once, the small proc's
    /// charge is refused, and the small proc's own timer is the only way
    /// out. Every property holds, NoStarvation included.
    SharedRoom,
    /// The same pair, the small proc charging again every millisecond, in
    /// a world whose skip bound is 3: the large wait is passed over three
    /// times, then holds the reservation, and is served. Every property
    /// holds.
    SharedTraffic,
    /// [`Variant::SharedTraffic`] with the skip bound past the
    /// exploration's depth, so the large wait never holds the reservation
    /// and the small proc keeps passing it: NoStarvation.
    Starves,
    /// The tree beside the free procs: every property holds.
    Tree,
    /// The root spawns the branch's twig itself, under the root, and says
    /// it is the branch's, as a program that thinks it made a proc under
    /// another does: when the branch is ended, the twig goes on.
    /// CancelReaches.
    Strays,
    /// The branch ends itself at 1 ms: it notes its own end, then ends its
    /// twig, as a program that announces its end before it has ended its
    /// children does. ChildrenFirst.
    EndsFirst,
    /// A proc that, in one step, is refused a send for room in a node of
    /// one packet, which with the skip bound at 0 reserves the node, and
    /// lets the end go; a millisecond on it takes the end back, gives its
    /// byte back and sends. No wait is left on the end it let go: every
    /// property holds.
    LetsGo,
    /// The free procs, which may also spawn a child that reads an inbox
    /// made in their node and handed to it in the same step: every property
    /// holds.
    Reading,
    /// The free procs and the tree, run by a core with one rule taken out:
    /// they must break the property [`CONTROLS`] names for that rule. With
    /// [`Mutation::None`], every rule is kept, and every property holds.
    Without(Mutation),
}

/// Each rule the core's [`Mutation`]s take out, with the property the free
/// procs break without it, and the deleted model's control that took out
/// the same rule.
pub const CONTROLS: [(Mutation, Property, &str); 22] = [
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
    (
        Mutation::FullLinkDrops,
        Property::Delivered,
        "a send to a full link dropped without a refusal",
    ),
    (
        Mutation::TakeSkipsSender,
        Property::RoomFits,
        "a waiter not rechecked when room frees",
    ),
    (
        Mutation::TakeSkipsTaker,
        Property::NoLostWake,
        "a proc waiting for a take not readied by the take",
    ),
    (
        Mutation::PaidTakeDrops,
        Property::Paid,
        "a packet read before there is room to keep it",
    ),
    (
        Mutation::FoldDropsBytes,
        Property::Paid,
        "a charge folded into another without its bytes",
    ),
    (
        Mutation::CancelsSiblings,
        Property::CancelIsolated,
        "RegionTree without_errorisolation",
    ),
    (
        Mutation::CountsOwnOnly,
        Property::Counts,
        "RegionTree without_ancestorcounts",
    ),
    (
        Mutation::AdmitsOwnOnly,
        Property::Counts,
        "RegionTree without_ancestoradmission",
    ),
    (
        Mutation::RefusalKeepsCount,
        Property::Rollback,
        "RegionTree without_rollback",
    ),
    (
        Mutation::ReusesIds,
        Property::FreshIds,
        "a retired proc's id reused",
    ),
    (
        Mutation::RetireLeavesChildren,
        Property::NodesHeld,
        "a proc that finishes retires before its children",
    ),
];

/// The skip bound of a world that never reserves in the shared node's
/// variants: more passes than the small proc's rounds can make.
pub const NEVER_RESERVES: usize = 1_000_000;

/// How long the large wait of the shared node may wait before it is
/// served or its own timer ends it, in the NoStarvation check: well short
/// of that timer, [`LARGE_PATIENCE`], so steady small charges cannot hide
/// a wait that would last until it.
pub const SERVED_WITHIN: u64 = 32;

/// The large wait's own timer, in milliseconds.
pub const LARGE_PATIENCE: u64 = 100;

/// How a wait of the shared node pair ended, if it has.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, Fork)]
pub enum Outcome {
    /// It has not ended.
    Waiting,
    /// Its charge went through.
    Served,
    /// Its own timer ended it.
    TimedOut,
}

/// The world core with one [`Variant`] of the world, in a [`Bound`].
pub struct WorldCore {
    /// Which world, or which control.
    pub variant: Variant,
    /// How much the free procs may do.
    pub bound: Bound,
}

/// What the procs share: the action the explorer chose for the next free
/// step, what is left of the steps and the spawns, and what the polling
/// allocator says it waits for.
#[derive(Debug, Default, PartialEq, Eq, Hash, Fork)]
pub struct Seen {
    /// The action of the next free proc's step, until it takes it.
    pub action: Option<Action>,
    /// Whether that action changes nothing in the world, as the lab read
    /// it from the core: it closes an end that is closed, or sends a
    /// packet into a link that is not open both ways, which drops it.
    pub unchanged: bool,
    /// Whether the free procs may spawn a child that reads an inbox made in
    /// their node ([`Action::SpawnReading`]).
    pub spawn_reading: bool,
    /// The children the free procs may still spawn.
    pub spawns_left: u8,
    /// The steps the free procs may still take, all together.
    pub steps_left: u8,
    /// The polling allocator, once spawned.
    pub wanter: Option<ProcId>,
    /// The bytes it waits to charge, by its own account, while it waits.
    pub wants: Option<usize>,
    /// How the shared node's large wait and small proc ended, once
    /// spawned.
    pub shared: Option<[Outcome; 2]>,
    /// Whether the small proc's charge went through while the large wait
    /// waited.
    pub passed: bool,
    /// The tree's root, its branch, the branch's twig and the root's own
    /// twig, as the procs that spawned them say.
    pub tree: [Option<ProcId>; 4],
    /// The tree's procs that were cancelled, in the order their cancels
    /// came: the branch and the two twigs note theirs.
    pub ended: Vec<Role>,
    /// The end the free proc being stepped sent a packet from, if the core
    /// said it went. The lab takes it as the step returns, so no state
    /// holds it.
    pub sent: Option<LinkEnd>,
    /// Whether the free procs keep an account of the end they wait to read
    /// at: only in the world the core's mutations run in.
    pub accounts: bool,
    /// Whether the proc being stepped had a charge refused, by its own
    /// account. The lab takes it as the step returns, so no state holds
    /// it.
    pub refused: bool,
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

/// What each fixed allocator takes: only one fits in [`ROOM`] at a time.
const TAKES: usize = 8;

/// The procs of the world.
#[derive(Debug, PartialEq, Eq, Hash, Fork)]
pub enum Part {
    /// A proc whose every step the explorer chooses.
    Free(Free),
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
    /// Reads one packet: two of these are the crossed control.
    Reads(Recv),
    /// Makes the allocators' node and spawns the two allocators of the
    /// polling control into it, then waits until they are surely done.
    Budgeter(Budgeter),
    /// Charges, holds what it took, and gives it back.
    Allocator(Allocator),
    /// The allocator that polls.
    Poller(Poller),
    /// Makes the shared node and spawns the pair into it, then waits
    /// until both have ended.
    Sharer(Sharer),
    /// Waits, with its own timer, for the whole shared node.
    Large(Timeout<Charging>),
    /// Holds a byte of the shared node and must charge another before it
    /// gives the first back.
    Small(Small),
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
    /// Lets an end go while a send on it waits for room, then takes it
    /// back and sends again.
    LetsGo(LetsGo),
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
            Part::Free(free) => free.step(env),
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
            Part::Budgeter(budgeter) => budgeter.step(env),
            Part::Allocator(allocator) => allocator.step(env),
            Part::Poller(poller) => poller.step(env),
            Part::Sharer(sharer) => sharer.step(env),
            Part::Large(charging) => match charging.step(env) {
                Poll::Pending => Poll::Pending,
                Poll::Ready(result) => {
                    let outcome = match result {
                        Ok(charge) => {
                            env.release(charge);
                            Outcome::Served
                        }
                        Err(Elapsed) => Outcome::TimedOut,
                    };
                    if let Some(shared) = &mut env.state().shared {
                        shared[0] = outcome;
                    }
                    Poll::Ready(())
                }
            },
            Part::Small(small) => small.step(env),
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
            Part::LetsGo(lets_go) => lets_go.step(env),
        }
    }

    /// The tree's branch and twigs note that they were cancelled.
    fn cancel(self, env: &mut Env<'_, Seen, Part>) {
        match self {
            Part::Branch { .. } => env.state().ended.push(Role::Branch),
            Part::Twig { role, .. } => env.state().ended.push(role),
            Part::Free(_)
            | Part::Silent
            | Part::Spins
            | Part::ArmsAndSpins
            | Part::SpawnsAndSpins
            | Part::Ends
            | Part::Reads(_)
            | Part::Budgeter(_)
            | Part::Allocator(_)
            | Part::Poller(_)
            | Part::Sharer(_)
            | Part::Large(_)
            | Part::Small(_)
            | Part::Root(_)
            | Part::LetsGo(_) => {}
        }
    }
}

/// The ids the procs hold are their link ends, nodes, charges and asks,
/// and their times are the times their sleeps wait for.
impl Rebase for Part {
    fn rebase(&mut self, basis: &mut Basis) {
        match self {
            Part::Free(free) => free.rebase(basis),
            Part::Reads(reading) => reading.rebase(basis),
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
            Part::Sharer(sharer) => sharer.until.rebase(basis),
            Part::Large(charging) => charging.rebase(basis),
            Part::Small(small) => {
                small.held.rebase(basis);
                small.nap.rebase(basis);
                small.charging.rebase(basis);
            }
            Part::Root(root) => {
                root.branch.rebase(basis);
                root.until.rebase(basis);
            }
            Part::Branch { until, .. } | Part::Twig { until, .. } => until.rebase(basis),
            Part::LetsGo(lets_go) => lets_go.rebase(basis),
            Part::Silent | Part::Spins | Part::ArmsAndSpins | Part::SpawnsAndSpins | Part::Ends => {
            }
        }
    }
}

/// What the procs share names the polling allocator.
impl Rebase for Seen {
    fn rebase(&mut self, basis: &mut Basis) {
        self.action.rebase(basis);
        self.wanter.rebase(basis);
        self.tree.rebase(basis);
    }
}

/// Makes a node with room for one allocation and spawns into it an
/// [`Allocator`] and a second [`Allocator`] or a [`Poller`], then waits
/// 8 ms, by which time both are done.
#[derive(Debug, PartialEq, Eq, Hash, Fork)]
pub struct Budgeter {
    /// Whether it has spawned them.
    spawned: bool,
    /// Whether the second is a [`Poller`].
    polls: bool,
    until: Sleep,
}

impl Step<Seen, Part> for Budgeter {
    type Output = ();

    fn step(&mut self, env: &mut Env<'_, Seen, Part>) -> Poll<()> {
        if !self.spawned {
            self.spawned = true;
            let node = env.child_budget(ROOM);
            env.spawn_in(node, Part::Allocator(Allocator::new()));
            if self.polls {
                let id = env.spawn_in(node, Part::Poller(Poller::Trying));
                env.state().wanter = Some(id);
            } else {
                env.spawn_in(node, Part::Allocator(Allocator::new()));
            }
        }
        self.until.step(env)
    }
}

/// Charges [`TAKES`] bytes with the `charge` step, holds them 2 ms, gives
/// them back, and goes on 1 ms more before it ends, so that what readies
/// a proc waiting for that room is the release and not the end of the
/// proc that gave it back.
#[derive(Debug, PartialEq, Eq, Hash, Fork)]
pub struct Allocator {
    now: Allocating,
}

#[derive(Debug, PartialEq, Eq, Hash, Fork)]
enum Allocating {
    Charging(Charging),
    Holding(Charge, Sleep),
    Lingering(Sleep),
}

impl Allocator {
    fn new() -> Allocator {
        Allocator {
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
                        // Refused, by its own account.
                        env.state().refused = true;
                        return Poll::Pending;
                    };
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
}

/// The RoomFits control: an allocator that, refused, sleeps 3 ms and
/// tries again, instead of waiting for room, and says in the world's
/// state what it waits for.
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
}

/// Makes a node of [`ROOM`] bytes and spawns into it a [`Small`] proc and
/// then a [`Part::Large`] wait for the whole node, and ends once both
/// have, waking for that every 50 ms.
#[derive(Debug, PartialEq, Eq, Hash, Fork)]
pub struct Sharer {
    /// The rounds of charges the small proc makes, or `None` once
    /// spawned.
    rounds: Option<u8>,
    until: Sleep,
}

impl Step<Seen, Part> for Sharer {
    type Output = ();

    fn step(&mut self, env: &mut Env<'_, Seen, Part>) -> Poll<()> {
        if let Some(rounds) = self.rounds.take() {
            let node = env.child_budget(ROOM);
            env.spawn_in(
                node,
                Part::Small(Small {
                    held: None,
                    nap: Some(sleep(ms(1))),
                    charging: timeout(ms(2), charge(1)),
                    rounds,
                }),
            );
            env.spawn_in(node, Part::Large(timeout(ms(LARGE_PATIENCE), charge(ROOM))));
            env.state().shared = Some([Outcome::Waiting; 2]);
        }
        loop {
            if env
                .state()
                .shared
                .is_some_and(|shared| !shared.contains(&Outcome::Waiting))
            {
                return Poll::Ready(());
            }
            if self.until.step(env).is_pending() {
                return Poll::Pending;
            }
            self.until = sleep(ms(50));
        }
    }
}

/// Charges a byte and holds it, then, a millisecond on, charges another
/// before it gives the first back, `rounds` times; its next charge done,
/// it gives both back and ends. A charge refused waits for room with a
/// timer of 2 ms, and when the timer ends the wait, it gives back what
/// it holds and ends.
#[derive(Debug, PartialEq, Eq, Hash, Fork)]
pub struct Small {
    held: Option<Charge>,
    nap: Option<Sleep>,
    charging: Timeout<Charging>,
    rounds: u8,
}

impl Step<Seen, Part> for Small {
    type Output = ();

    fn step(&mut self, env: &mut Env<'_, Seen, Part>) -> Poll<()> {
        if self.held.is_none() {
            // Its first step comes before the large wait's, in a node
            // with nothing in it.
            self.held = Some(env.charge(1).expect("the shared node starts empty"));
        }
        loop {
            if let Some(nap) = &mut self.nap {
                if nap.step(env).is_pending() {
                    return Poll::Pending;
                }
                self.nap = None;
            }
            let ended = match self.charging.step(env) {
                Poll::Pending => return Poll::Pending,
                Poll::Ready(Ok(next)) => {
                    let seen = env.state();
                    seen.passed |= seen
                        .shared
                        .is_some_and(|shared| shared[0] == Outcome::Waiting);
                    env.release(self.held.take().expect("it holds a byte"));
                    if self.rounds > 0 {
                        self.rounds -= 1;
                        self.held = Some(next);
                        self.charging = timeout(ms(2), charge(1));
                        self.nap = Some(sleep(ms(1)));
                        continue;
                    }
                    env.release(next);
                    Outcome::Served
                }
                Poll::Ready(Err(Elapsed)) => {
                    env.release(self.held.take().expect("it holds a byte"));
                    Outcome::TimedOut
                }
            };
            if let Some(shared) = &mut env.state().shared {
                shared[1] = ended;
            }
            return Poll::Ready(());
        }
    }
}

/// What the environment does next.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Choice {
    /// Steps the free proc at the front of the ready queue, which takes
    /// this action.
    Act(Action),
    /// Steps the fixed proc at the front of the ready queue.
    Next,
    /// Moves the clock forward by this duration, firing the wakes that are due.
    Advance(Duration),
    /// Answers this ask.
    Answer(AskId),
    /// Reads the world's clock, as a loop does before a turn, once in a
    /// run.
    Read,
    /// Steps the world at the time read before, which the clock has
    /// passed since: the turn of a loop whose reading went stale.
    Late(Instant),
    /// The outside closes an end of the free procs' link whose owner waits
    /// to read there, as the world's owner may with [`World::close`].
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
    /// The oldest proc that waits to post to an inbox has room there, or
    /// the inbox has closed, and is not ready.
    PostLost {
        /// The proc.
        poster: ProcId,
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
    /// The shared node's large wait has waited [`SERVED_WITHIN`] ms and
    /// is neither served nor ended by its timer.
    Starved {
        /// The world's time.
        now: Instant,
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
    /// Two wakes that came with one advance readied their procs against
    /// the order of their times and the steps that armed them.
    WakesInOrder {
        /// The proc that should have come first, readied second.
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
    /// A proc was told its packet went, on a link open both ways, and it
    /// is not queued at the other end.
    Lost {
        /// The proc.
        sender: ProcId,
    },
    /// A proc's paid read took a packet without its charge, or got a
    /// charge without a packet.
    Unpaid {
        /// The proc.
        reader: ProcId,
    },
    /// A budget node holds less than a node under it, or more than its
    /// limit.
    Counts {
        /// The node.
        node: BudgetId,
    },
    /// A proc of the tree was cancelled while its parent lives, and its
    /// parent did not end it.
    CancelIsolated {
        /// The proc.
        role: Role,
    },
    /// A proc's charge was refused, and a budget node's count changed.
    Rollback {
        /// The proc.
        proc: ProcId,
        /// The node whose count changed.
        node: BudgetId,
    },
    /// The id of a proc of the tree that was cancelled names a live proc.
    FreshIds {
        /// The proc of the tree.
        role: Role,
    },
    /// A live proc charges a budget node that has retired.
    NodesHeld {
        /// The proc.
        proc: ProcId,
    },
    /// The world reported a proc ended for a misstep, and it lives.
    MisstepEnds {
        /// The proc.
        proc: ProcId,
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
    NoStarvation,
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
    /// See the module.
    Delivered,
    /// See the module.
    Paid,
    /// See the module.
    Counts,
    /// See the module.
    CancelIsolated,
    /// See the module.
    Rollback,
    /// See the module.
    FreshIds,
    /// See the module.
    NodesHeld,
    /// See the module.
    MisstepEnds,
}

impl Broken {
    /// The property it breaks.
    pub fn property(&self) -> Property {
        match self {
            Broken::StepPost { .. } => Property::StepPost,
            Broken::NoLostWake { .. } | Broken::PostLost { .. } => Property::NoLostWake,
            Broken::WakeKept { .. } | Broken::WakeNotDelivered { .. } => Property::WakeOnce,
            Broken::NoStale { .. } => Property::NoStale,
            Broken::RoomFits { .. } => Property::RoomFits,
            Broken::Starved { .. } => Property::NoStarvation,
            Broken::CancelReaches { .. } => Property::CancelReaches,
            Broken::ChildrenFirst { .. } => Property::ChildrenFirst,
            Broken::OuterIsWoken { .. } => Property::OuterIsWoken,
            Broken::WakesInOrder { .. } => Property::WakesInOrder,
            Broken::Monotonic { .. } => Property::Monotonic,
            Broken::CancelSeen { .. } => Property::CancelSeen,
            Broken::EndsClose { .. } => Property::EndsClose,
            Broken::Lost { .. } => Property::Delivered,
            Broken::Unpaid { .. } => Property::Paid,
            Broken::Counts { .. } => Property::Counts,
            Broken::CancelIsolated { .. } => Property::CancelIsolated,
            Broken::Rollback { .. } => Property::Rollback,
            Broken::FreshIds { .. } => Property::FreshIds,
            Broken::NodesHeld { .. } => Property::NodesHeld,
            Broken::MisstepEnds { .. } => Property::MisstepEnds,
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
    /// The free procs' link, whose ends the outside may close.
    link: (LinkEnd, LinkEnd),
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
/// differ only in when they are, or in how they came about, have one key.
/// A state whose last choice broke a property is kept apart from one that
/// did not; what it broke is read from the state itself.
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

impl WorldCore {
    /// The variant's fixed procs, beside the free ones.
    fn add_fixed(&self, world: &mut World<Seen, Part>) {
        match self.variant {
            Variant::Holds | Variant::HastyLab | Variant::Reading => {}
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
                spawn_with(world, one, Part::Reads(recv(one)));
                spawn_with(world, other, Part::Reads(recv(other)));
            }
            Variant::Polls => {
                world.spawn(
                    None,
                    Part::Budgeter(Budgeter {
                        spawned: false,
                        polls: true,
                        until: sleep(ms(8)),
                    }),
                );
            }
            Variant::SharedRoom => spawn_sharer(world, 0),
            Variant::SharedTraffic | Variant::Starves => spawn_sharer(world, SHARED_ROUNDS),
            Variant::Tree => spawn_tree(world, false, false),
            Variant::Without(_) => {
                spawn_tree(world, false, false);
                // Two allocators in a node with room for one: the second's
                // charge is refused while the first holds its bytes.
                world.spawn(
                    None,
                    Part::Budgeter(Budgeter {
                        spawned: false,
                        polls: false,
                        until: sleep(ms(8)),
                    }),
                );
            }
            Variant::Strays => spawn_tree(world, true, false),
            Variant::EndsFirst => spawn_tree(world, false, true),
            Variant::LetsGo => {
                world.spawn(None, Part::LetsGo(LetsGo::Starting));
            }
        }
    }

    /// The room skip bound the variant's world is built with: the world's
    /// own unless the variant is about the reservation.
    fn skip_bound(&self) -> usize {
        match self.variant {
            Variant::SharedRoom | Variant::LetsGo => 0,
            Variant::SharedTraffic => 3,
            Variant::Starves => NEVER_RESERVES,
            _ => fictionet::world::ROOM_SKIP_BOUND,
        }
    }

    /// Whether the property checks and the explorer see a wrong lab.
    fn hasty(&self) -> bool {
        self.variant == Variant::HastyLab
    }
}

impl Model for WorldCore {
    type State = Lab;
    type Choice = Choice;
    type Violation = Broken;

    fn start(&self) -> Lab {
        let Bound {
            procs,
            spawns,
            steps,
        } = self.bound;
        let mut world = World::new(Seen {
            spawns_left: spawns,
            steps_left: steps,
            spawn_reading: self.variant == Variant::Reading,
            accounts: self.extras(),
            ..Seen::default()
        })
        .with_room_skip_bound(self.skip_bound());
        if let Variant::Without(mutation) = self.variant {
            world.set_mutation(mutation);
        }
        let (one, other) = world.link(Some(one_packet()));
        // In the world the rules are taken out of, the free procs share a
        // node with room for one packet and a byte, so a paid read can be
        // refused while another of them holds a charge.
        let shared = self.extras().then(|| world.budget(one_packet() + 1));
        for at in 0..procs {
            let end = [one, other].get(usize::from(at)).copied();
            let free = Part::Free(Free::new(end));
            let id = match shared {
                Some(node) => world.spawn_in(node, free),
                None => world.spawn(None, free),
            };
            if let Some(end) = end {
                world.give(end, id);
            }
        }
        self.add_fixed(&mut world);
        Lab {
            world,
            fired: Vec::new(),
            armed: Vec::new(),
            reading: Reading::Unread,
            link: (one, other),
            broken: None,
        }
    }

    fn choices(&self, lab: &Lab, out: &mut Vec<Choice>) {
        let view = lab.world.view();
        if view.ready().next().is_some() {
            // `step_one` passes over procs that retired once queued, and
            // steps the first that has not, if any.
            match view
                .ready()
                .find(|&id| view.is_live(id))
                .and_then(|id| lab.world.part(id))
            {
                Some(Part::Free(free)) => {
                    let mut actions = Vec::new();
                    free.choices(lab.world.state(), &mut actions);
                    out.extend(actions.into_iter().map(Choice::Act));
                }
                _ => out.push(Choice::Next),
            }
            if self.hasty()
                && let Some(at) = view.procs().filter_map(|proc| proc.wake).min()
            {
                out.push(Choice::Advance(
                    at.since_start() - lab.world.now().since_start(),
                ));
            }
        } else {
            let deadline = lab.world.deadline();
            if let Some(at) = deadline {
                let after = at.since_start() - lab.world.now().since_start();
                out.extend([after, after + ms(1), after + ms(2)].map(Choice::Advance));
            }
            if self.extras() {
                // Between turns, a loop reads the clock; once in a run, it
                // steps the world at that reading after the clock moved on.
                match lab.reading {
                    Reading::Unread if deadline.is_some() => out.push(Choice::Read),
                    Reading::Read(at) if at < lab.world.now() => out.push(Choice::Late(at)),
                    Reading::Unread | Reading::Read(_) | Reading::Used => {}
                }
                // The outside may close an end of the free procs' link
                // while its owner waits to read there, with nothing else to
                // wake it but the close or a packet.
                for end in view.links().flat_map(|link| link.ends) {
                    if let Some(at) = end.end
                        && (at == lab.link.0 || at == lab.link.1)
                        && end.open
                        && end.recv_wait
                    {
                        out.push(Choice::HangUp(at));
                    }
                }
            }
        }
        out.extend(
            view.asks()
                .filter(|ask| !ask.answered)
                .map(|ask| Choice::Answer(ask.id)),
        );
    }

    fn apply(&self, lab: &mut Lab, choice: Choice) {
        match choice {
            Choice::Act(action) => {
                // A send: its proc, the end it sends from, and what waits
                // at the other end before it.
                let sending = front_free(lab).and_then(|(id, free)| {
                    let from = free.sends_from(action)?;
                    Some((id, from, queued_at(&lab.world.view(), from.other())))
                });
                // A paid read: its proc, its end, and what waits there
                // before it.
                let reading = front_free(lab).and_then(|(id, free)| {
                    let at = free.reads_paid(action)?;
                    Some((id, at, waiting_at(&lab.world.view(), at), free.held()))
                });
                let unchanged = front_free(lab)
                    .is_some_and(|(_, free)| changes_nothing(&lab.world.view(), free, action));
                lab.world.state_mut().action = Some(action);
                lab.world.state_mut().unchanged = unchanged;
                let sent = self.step(lab);
                assert_eq!(
                    lab.world.state().action,
                    None,
                    "the free proc at the front took its action"
                );
                if let Some((sender, from, before)) = sending {
                    note_delivered(lab, sender, from, before, sent);
                }
                if let Some((reader, at, before, held)) = reading {
                    note_paid(lab, reader, at, before, held);
                }
            }
            Choice::Next => {
                self.step(lab);
            }
            Choice::Advance(after) => {
                let at = lab.world.now() + after;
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
                if self.extras() {
                    note_order(lab, &before);
                    prune_armed(lab);
                }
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
        step_post(lab)?;
        outer_is_woken(lab, &view)?;
        wake_once(lab, &view)?;
        ends_close(&view)?;
        counts(&view)?;
        if self.extras() {
            fresh(lab, &view)?;
        }
        links(&view)?;
        reads(lab, &view)?;
        posts(&view)?;
        asks(&view)?;
        room_fits(lab, &view)?;
        no_starvation(lab)?;
        tree(lab, &view)
    }

    /// Every proc of every variant ends, but for the controls' own: a
    /// state with procs left that has nothing to do is a deadlock.
    fn settled(&self, lab: &Lab) -> bool {
        lab.world.live() == 0
    }

    /// A fork of the world, which goes on as the world would.
    fn copy(&self, lab: &Lab) -> Option<Lab> {
        Some(Lab {
            world: lab.world.fork(),
            fired: lab.fired.clone(),
            armed: lab.armed.clone(),
            reading: lab.reading,
            link: lab.link,
            broken: lab.broken,
        })
    }
}

impl WorldCore {
    /// Steps the proc at the front of the ready queue, and notes that a
    /// wake it was readied for is delivered, as is the wake of a proc
    /// that was cancelled before it was stepped. Returns the end the proc
    /// says it sent a packet from, if it says one went.
    fn step(&self, lab: &mut Lab) -> Option<LinkEnd> {
        // What each node holds before the step, for Rollback.
        let before = if self.extras() {
            used(&lab.world.view())
        } else {
            Vec::new()
        };
        let stepped = lab.world.step_one();
        // What a proc says it sent, or that it was refused a charge, the
        // lab takes at once: it is never part of a state.
        let sent = lab.world.state_mut().sent.take();
        let refused = std::mem::take(&mut lab.world.state_mut().refused);
        // A proc the world says it ended for a misstep has retired.
        if let Some(Stepped {
            id: proc,
            misstep: Some(_),
        }) = stepped
            && lab.world.view().is_live(proc)
        {
            lab.broken.get_or_insert(Broken::MisstepEnds { proc });
        }
        let stepped = stepped.map(|stepped| stepped.id);
        if let Some(id) = stepped
            && refused
            && self.extras()
        {
            note_rollback(lab, id, &before);
        }
        if let Some(id) = stepped {
            lab.fired.retain(|&(proc, _)| proc != id);
            if self.extras() {
                // Its step took out the wake it had, and armed any it has
                // now.
                lab.armed.retain(|&proc| proc != id);
                if proc(&lab.world.view(), id).is_some_and(|proc| proc.wake.is_some()) {
                    lab.armed.push(id);
                }
            }
        }
        let view = lab.world.view();
        lab.fired.retain(|&(proc, _)| view.is_live(proc));
        prune_armed(lab);
        sent
    }

    /// Whether the lab does more than step, move time and answer: in the
    /// world the core's mutations run in, it also reads the clock once to
    /// use late, closes a waiting end from outside, keeps the order wakes
    /// were armed in, and the free procs keep an account of their reads.
    /// Rollback and FreshIds are checked there too.
    fn extras(&self) -> bool {
        matches!(self.variant, Variant::Without(_))
    }
}

/// Keeps, of the order wakes were armed in, only the procs whose wake is
/// due at the same instant as another's: only those can come out of order.
/// A proc left out was armed before every proc kept at its instant, since
/// it was alone there when it was armed or when its peers left.
fn prune_armed(lab: &mut Lab) {
    let view = lab.world.view();
    let wakes: Vec<(ProcId, Instant)> = view
        .procs()
        .filter_map(|proc| Some((proc.id, proc.wake?)))
        .collect();
    let shared = |id: ProcId| {
        wakes
            .iter()
            .find(|&&(proc, _)| proc == id)
            .is_some_and(|&(_, at)| wakes.iter().any(|&(other, time)| other != id && time == at))
    };
    lab.armed.retain(|&proc| shared(proc));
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

/// OuterIsWoken: while a proc is ready, the deadline is now.
fn outer_is_woken(lab: &Lab, view: &View<'_>) -> Result<(), Broken> {
    if let Some(ready) = view.ready().find(|&id| view.is_live(id))
        && lab.world.deadline() != Some(lab.world.now())
    {
        return Err(Broken::OuterIsWoken {
            ready,
            deadline: lab.world.deadline(),
        });
    }
    Ok(())
}

/// The free proc at the front of the ready queue, which the next step
/// steps, if the proc there is free.
fn front_free(lab: &Lab) -> Option<(ProcId, &Free)> {
    let view = lab.world.view();
    let id = view.ready().find(|&id| view.is_live(id))?;
    match lab.world.part(id)? {
        Part::Free(free) => Some((id, free)),
        _ => None,
    }
}

/// How many packets wait at `end`, or `None` if its link is not open both
/// ways.
fn queued_at(view: &View<'_>, end: LinkEnd) -> Option<usize> {
    let link = view
        .links()
        .find(|link| link.ends.iter().any(|at| at.end == Some(end)))?;
    let at = link.ends.iter().find(|at| at.end == Some(end))?;
    link.ends.iter().all(|end| end.open).then_some(at.queued)
}

/// Whether `action`, by `free`, changes nothing in the world: it closes an
/// end that is closed, or sends into a link that is not open both ways,
/// where the packet is dropped.
fn changes_nothing(view: &View<'_>, free: &Free, action: Action) -> bool {
    if let Some(from) = free.sends_from(action) {
        return queued_at(view, from.other()).is_none();
    }
    free.closes(action).is_some_and(|end| {
        !view
            .links()
            .flat_map(|link| link.ends)
            .any(|at| at.end == Some(end) && at.open)
    })
}

/// Delivered, after `sender`'s step that sent from `from` with `before`
/// packets waiting at the other end, and `sent` the end the proc says it
/// sent from: if the core told it its packet went, and the link is open
/// both ways, one more waits there.
fn note_delivered(
    lab: &mut Lab,
    sender: ProcId,
    from: LinkEnd,
    before: Option<usize>,
    sent: Option<LinkEnd>,
) {
    let told = sent == Some(from);
    let after = queued_at(&lab.world.view(), from.other());
    if let (true, Some(before), Some(after)) = (told, before, after)
        && after != before + 1
    {
        lab.broken.get_or_insert(Broken::Lost { sender });
    }
}

/// How many packets wait at `end`, open or not.
fn waiting_at(view: &View<'_>, end: LinkEnd) -> usize {
    view.links()
        .flat_map(|link| link.ends)
        .find(|at| at.end == Some(end))
        .map_or(0, |at| at.queued)
}

/// Paid, after `reader`'s paid read at `at`, with `before` packets waiting
/// there and `held` bytes in the charge it held: it holds more bytes now
/// exactly when one packet fewer waits, and otherwise as many wait as
/// before.
fn note_paid(lab: &mut Lab, reader: ProcId, at: LinkEnd, before: usize, held: usize) {
    let holds = match lab.world.part(reader) {
        Some(Part::Free(free)) => free.held(),
        _ => 0,
    };
    let after = waiting_at(&lab.world.view(), at);
    let taken = before.checked_sub(1) == Some(after);
    if (holds > held) != taken || (!taken && (after != before || holds != held)) {
        lab.broken.get_or_insert(Broken::Unpaid { reader });
    }
}

/// What each budget node holds.
fn used(view: &View<'_>) -> Vec<(BudgetId, usize)> {
    view.nodes().map(|node| (node.id, node.used)).collect()
}

/// Rollback, after `proc`'s step with `before` held in each node: if the
/// proc says a charge of its was refused in it, every node holds what it
/// held. A step that is refused a charge does nothing else to a count.
fn note_rollback(lab: &mut Lab, proc: ProcId, before: &[(BudgetId, usize)]) {
    let after = used(&lab.world.view());
    let changed = before
        .iter()
        .find(|&&(node, held)| after.iter().any(|&(at, now)| at == node && now != held));
    if let Some(&(node, _)) = changed {
        lab.broken.get_or_insert(Broken::Rollback { proc, node });
    }
}

/// FreshIds: the id of a proc of the tree whose cancel was noted names no
/// live proc. NodesHeld: every live proc's budget node is there.
fn fresh(lab: &Lab, view: &View<'_>) -> Result<(), Broken> {
    let seen = lab.world.state();
    for &role in &seen.ended {
        if seen.tree[role.at()].is_some_and(|id| view.is_live(id)) {
            return Err(Broken::FreshIds { role });
        }
    }
    let nodes = used(view);
    for proc in view.procs() {
        if !nodes.iter().any(|&(node, _)| node == proc.budget) {
            return Err(Broken::NodesHeld { proc: proc.id });
        }
    }
    Ok(())
}

/// Counts: every budget node holds at least what each node under it
/// holds, and no more than its limit.
fn counts(view: &View<'_>) -> Result<(), Broken> {
    let nodes: Vec<_> = view.nodes().collect();
    for node in &nodes {
        let under = nodes
            .iter()
            .filter(|other| other.parent == Some(node.id))
            .any(|other| other.used > node.used);
        if under || node.used > node.limit {
            return Err(Broken::Counts { node: node.id });
        }
    }
    Ok(())
}

/// EndsClose: no open end belongs to a proc that has retired.
fn ends_close(view: &View<'_>) -> Result<(), Broken> {
    for end in view.links().flat_map(|link| link.ends) {
        if let Some(owner) = end.owner
            && end.open
            && !view.is_live(owner)
        {
            return Err(Broken::EndsClose { owner });
        }
    }
    Ok(())
}

/// NoLostWake by a free proc's own account: one that found its end empty
/// and waits for a packet there is ready once a packet is queued there or
/// the link is closed; and one that waits for the other end of its link to
/// take a packet it sent is ready once fewer of its packets wait there than
/// when it began to wait, or the other end is closed.
fn reads(lab: &Lab, view: &View<'_>) -> Result<(), Broken> {
    for proc in view.procs() {
        let Some(Part::Free(free)) = lab.world.part(proc.id) else {
            continue;
        };
        // A proc that waits for a take is ready once the other end has
        // taken one of the packets that waited there, or has closed: only
        // a take lowers what waits there while it waits. Its own end may
        // be closed already: the other end can still take what it sent.
        if let Some((at, sent)) = free.taking() {
            let link = view
                .links()
                .find(|link| link.ends.iter().any(|end| end.end == Some(at)));
            let taken = link.is_none_or(|link| {
                let far = link
                    .ends
                    .iter()
                    .find(|end| end.end == Some(at.other()))
                    .expect("a link has both ends");
                far.queued < sent || !far.open
            });
            if taken && !queued(view, proc.id) {
                return Err(Broken::NoLostWake { reader: proc.id });
            }
        }
        let Some(at) = free.reading() else { continue };
        let news = view.links().any(|link| {
            link.ends.iter().enumerate().any(|(side, end)| {
                end.end == Some(at) && (end.queued > 0 || !end.open || !link.ends[1 - side].open)
            })
        });
        // A link that is gone is closed both ways.
        let gone = !view
            .links()
            .flat_map(|link| link.ends)
            .any(|end| end.end == Some(at));
        if (news || gone) && !queued(view, proc.id) {
            return Err(Broken::NoLostWake { reader: proc.id });
        }
    }
    Ok(())
}

/// StepPost.
fn step_post(lab: &Lab) -> Result<(), Broken> {
    let now = lab.world.now();
    if lab.world.view().ready().next().is_none()
        && let Some(deadline) = lab.world.deadline().filter(|&at| at <= now)
    {
        return Err(Broken::StepPost { now, deadline });
    }
    Ok(())
}

/// WakeOnce, for the wakes the last advance fired: each is out of its
/// slot. That each is delivered before time moves again is checked as
/// time moves.
fn wake_once(lab: &Lab, view: &View<'_>) -> Result<(), Broken> {
    for &(id, wake) in &lab.fired {
        if proc(view, id).is_some_and(|proc| proc.wake.is_some()) {
            return Err(Broken::WakeKept { proc: id, wake });
        }
    }
    Ok(())
}

/// NoStale, NoLostWake and RoomFits at the ends of links: a reader with
/// news is ready, a sender whose packet fits is ready, and neither is a
/// proc that has retired.
fn links(view: &View<'_>) -> Result<(), Broken> {
    for link in view.links() {
        for (side, end) in link.ends.iter().enumerate() {
            let other = &link.ends[1 - side];
            if (end.recv_wait || end.send_wait.is_some() || end.take_wait)
                && !end.owner.is_some_and(|owner| view.is_live(owner))
            {
                return Err(Broken::NoStale { by: end.owner });
            }
            let Some(owner) = end.owner else { continue };
            let has_news = end.queued > 0 || !end.open || !other.open;
            if end.recv_wait && has_news && !queued(view, owner) {
                return Err(Broken::NoLostWake { reader: owner });
            }
            if let (Some(need), Some(from)) = (end.send_wait, end.end)
                && view.fits(from, need)
                && !queued(view, owner)
            {
                return Err(Broken::RoomFits {
                    waiter: owner,
                    need,
                });
            }
        }
    }
    Ok(())
}

/// NoStale and PostLost for the posts that wait: by inbox, oldest first,
/// the first of each inbox is the one its reader's take readies.
fn posts(view: &View<'_>) -> Result<(), Broken> {
    let mut inbox = None;
    for post in view.posts() {
        if !view.is_live(post.by) {
            return Err(Broken::NoStale { by: Some(post.by) });
        }
        if inbox == Some(post.to) {
            continue;
        }
        inbox = Some(post.to);
        if view.fits(post.to, post.need) && !queued(view, post.by) {
            return Err(Broken::PostLost { poster: post.by });
        }
    }
    Ok(())
}

/// NoStale for asks.
fn asks(view: &View<'_>) -> Result<(), Broken> {
    match view.asks().find(|ask| !view.is_live(ask.by)) {
        Some(ask) => Err(Broken::NoStale { by: Some(ask.by) }),
        None => Ok(()),
    }
}

/// The rounds of charges the small proc of the shared node makes while it
/// is not refused: past [`SERVED_WITHIN`] ms of them, so that a large
/// wait never reserved is still waiting when the check looks.
const SHARED_ROUNDS: u8 = 40;

/// Spawns the shared node's [`Sharer`], whose small proc charges `rounds`
/// times after its first.
fn spawn_sharer(world: &mut World<Seen, Part>, rounds: u8) {
    world.spawn(
        None,
        Part::Sharer(Sharer {
            rounds: Some(rounds),
            until: sleep(ms(50)),
        }),
    );
}

/// NoStarvation, for the shared node's large wait: by [`SERVED_WITHIN`] ms
/// it is served or its own timer has ended it. Its timer is longer, so on
/// a path where small charges keep passing it, it is still waiting then.
fn no_starvation(lab: &Lab) -> Result<(), Broken> {
    let now = lab.world.now();
    if lab
        .world
        .state()
        .shared
        .is_some_and(|shared| shared[0] == Outcome::Waiting)
        && now >= Instant::ZERO + ms(SERVED_WITHIN)
    {
        return Err(Broken::Starved { now });
    }
    Ok(())
}

/// Spawns the tree's root, which spawns the rest: its twig under itself
/// if `strays`, and a branch that ends itself first if `ends_first`.
fn spawn_tree(world: &mut World<Seen, Part>, strays: bool, ends_first: bool) {
    let root = world.spawn(
        None,
        Part::Root(Root {
            branch: None,
            pruned: false,
            until: sleep(ms(2)),
            strays,
            ends_first,
        }),
    );
    world.state_mut().tree[Role::Root.at()] = Some(root);
}

/// The proc of [`Variant::LetsGo`], by what it does next.
#[derive(Debug, PartialEq, Eq, Hash, Fork)]
pub enum LetsGo {
    /// Makes a node with room for one packet and a link it pays for,
    /// sends one packet, is refused the second, and lets its end go.
    Starting,
    /// Has let its end go, and waits a millisecond.
    Away {
        /// The end it let go.
        end: LinkEnd,
        /// The other end, which it keeps.
        other: LinkEnd,
        /// Its wait.
        nap: Sleep,
    },
}

impl LetsGo {
    fn step(&mut self, env: &mut Env<'_, Seen, Part>) -> Poll<()> {
        match self {
            LetsGo::Starting => {
                let node = env.child_budget(one_packet());
                let (end, other) = env.link_in(node, None);
                assert!(env.send(end, Packet::new([0])).is_ok());
                // The node holds the first packet: the second waits for
                // room, and the end goes in the same step.
                assert!(env.send(end, Packet::new([0])).is_err());
                env.let_go(end);
                let mut nap = sleep(ms(1));
                let waits = nap.step(env).is_pending();
                debug_assert!(waits, "a nap of a millisecond waits");
                *self = LetsGo::Away { end, other, nap };
                Poll::Pending
            }
            LetsGo::Away { end, other, nap } => {
                if nap.step(env).is_pending() {
                    return Poll::Pending;
                }
                env.take(*end);
                let _ = env.recv(*other);
                assert!(env.send(*end, Packet::new([0])).is_ok());
                Poll::Ready(())
            }
        }
    }
}

/// Its ends are ids, and its nap's time a time.
impl Rebase for LetsGo {
    fn rebase(&mut self, basis: &mut Basis) {
        if let LetsGo::Away { end, other, nap } = self {
            basis.end(end);
            basis.end(other);
            nap.rebase(basis);
        }
    }
}
/// CancelReaches, ChildrenFirst and CancelSeen, for the tree.
fn tree(lab: &Lab, view: &View<'_>) -> Result<(), Broken> {
    let seen = lab.world.state();
    // The branch and the twigs never finish their 10 ms waits: each that
    // retired was cancelled, or, the branch that ends first, says it ended.
    for role in [Role::Branch, Role::BranchTwig, Role::RootTwig] {
        if let Some(id) = seen.tree[role.at()]
            && !view.is_live(id)
            && !seen.ended.contains(&role)
        {
            return Err(Broken::CancelSeen { role });
        }
    }
    // A cancel reaches only the subtree of the proc ended: of the twigs,
    // each is cancelled only once its parent has retired. The branch is
    // the one proc the root ends while it lives.
    for role in [Role::BranchTwig, Role::RootTwig] {
        let parent = role.parent().expect("a twig has a parent");
        if seen.ended.contains(&role) && seen.tree[parent.at()].is_some_and(|id| view.is_live(id)) {
            return Err(Broken::CancelIsolated { role });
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

/// RoomFits for room: a waiter whose charge fits beside the older readied
/// waiters ahead of it is ready. A proc waiting for room by the core's
/// account, for a charge or for a packet it sends, is ready once the core
/// says so of its wait ([`View::rooms`]); and a proc that says in the
/// world's state what charge it waits for is ready once the core says so
/// of that charge ([`View::room_fits`]).
fn room_fits(lab: &Lab, view: &View<'_>) -> Result<(), Broken> {
    for room in view.rooms() {
        if !view.is_live(room.by) {
            return Err(Broken::NoStale { by: Some(room.by) });
        }
        // A wait to send from an end its proc no longer holds is stale too.
        if let Some(from) = room.from
            && view
                .links()
                .flat_map(|link| link.ends)
                .any(|end| end.end == Some(from) && end.owner != Some(room.by))
        {
            return Err(Broken::NoStale { by: Some(room.by) });
        }
        if room.goes && !queued(view, room.by) {
            return Err(Broken::RoomFits {
                waiter: room.by,
                need: room.need,
            });
        }
    }
    let seen = lab.world.state();
    if let Some((waiter, need)) = seen.wanter.zip(seen.wants)
        && view.room_fits(waiter, need)
        && !queued(view, waiter)
    {
        return Err(Broken::RoomFits { waiter, need });
    }
    Ok(())
}

#[cfg(test)]
mod tests;
