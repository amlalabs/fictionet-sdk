//! A budget's wake protocol under threads, one atomic operation at a time.
//!
//! Runners charge one budget, each through a view of its own, as a stack's
//! runner or `Children` for one child does: a runner marks where its
//! refusals stand, takes its need, and when refused asks to be woken once
//! memory frees and sleeps until it is; once it holds its bytes it keeps
//! them a while and gives them back. The runners run the real protocol
//! from `fictionet-buf` ([`budget_protocol`]): `refusals`, `take_with`,
//! `starved_since`, `wake_when_freed` and `release`.
//!
//! Every atomic operation the protocol does goes through the budget's
//! counts, its views' counts, its waiter list and the waiters' wakes
//! ([`Shared`], [`Record`], [`Waiters`], [`Wake`]). Here those are plain
//! values the explorer owns, and each operation is a step the explorer
//! chooses: in every state, any runner may make the operation it waits
//! at, so every order of the runners' loads, stores, fetches,
//! compare-exchanges, locks, list changes and wakes is tried, with the
//! protocol's own code in between.
//!
//! A runner runs in stages: an attempt (mark, take, and when refused ask
//! to be woken), a sleep, a release. A stage's code is run again from its
//! start for each step, with the results of the operations it already
//! made handed back in order, until it reaches its next operation, which
//! it does not make: that is where the runner waits. So a runner's state
//! is plain data, its stage and the results its stage's operations
//! returned, and the protocol needs no change to run here.
//!
//! Some operations give the same in every order with whatever the other
//! runners can do meanwhile: one on a runner's own view, and, while it
//! holds the waiter list's lock, a change to the list, a read of the
//! wakes (which only the holder counts) and letting go of the lock. The
//! runner makes those at once, with no step of its own, so the explorer
//! does not try orders that cannot differ.
//!
//! A runner that holds its bytes may, before it begins to give them back,
//! keep them for good instead, as a long-lived connection keeps memory.
//!
//! On every state:
//!
//! - the bytes used are what the runners hold, with a release counted
//!   until its bytes leave the count: no charge is lost or counted twice;
//! - the count stays within the limit;
//! - a runner whose need passes the limit never waits, and its need is
//!   never the least refused need.
//!
//! And of every run:
//!
//! - no wake is lost: a run that stops with a runner asleep has no room
//!   for its need, which is a deadlock otherwise;
//! - no runner is woken over and over while nothing frees: the clock is
//!   the number of releases, and a cycle that keeps it still is a runner
//!   polled in a loop.
//!
//! The count's weak compare-exchange may also fail once while the count
//! holds the value expected, at whichever step the explorer chooses.
//!
//! The controls take a rule out of the protocol ([`WakeMutation`]).

use std::cell::RefCell;
use std::collections::HashSet;
use std::panic::{self, AssertUnwindSafe};

use fictionet_buf::budget_protocol::{self, Record, Shared, Tally, Waiters, Wake, WakeMutation};
use fictionet_buf::{Count, budget_changes};

use crate::{Model, StateKey};

/// Runners on one budget, running the protocol with `mutation` taken out,
/// on a count whose weak compare-exchange may fail once if `spurious`.
pub struct BudgetWake {
    /// The limit and the runners.
    pub case: Case,
    /// The rule taken out, if any.
    pub mutation: WakeMutation,
    /// Whether one weak compare-exchange may fail spuriously.
    pub spurious: bool,
    /// Which operations take a step of their own.
    pub steps: Steps,
}

/// Which operations the explorer places among the others' operations.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Steps {
    /// Every operation is a step of its own.
    Every,
    /// An operation that gives the same in every order with the others'
    /// ([`Op::reaches_no_other`]) is made at once.
    Reduced,
}

/// One runner: what it charges, how many times, and what it holds at the
/// start.
#[derive(Clone, Copy, Debug)]
struct Runner {
    need: usize,
    rounds: u8,
    holding: usize,
}

/// The limit and the runners.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Case {
    /// A taker that needs the whole limit of 2, and a releaser that holds
    /// it at the start, gives it back and then charges 1.
    TakerAndReleaser,
    /// Two runners on a limit of 3, one needing all of it twice and one
    /// needing 1: a release can go by before the second's need is noted,
    /// its last try then takes room, and the need stays noted.
    TwoRunners,
    /// On a limit of 2, a runner that holds all of it and gives it back,
    /// one that needs all of it, and one that needs 3.
    Starved,
    /// Three runners on a limit of 3, needing 3, 1 and 2, each charging
    /// once.
    ThreeRunners,
    /// The three runners of `ThreeRunners` and one needing 4, past the
    /// limit, each charging once.
    FourRunners,
    /// The runners of `ThreeRunners`, each charging twice.
    ThreeRunnersTwice,
    /// The runners of `FourRunners`, each charging twice, as the TLA+
    /// model of the wake ran them.
    FourRunnersTwice,
}

impl Case {
    /// Every case.
    pub const ALL: [Case; 7] = [
        Case::TakerAndReleaser,
        Case::TwoRunners,
        Case::Starved,
        Case::ThreeRunners,
        Case::FourRunners,
        Case::ThreeRunnersTwice,
        Case::FourRunnersTwice,
    ];

    fn limit(self) -> usize {
        match self {
            Case::TakerAndReleaser | Case::Starved => 2,
            Case::TwoRunners
            | Case::ThreeRunners
            | Case::FourRunners
            | Case::ThreeRunnersTwice
            | Case::FourRunnersTwice => 3,
        }
    }

    fn runners(self) -> Vec<Runner> {
        let runner = |need, rounds, holding| Runner {
            need,
            rounds,
            holding,
        };
        match self {
            Case::TakerAndReleaser => vec![runner(1, 1, 2), runner(2, 1, 0)],
            Case::TwoRunners => vec![runner(3, 2, 0), runner(1, 1, 0)],
            Case::Starved => vec![runner(1, 0, 2), runner(2, 1, 0), runner(3, 1, 0)],
            Case::ThreeRunners => vec![runner(3, 1, 0), runner(1, 1, 0), runner(2, 1, 0)],
            Case::FourRunners => vec![
                runner(3, 1, 0),
                runner(1, 1, 0),
                runner(2, 1, 0),
                runner(4, 1, 0),
            ],
            Case::ThreeRunnersTwice => vec![runner(3, 2, 0), runner(1, 2, 0), runner(2, 2, 0)],
            Case::FourRunnersTwice => vec![
                runner(3, 2, 0),
                runner(1, 2, 0),
                runner(2, 2, 0),
                runner(4, 2, 0),
            ],
        }
    }
}

/// A count of the budget or of a runner's view.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Cell {
    /// The bytes used.
    Used,
    /// The least refused need.
    Wanted,
    /// How many times the runners were woken.
    Wakes,
    /// A view's refusals.
    Refused(u8),
    /// A view's last refusal past the limit.
    Starved(u8),
    /// What that refusal needed.
    Need(u8),
}

/// One atomic operation a runner makes.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Op {
    /// Reads a count.
    Load(Cell),
    /// Sets a count.
    Store(Cell, u64),
    /// Takes from a count.
    FetchSub(Cell, u64),
    /// Adds one to a count.
    FetchAddOne(Cell),
    /// Compares and exchanges a count the weak way, which may fail though
    /// the count holds the value expected.
    CompareExchange { cell: Cell, current: u64, new: u64 },
    /// Locks the waiter list.
    Lock,
    /// Lets go of it.
    Unlock,
    /// Takes every waiter off it.
    TakeWaiters,
    /// Puts a runner's waiter on it.
    AddWaiter(u8),
    /// Wakes a runner.
    Wake(u8),
    /// Sleeps until woken.
    Sleep,
}

impl Op {
    /// Whether it gives the same in every order with whatever other
    /// runners can do while `runner` makes it, so `runner` makes it at once:
    ///
    /// - an operation on `runner`'s own view (its refusals, its last
    ///   refusal past the limit, that need), which no other runner reaches;
    /// - taking or adding a waiter while `runner` holds the list's lock
    ///   (`lock`), as only the holder reaches the list;
    /// - reading the wakes under that lock, as only the holder counts them;
    /// - letting go of the lock, which only another runner's lock waits on,
    ///   and none can take it until then.
    ///
    /// `Violation::OutsideLock` checks that no runner counts the wakes or
    /// touches the list without the lock.
    pub fn reaches_no_other(self, runner: u8, lock: Option<u8>) -> bool {
        let own = |cell| matches!(cell, Cell::Refused(r) | Cell::Starved(r) | Cell::Need(r) if r == runner);
        let holds = lock == Some(runner);
        match self {
            Op::Load(Cell::Wakes) => holds,
            Op::Load(cell)
            | Op::Store(cell, _)
            | Op::FetchSub(cell, _)
            | Op::FetchAddOne(cell)
            | Op::CompareExchange { cell, .. } => own(cell),
            Op::TakeWaiters | Op::AddWaiter(_) | Op::Unlock => holds,
            Op::Lock | Op::Wake(_) | Op::Sleep => false,
        }
    }
}

/// What an operation returned.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Got {
    /// A count's value.
    Value(u64),
    /// A compare-exchange's result.
    Swapped(Result<u64, u64>),
    /// The waiters taken off the list.
    Taken(Vec<u8>),
    /// Nothing.
    Done,
}

/// Where a runner is in its rounds. `next` is the round it charges next.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Stage {
    /// Marks, takes its need, and when refused asks to be woken.
    Attempt { next: u8 },
    /// Asked to be woken, and sleeps until it is.
    Asleep { next: u8 },
    /// Holds `bytes` and gives them back; before its first operation the
    /// explorer may let it keep them for good instead. `freed` once they
    /// left the count.
    Releasing { next: u8, bytes: usize, freed: bool },
    /// Keeps `bytes` for good.
    Kept { bytes: usize },
    /// Every round done.
    Done,
    /// Ended on a need past the limit.
    Starved,
    /// The protocol panicked.
    Panicked,
}

/// A runner as the explorer knows it.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
struct RunnerState {
    stage: Stage,
    /// The operation its stage waits at, if it waits.
    waits: Option<Op>,
    /// The operations its stage made, and what each returned.
    made: Vec<(Op, Got)>,
    /// A wake reached its waiter, and it has not slept on it yet.
    woken: bool,
}

impl RunnerState {
    /// It holds its bytes and has made no operation of their release yet:
    /// it may still keep them for good.
    fn holds_untouched(&self) -> bool {
        matches!(self.stage, Stage::Releasing { freed: false, .. }) && self.made.is_empty()
    }

    /// The bytes it holds, a release counted until they leave the count.
    fn held(&self) -> usize {
        match self.stage {
            Stage::Kept { bytes }
            | Stage::Releasing {
                bytes,
                freed: false,
                ..
            } => bytes,
            _ => 0,
        }
    }
}

/// The counts, the list and the runners: everything that fixes what
/// happens from here.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Key {
    used: u64,
    wanted: u64,
    wakes: u64,
    /// Each view's refusals, last refusal past the limit, and its need.
    views: Vec<[u64; 3]>,
    /// The runner holding the waiter list's lock.
    lock: Option<u8>,
    /// The runners on the waiter list, in order.
    list: Vec<u8>,
    /// Whether a weak compare-exchange may still fail spuriously.
    spurious_left: bool,
    /// Whether a runner counted the wakes, or took or added a waiter,
    /// without the waiter list's lock, which the explorer's making those
    /// at once under the lock relies on never happening.
    outside_lock: bool,
    runners: Vec<RunnerState>,
}

/// What a counter's value is read against: the budget's wakes, or one
/// view's refusals, with the view's last refusal past the limit, which
/// holds a refusal count.
#[derive(Clone, Copy, PartialEq, Eq)]
enum Counter {
    Wakes,
    Refusals(u8),
}

impl Counter {
    /// The counter `cell` is, or holds a value of, if any, and whether it
    /// is the last refusal past the limit, where 0 means none.
    fn of(cell: Cell) -> Option<(Counter, bool)> {
        match cell {
            Cell::Wakes => Some((Counter::Wakes, false)),
            Cell::Refused(r) => Some((Counter::Refusals(r), false)),
            Cell::Starved(r) => Some((Counter::Refusals(r), true)),
            Cell::Used | Cell::Wanted | Cell::Need(_) => None,
        }
    }
}

impl Key {
    /// The key with each counter's values counted from the least of them.
    ///
    /// The protocol compares a counter's values only with each other: a
    /// view's refusals with the mark taken before a round (`!=`), its
    /// last refusal past the limit with that mark (`>`, with 0 for
    /// none), and the wakes with their mark (`!=`). Taking the least of a
    /// counter's values now and in the runners' marks off all of them
    /// keeps every comparison, so two states that differ only by that
    /// do the same from here. Without it, a runner woken in a loop counts
    /// a refusal each time round and the loop never comes back to a state
    /// already seen. A last refusal past the limit at or below the least
    /// compares as none does, and becomes 0.
    fn counted_from_least(&self) -> Key {
        let counters = std::iter::once(Counter::Wakes)
            .chain((0..self.views.len()).map(|r| Counter::Refusals(r as u8)));
        let mut key = self.clone();
        for counter in counters {
            let marks = self.runners.iter().flat_map(|runner| {
                runner
                    .made
                    .iter()
                    .filter_map(move |(op, got)| match (op, got) {
                        (Op::Load(cell) | Op::FetchAddOne(cell), Got::Value(value))
                            if Counter::of(*cell) == Some((counter, false)) =>
                        {
                            Some(*value)
                        }
                        _ => None,
                    })
            });
            let now = match counter {
                Counter::Wakes => self.wakes,
                Counter::Refusals(r) => self.views[usize::from(r)][0],
            };
            let least = marks.fold(now, u64::min);
            let from_least = |value: u64, starved: bool| {
                if starved {
                    value.saturating_sub(least)
                } else {
                    value - least
                }
            };
            let shift = |cell: Cell, value: &mut u64| {
                if let Some((of, starved)) = Counter::of(cell)
                    && of == counter
                {
                    *value = from_least(*value, starved);
                }
            };
            match counter {
                Counter::Wakes => key.wakes -= least,
                Counter::Refusals(r) => {
                    let view = &mut key.views[usize::from(r)];
                    view[0] -= least;
                    view[1] = from_least(view[1], true);
                }
            }
            for runner in &mut key.runners {
                let ops = runner
                    .made
                    .iter_mut()
                    .map(|(op, got)| (op, Some(got)))
                    .chain(runner.waits.as_mut().map(|op| (op, None)));
                for (op, got) in ops {
                    match op {
                        Op::Store(cell, value) => shift(*cell, value),
                        Op::Load(cell) | Op::FetchAddOne(cell) => {
                            if let Some(Got::Value(value)) = got {
                                shift(*cell, value);
                            }
                        }
                        _ => {}
                    }
                }
            }
        }
        key
    }

    fn get(&self, cell: Cell) -> u64 {
        match cell {
            Cell::Used => self.used,
            Cell::Wanted => self.wanted,
            Cell::Wakes => self.wakes,
            Cell::Refused(r) => self.views[usize::from(r)][0],
            Cell::Starved(r) => self.views[usize::from(r)][1],
            Cell::Need(r) => self.views[usize::from(r)][2],
        }
    }

    fn cell(&mut self, cell: Cell) -> &mut u64 {
        match cell {
            Cell::Used => &mut self.used,
            Cell::Wanted => &mut self.wanted,
            Cell::Wakes => &mut self.wakes,
            Cell::Refused(r) => &mut self.views[usize::from(r)][0],
            Cell::Starved(r) => &mut self.views[usize::from(r)][1],
            Cell::Need(r) => &mut self.views[usize::from(r)][2],
        }
    }
}

/// The key and the clock.
#[derive(Clone, Debug)]
pub struct State {
    key: Key,
    /// Releases so far.
    frees: u32,
}

impl StateKey for State {
    type Key = Key;
    type Clock = u32;

    /// The key with the counters' values taken from their least.
    fn key(&self) -> Key {
        self.key.counted_from_least()
    }

    /// The releases so far.
    fn clock(&self) -> u32 {
        self.frees
    }
}

/// Makes `op` for `me` on the plain counts.
fn perform(state: &mut State, me: u8, op: Op, spurious: bool) -> Got {
    let key = &mut state.key;
    match op {
        Op::Load(cell) => Got::Value(key.get(cell)),
        Op::Store(cell, value) => {
            *key.cell(cell) = value;
            Got::Done
        }
        Op::FetchSub(cell, value) => {
            let before = key.get(cell);
            *key.cell(cell) = before - value;
            if cell == Cell::Used {
                if let Stage::Releasing { freed, .. } = &mut key.runners[usize::from(me)].stage {
                    *freed = true;
                }
                state.frees += 1;
            }
            Got::Value(before)
        }
        Op::FetchAddOne(cell) => {
            if cell == Cell::Wakes && key.lock != Some(me) {
                key.outside_lock = true;
            }
            let before = key.get(cell);
            *key.cell(cell) = before + 1;
            Got::Value(before)
        }
        Op::CompareExchange { cell, current, new } => {
            let now = key.get(cell);
            if spurious && now == current {
                key.spurious_left = false;
                return Got::Swapped(Err(now));
            }
            if now != current {
                return Got::Swapped(Err(now));
            }
            *key.cell(cell) = new;
            Got::Swapped(Ok(current))
        }
        Op::Lock => {
            key.lock = Some(me);
            Got::Done
        }
        Op::Unlock => {
            key.lock = None;
            Got::Done
        }
        Op::TakeWaiters => {
            if key.lock != Some(me) {
                key.outside_lock = true;
            }
            Got::Taken(std::mem::take(&mut key.list))
        }
        Op::AddWaiter(runner) => {
            if key.lock != Some(me) {
                key.outside_lock = true;
            }
            if !key.list.contains(&runner) {
                key.list.push(runner);
            }
            Got::Done
        }
        Op::Wake(runner) => {
            key.runners[usize::from(runner)].woken = true;
            Got::Done
        }
        Op::Sleep => {
            key.runners[usize::from(me)].woken = false;
            Got::Done
        }
    }
}

/// The operations a stage already made, handed back in order as its code
/// runs again.
struct Script {
    made: Vec<(Op, Got)>,
    next: usize,
}

thread_local! {
    /// The script of the stage running on this thread.
    static SCRIPT: RefCell<Option<Script>> = const { RefCell::new(None) };
}

/// What a stage's code unwinds with when it reaches an operation it has
/// not made yet.
struct Reached(Op);

/// The result `op` returned when the stage made it, or, for an operation
/// the stage has not made yet, an unwind to where the explorer runs the
/// stage: the runner waits there.
fn op(op: Op) -> Got {
    let made = SCRIPT.with_borrow_mut(|script| {
        let script = script.as_mut().expect("a stage is running");
        let (made, got) = script.made.get(script.next)?.clone();
        assert_eq!(made, op, "a stage ran again differently");
        script.next += 1;
        Some(got)
    });
    made.unwrap_or_else(|| panic::resume_unwind(Box::new(Reached(op))))
}

fn value(got: Got) -> u64 {
    match got {
        Got::Value(value) => value,
        got => unreachable!("a count's operation returned {got:?}"),
    }
}

fn swapped(got: Got) -> Result<usize, usize> {
    match got {
        Got::Swapped(result) => result.map(as_usize).map_err(as_usize),
        got => unreachable!("a compare-exchange returned {got:?}"),
    }
}

fn as_usize(value: u64) -> usize {
    usize::try_from(value).expect("the counts here are small")
}

fn as_u64(value: usize) -> u64 {
    u64::try_from(value).expect("the counts here are small")
}

/// A count the explorer owns.
struct Plain(Cell);

impl Count for Plain {
    fn load(&self) -> usize {
        as_usize(value(op(Op::Load(self.0))))
    }

    fn store(&self, value: usize) {
        op(Op::Store(self.0, as_u64(value)));
    }

    fn fetch_sub(&self, value: usize) -> usize {
        as_usize(self::value(op(Op::FetchSub(self.0, as_u64(value)))))
    }

    fn compare_exchange_weak(&self, current: usize, new: usize) -> Result<usize, usize> {
        swapped(op(Op::CompareExchange {
            cell: self.0,
            current: as_u64(current),
            new: as_u64(new),
        }))
    }
}

impl Tally for Plain {
    fn load(&self) -> u64 {
        value(op(Op::Load(self.0)))
    }

    fn store(&self, value: u64) {
        op(Op::Store(self.0, value));
    }

    fn fetch_add_one(&self) -> u64 {
        value(op(Op::FetchAddOne(self.0)))
    }
}

/// A runner's waiter.
#[derive(Clone, Copy, PartialEq, Eq)]
struct WaiterOf(u8);

impl Wake for WaiterOf {
    fn wake(&self) {
        op(Op::Wake(self.0));
    }
}

/// The waiter list, locked.
struct Locked;

/// Waiters taken off the list: waking them wakes each, in order.
#[derive(Default)]
struct Taken(Vec<WaiterOf>);

impl Wake for Taken {
    fn wake(&self) {
        for waiter in &self.0 {
            waiter.wake();
        }
    }
}

impl Waiters for Locked {
    type Waiter = WaiterOf;
    type Taken = Taken;

    fn take(&mut self) -> Taken {
        match op(Op::TakeWaiters) {
            Got::Taken(runners) => Taken(runners.into_iter().map(WaiterOf).collect()),
            got => unreachable!("taking the waiters returned {got:?}"),
        }
    }

    fn add(&mut self, waiter: &WaiterOf) {
        op(Op::AddWaiter(waiter.0));
    }
}

impl Drop for Locked {
    fn drop(&mut self) {
        // A stage unwinding to the operation it waits at makes no more.
        if !std::thread::panicking() {
            op(Op::Unlock);
        }
    }
}

/// The budget's shared part, in the explorer's counts.
struct Budget {
    limit: usize,
    mutation: WakeMutation,
    used: Plain,
    wanted: Plain,
    wakes: Plain,
}

impl Shared for Budget {
    type Count = Plain;
    type Tally = Plain;
    type Waiter = WaiterOf;
    type Waiters<'a> = Locked;

    fn limit(&self) -> usize {
        self.limit
    }

    fn used(&self) -> &Plain {
        &self.used
    }

    fn wanted(&self) -> &Plain {
        &self.wanted
    }

    fn wakes(&self) -> &Plain {
        &self.wakes
    }

    fn lock(&self) -> Locked {
        op(Op::Lock);
        Locked
    }

    fn mutation(&self) -> WakeMutation {
        self.mutation
    }
}

/// A runner's view, in the explorer's counts.
struct View {
    refused: Plain,
    starved: Plain,
    need: Plain,
}

impl Record for View {
    type Count = Plain;
    type Tally = Plain;

    fn refused(&self) -> &Plain {
        &self.refused
    }

    fn starved(&self) -> &Plain {
        &self.starved
    }

    fn need(&self) -> &Plain {
        &self.need
    }
}

impl BudgetWake {
    /// Runs `me`'s stage from its start to its end, and returns the stage
    /// after it. Unwinds with [`Reached`] at an operation it has not made.
    fn stage(&self, me: u8, runner: Runner, stage: Stage) -> Stage {
        let budget = Budget {
            limit: self.case.limit(),
            mutation: self.mutation,
            used: Plain(Cell::Used),
            wanted: Plain(Cell::Wanted),
            wakes: Plain(Cell::Wakes),
        };
        let view = View {
            refused: Plain(Cell::Refused(me)),
            starved: Plain(Cell::Starved(me)),
            need: Plain(Cell::Need(me)),
        };
        let attempt_or_done = |next| {
            if next < runner.rounds {
                Stage::Attempt { next }
            } else {
                Stage::Done
            }
        };
        match stage {
            Stage::Attempt { next } => {
                let mark = budget_protocol::refusals(&budget, &view);
                let fits = budget_changes::exactly(runner.need);
                if let Some(bytes) =
                    budget_protocol::take_with(&budget, &view, runner.need, 0, fits)
                {
                    return Stage::Releasing {
                        next: next + 1,
                        bytes,
                        freed: false,
                    };
                }
                if budget_protocol::starved_since(&budget, &view, mark).is_some() {
                    return Stage::Starved;
                }
                budget_protocol::wake_when_freed(&budget, &view, &WaiterOf(me), mark);
                Stage::Asleep { next }
            }
            Stage::Asleep { next } => {
                op(Op::Sleep);
                Stage::Attempt { next }
            }
            Stage::Releasing { next, bytes, .. } => {
                budget_protocol::release(&budget, bytes);
                attempt_or_done(next)
            }
            Stage::Kept { .. } | Stage::Done | Stage::Starved | Stage::Panicked => stage,
        }
    }

    /// Runs `me` until it waits at an operation it has not made, or ends.
    fn advance(&self, state: &mut State, me: u8) {
        let runner = self.case.runners()[usize::from(me)];
        let at = usize::from(me);
        loop {
            let current = state.key.runners[at].stage;
            if matches!(
                current,
                Stage::Kept { .. } | Stage::Done | Stage::Starved | Stage::Panicked
            ) {
                state.key.runners[at].waits = None;
                return;
            }
            let made = std::mem::take(&mut state.key.runners[at].made);
            SCRIPT.set(Some(Script {
                made: made.clone(),
                next: 0,
            }));
            let ran = panic::catch_unwind(AssertUnwindSafe(|| self.stage(me, runner, current)));
            SCRIPT.set(None);
            let lock = state.key.lock;
            let runner_state = &mut state.key.runners[at];
            match ran {
                Ok(next) => {
                    runner_state.stage = next;
                    runner_state.waits = None;
                }
                Err(payload) => match payload.downcast::<Reached>() {
                    // An operation that gives the same in every order with
                    // the others' (`Op::reaches_no_other`) is made at once,
                    // with no choice of when.
                    Ok(reached)
                        if self.steps == Steps::Reduced && reached.0.reaches_no_other(me, lock) =>
                    {
                        let op = reached.0;
                        runner_state.made = made;
                        let got = perform(state, me, op, false);
                        state.key.runners[at].made.push((op, got));
                    }
                    Ok(reached) => {
                        runner_state.made = made;
                        runner_state.waits = Some(reached.0);
                        return;
                    }
                    Err(_) => {
                        runner_state.stage = Stage::Panicked;
                        runner_state.waits = None;
                        return;
                    }
                },
            }
        }
    }
}

/// What the explorer may do.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Choice {
    /// Lets a runner make the operation it waits at; a weak
    /// compare-exchange fails though the count holds the value expected
    /// if `spurious`.
    Step { runner: u8, spurious: bool },
    /// A holding runner keeps its bytes for good.
    Keep(u8),
}

/// What went wrong.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Violation {
    /// The bytes used are not what the runners hold.
    LostCharge { used: u64, held: u64 },
    /// The count passed the limit.
    OverLimit { used: u64, limit: usize },
    /// A runner whose need passes the limit is on the waiter list, or its
    /// need is the least refused need.
    StarvedWaits { runner: u8 },
    /// The protocol panicked on a runner.
    Panicked { runner: u8 },
    /// A runner counted the wakes, or took or added a waiter, without the
    /// waiter list's lock.
    OutsideLock,
}

/// The property a violation breaks, without its values.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Property {
    /// No charge lost or counted twice.
    NoLostCharge,
    /// The count within the limit.
    WithinLimit,
    /// A need past the limit never waits.
    StarvedNeverWaits,
    /// The protocol does not panic.
    NoPanic,
    /// The wakes and the list change only under the list's lock.
    UnderLock,
}

impl Violation {
    /// The property it breaks.
    pub fn property(&self) -> Property {
        match self {
            Violation::LostCharge { .. } => Property::NoLostCharge,
            Violation::OverLimit { .. } => Property::WithinLimit,
            Violation::StarvedWaits { .. } => Property::StarvedNeverWaits,
            Violation::Panicked { .. } => Property::NoPanic,
            Violation::OutsideLock => Property::UnderLock,
        }
    }
}

/// Where a run stops: the counts, the list and each runner's stage, what
/// it waits at and whether a wake waits for it, as the key has them, with
/// the counters taken from their least. What a runner's operations
/// returned on the way is left out; a stopped runner has none pending.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Ending {
    used: u64,
    wanted: u64,
    wakes: u64,
    views: Vec<[u64; 3]>,
    lock: Option<u8>,
    list: Vec<u8>,
    runners: Vec<(Stage, Option<Op>, bool)>,
}

impl BudgetWake {
    /// Every state where a run stops with no choice left, found by walking
    /// every state from the start, or `None` once more than `ceiling`
    /// states are seen. Comparing the endings of [`Steps::Every`] and
    /// [`Steps::Reduced`] shows the reduction drops orders, not outcomes.
    pub fn endings(&self, ceiling: usize) -> Option<HashSet<Ending>> {
        let mut seen = HashSet::new();
        let mut endings = HashSet::new();
        let mut stack = vec![self.start()];
        let mut choices = Vec::new();
        while let Some(state) = stack.pop() {
            let key = state.key();
            if !seen.insert(key.clone()) {
                continue;
            }
            if seen.len() > ceiling {
                return None;
            }
            choices.clear();
            self.choices(&state, &mut choices);
            if choices.is_empty() {
                endings.insert(Ending {
                    used: key.used,
                    wanted: key.wanted,
                    wakes: key.wakes,
                    views: key.views,
                    lock: key.lock,
                    list: key.list,
                    runners: key
                        .runners
                        .into_iter()
                        .map(|runner| (runner.stage, runner.waits, runner.woken))
                        .collect(),
                });
                continue;
            }
            for &choice in &choices {
                let mut next = state.clone();
                self.apply(&mut next, choice);
                stack.push(next);
            }
        }
        Some(endings)
    }
}

/// What a run that stops too early still owes.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Owed {
    /// A runner sleeps, not woken, while there is room for its need.
    LostWake,
}

impl BudgetWake {
    /// What `state` owes, if a runner sleeps there while its need fits.
    pub fn owed(&self, state: &State) -> Option<Owed> {
        let key = &state.key;
        let room = as_u64(self.case.limit()) - key.used;
        key.runners
            .iter()
            .zip(self.case.runners())
            .any(|(runner, spec)| {
                matches!(runner.stage, Stage::Asleep { .. })
                    && !runner.woken
                    && room >= as_u64(spec.need)
            })
            .then_some(Owed::LostWake)
    }
}

impl Model for BudgetWake {
    type State = State;
    type Choice = Choice;
    type Violation = Violation;

    fn start(&self) -> State {
        let runners = self.case.runners();
        let used: usize = runners.iter().map(|runner| runner.holding).sum();
        let mut state = State {
            key: Key {
                used: as_u64(used),
                wanted: 0,
                wakes: 0,
                views: vec![[0; 3]; runners.len()],
                lock: None,
                list: Vec::new(),
                spurious_left: self.spurious,
                outside_lock: false,
                runners: runners
                    .iter()
                    .map(|runner| RunnerState {
                        stage: match runner.holding {
                            0 if runner.rounds == 0 => Stage::Done,
                            0 => Stage::Attempt { next: 0 },
                            bytes => Stage::Releasing {
                                next: 0,
                                bytes,
                                freed: false,
                            },
                        },
                        waits: None,
                        made: Vec::new(),
                        woken: false,
                    })
                    .collect(),
            },
            frees: 0,
        };
        for me in (0..runners.len()).map(|me| u8::try_from(me).expect("a few runners")) {
            self.advance(&mut state, me);
        }
        state
    }

    fn choices(&self, state: &State, out: &mut Vec<Choice>) {
        let key = &state.key;
        if key
            .runners
            .iter()
            .any(|runner| runner.stage == Stage::Panicked)
        {
            return;
        }
        for (runner, me) in key.runners.iter().zip(0u8..) {
            let Some(op) = runner.waits else {
                continue;
            };
            let step = Choice::Step {
                runner: me,
                spurious: false,
            };
            if runner.holds_untouched() {
                out.push(Choice::Keep(me));
            }
            match op {
                Op::Lock if key.lock.is_some() => {}
                Op::Sleep if !runner.woken => {}
                Op::CompareExchange { cell, current, .. } => {
                    out.push(step);
                    if key.spurious_left && key.get(cell) == current {
                        out.push(Choice::Step {
                            runner: me,
                            spurious: true,
                        });
                    }
                }
                _ => out.push(step),
            }
        }
    }

    fn apply(&self, state: &mut State, choice: Choice) {
        match choice {
            Choice::Step { runner, spurious } => {
                let at = usize::from(runner);
                let op = state.key.runners[at]
                    .waits
                    .expect("only a waiting runner steps");
                let got = perform(state, runner, op, spurious);
                state.key.runners[at].made.push((op, got));
                self.advance(state, runner);
            }
            Choice::Keep(runner) => {
                let runner = &mut state.key.runners[usize::from(runner)];
                let (true, Stage::Releasing { bytes, .. }) =
                    (runner.holds_untouched(), runner.stage)
                else {
                    unreachable!("only a runner that has not begun its release keeps");
                };
                runner.stage = Stage::Kept { bytes };
                runner.waits = None;
                runner.made.clear();
            }
        }
    }

    fn check(&self, state: &State) -> Result<(), Violation> {
        let key = &state.key;
        for (runner, me) in key.runners.iter().zip(0u8..) {
            if runner.stage == Stage::Panicked {
                return Err(Violation::Panicked { runner: me });
            }
        }
        if key.outside_lock {
            return Err(Violation::OutsideLock);
        }
        let held = as_u64(key.runners.iter().map(RunnerState::held).sum());
        if key.used != held {
            return Err(Violation::LostCharge {
                used: key.used,
                held,
            });
        }
        let limit = self.case.limit();
        if key.used > as_u64(limit) {
            return Err(Violation::OverLimit {
                used: key.used,
                limit,
            });
        }
        for (runner, me) in self.case.runners().iter().zip(0u8..) {
            if runner.need > limit && (key.list.contains(&me) || key.wanted == as_u64(runner.need))
            {
                return Err(Violation::StarvedWaits { runner: me });
            }
        }
        Ok(())
    }

    /// Every runner is done, ended on its need, keeps its bytes, or
    /// sleeps with no room for its need. A runner asleep while its need
    /// fits is a lost wake.
    fn settled(&self, state: &State) -> bool {
        let key = &state.key;
        let room = as_u64(self.case.limit()) - key.used;
        key.runners
            .iter()
            .zip(self.case.runners())
            .all(|(runner, spec)| match runner.stage {
                Stage::Done | Stage::Starved | Stage::Kept { .. } => true,
                Stage::Asleep { .. } => !runner.woken && room < as_u64(spec.need),
                _ => false,
            })
    }

    fn copy(&self, state: &State) -> Option<State> {
        Some(state.clone())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A copy, which the explorer and the audit go on from, steps as the
    /// state replayed from the start, with every operation a step and with
    /// the reduction, and with a spurious failure.
    #[test]
    fn a_copy_steps_as_the_state_it_was_taken_from() {
        for steps in [Steps::Every, Steps::Reduced] {
            let model = BudgetWake {
                case: Case::ThreeRunners,
                mutation: WakeMutation::None,
                spurious: true,
                steps,
            };
            let compared = crate::copies_step_alike(&model, 5_000).expect("a copy steps apart");
            assert!(compared > 0, "some state was copied");
        }
    }
}
