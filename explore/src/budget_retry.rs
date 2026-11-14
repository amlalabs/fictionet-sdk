//! A budget's compare-and-swap retry under two threads.
//!
//! Every read-modify-write of a budget's counts goes through the real
//! [`Retry`] from `fictionet-buf`, a machine that takes one atomic step at
//! a time: a load, or a compare-exchange. Here two of them step on one
//! shared plain count, each applying one of the real changes a budget
//! makes ([`budget_changes`]). In every state the explorer chooses which
//! unfinished thread takes its next step, so every order of their loads
//! and compare-exchanges is tried.
//!
//! Beside the count runs the value it should hold: the start, with each
//! update that returned `Ok` applied to it in the order they returned. For
//! takes, that is the start plus every take that returned `Ok`, as each
//! taker counts what it took from the value it was handed back. On every
//! state:
//!
//! - the count is that value: no update was lost or counted twice;
//! - an update that returned `Ok` was handed back the value the count held
//!   when it swapped;
//! - an update that returned `Err` was handed back a value its change
//!   refuses;
//! - takes keep the count within the limit.
//!
//! Every run ends with both threads done, which the explorer checks as an
//! eventuality.
//!
//! Production's compare-exchange is the weak one, which may fail though
//! the count holds the value expected. Each case also runs on a count
//! whose weak compare-exchange fails that way once, at whichever step the
//! explorer chooses, and must hold there too.
//!
//! The control is a count whose compare-exchange is a plain store that
//! ignores the value expected: a load then a store. Two threads that both
//! read before either stores lose one update, and the exploration must
//! find it.

use std::cell::Cell;
use std::ops::ControlFlow;

use fictionet_buf::{Count, Retry, budget_changes};

use crate::{Model, StateKey};

/// Two retries on one count, applying the changes `case` names, over the
/// count `swap` says.
pub struct BudgetRetry {
    /// The start and the two threads' changes.
    pub case: Case,
    /// How the count's compare-exchange works.
    pub swap: Swap,
}

/// What the two threads do, and where the count starts.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Case {
    /// Two takes of exact sizes that both fit under the limit.
    BothFit,
    /// Two takes of exact sizes of which only one fits.
    OneFits,
    /// Two takes of ranges, which fit in full, in part or not at all,
    /// depending on which goes first.
    Ranges,
    /// Two refused charges noting their needs on the least need noted.
    Needs,
    /// A refused charge noting its need while a release asks whether it
    /// meets the least need noted.
    NoteAndMeet,
}

/// The limit the takes share.
const LIMIT: usize = 8;

impl Case {
    /// Every case.
    pub const ALL: [Case; 5] = [
        Case::BothFit,
        Case::OneFits,
        Case::Ranges,
        Case::Needs,
        Case::NoteAndMeet,
    ];

    /// The count's value at the start.
    fn start(self) -> usize {
        match self {
            Case::BothFit | Case::Ranges => 1,
            Case::OneFits => 2,
            Case::Needs => 0,
            Case::NoteAndMeet => 4,
        }
    }

    /// The two threads' changes.
    fn changes(self) -> [Change; 2] {
        match self {
            Case::BothFit => [Change::Exactly(3), Change::Exactly(2)],
            Case::OneFits => [Change::Exactly(4), Change::Exactly(3)],
            Case::Ranges => [Change::Within(2, 5), Change::Within(3, 4)],
            Case::Needs => [Change::NoteNeed(5), Change::NoteNeed(3)],
            Case::NoteAndMeet => [Change::NoteNeed(2), Change::MeetNeed(3)],
        }
    }

    /// The limit, for cases of takes.
    fn limit(self) -> Option<usize> {
        match self {
            Case::BothFit | Case::OneFits | Case::Ranges => Some(LIMIT),
            Case::Needs | Case::NoteAndMeet => None,
        }
    }
}

/// One of the changes a budget makes, by the function that makes it.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Change {
    /// A take of exactly these bytes under [`LIMIT`].
    Exactly(usize),
    /// A take of as much of this range as fits under [`LIMIT`].
    Within(usize, usize),
    /// A refused charge noting that it needs this much.
    NoteNeed(usize),
    /// A release that leaves this much room.
    MeetNeed(usize),
}

impl Change {
    /// What the change makes of `value`, through the budget's own change.
    fn of(self, value: usize) -> Option<usize> {
        match self {
            Change::Exactly(bytes) => {
                budget_changes::take(LIMIT, budget_changes::exactly(bytes))(value)
            }
            Change::Within(least, most) => {
                budget_changes::take(LIMIT, budget_changes::within(least..=most))(value)
            }
            Change::NoteNeed(need) => budget_changes::note_need(need)(value),
            Change::MeetNeed(room) => budget_changes::meet_need(room)(value),
        }
    }
}

/// How the count's compare-exchange works.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Swap {
    /// A real compare-exchange: it swaps only when the count holds the
    /// value expected.
    CompareExchange,
    /// A real compare-exchange whose weak form fails once, at a step the
    /// explorer chooses, while the count holds the value expected, as the
    /// weak compare-exchange production uses may.
    SpuriousOnce,
    /// The control: a plain store that ignores the value expected.
    BlindStore,
}

/// A plain count shared by the two threads, with its compare-exchange as
/// `swap` says.
struct Plain<'a> {
    value: &'a Cell<usize>,
    swap: Swap,
    /// The weak compare-exchange of this step fails, whatever the value.
    fail: bool,
    /// Set when it did.
    failed: &'a Cell<bool>,
}

impl Count for Plain<'_> {
    fn load(&self) -> usize {
        self.value.get()
    }

    fn store(&self, value: usize) {
        self.value.set(value);
    }

    fn fetch_sub(&self, value: usize) -> usize {
        self.value.replace(self.value.get() - value)
    }

    fn compare_exchange_weak(&self, current: usize, new: usize) -> Result<usize, usize> {
        if self.fail {
            self.failed.set(true);
            return Err(self.value.get());
        }
        match self.swap {
            Swap::CompareExchange | Swap::SpuriousOnce => {
                let now = self.value.get();
                if now != current {
                    return Err(now);
                }
                self.value.set(new);
                Ok(current)
            }
            Swap::BlindStore => {
                self.value.set(new);
                Ok(current)
            }
        }
    }
}

/// One of the two threads.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Thread {
    /// Still stepping, at this point.
    Running(Retry),
    /// Done, with what its update returned.
    Done(Result<usize, usize>),
}

/// Which thread takes the next step.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Turn {
    /// The first thread.
    First,
    /// The second thread.
    Second,
}

/// One step: which thread takes it, and whether a weak compare-exchange it
/// makes fails though the count holds the value expected.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Step {
    /// The thread that steps.
    pub turn: Turn,
    /// Its weak compare-exchange fails, if it makes one.
    pub spurious: bool,
}

impl Turn {
    fn index(self) -> usize {
        match self {
            Turn::First => 0,
            Turn::Second => 1,
        }
    }
}

/// What went wrong.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Violation {
    /// The count is not what the updates that returned `Ok`, applied one
    /// after another to the start, make of it: an update was lost, or
    /// counted twice.
    LostUpdate { count: usize, expected: usize },
    /// An update returned `Ok` with a value the count did not hold when it
    /// swapped.
    StaleResult {
        thread: usize,
        returned: usize,
        count: usize,
    },
    /// An update returned `Err` with a value its change does not refuse.
    WrongRefusal { thread: usize, returned: usize },
    /// Takes left the count past the limit.
    OverLimit { count: usize, limit: usize },
}

/// The property a violation breaks, without its values.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Property {
    /// Every update counted once.
    NoLostUpdate,
    /// `Ok` hands back the value swapped out.
    FreshResult,
    /// `Err` only when the change refuses.
    RightRefusal,
    /// Takes stay within the limit.
    WithinLimit,
}

impl Violation {
    /// The property it breaks.
    pub fn property(&self) -> Property {
        match self {
            Violation::LostUpdate { .. } => Property::NoLostUpdate,
            Violation::StaleResult { .. } => Property::FreshResult,
            Violation::WrongRefusal { .. } => Property::RightRefusal,
            Violation::OverLimit { .. } => Property::WithinLimit,
        }
    }
}

/// The count, the two threads, and the value the count should hold.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Key {
    count: usize,
    threads: [Thread; 2],
    /// The start with each update that returned `Ok` applied in turn.
    expected: usize,
    /// What a step got wrong, if anything.
    fault: Option<Violation>,
    /// Whether a weak compare-exchange may still fail spuriously.
    spurious_left: bool,
}

/// A key and the number of steps taken to reach it.
#[derive(Clone, Debug)]
pub struct State {
    key: Key,
    steps: u8,
}

impl StateKey for State {
    type Key = Key;
    type Clock = u8;

    fn key(&self) -> Key {
        self.key
    }

    /// The steps taken: every step moves it, so no path comes back round.
    fn clock(&self) -> u8 {
        self.steps
    }
}

impl Model for BudgetRetry {
    type State = State;
    type Choice = Step;
    type Violation = Violation;

    fn start(&self) -> State {
        let start = self.case.start();
        State {
            key: Key {
                count: start,
                threads: [Thread::Running(Retry::Unread); 2],
                expected: start,
                fault: None,
                spurious_left: self.swap == Swap::SpuriousOnce,
            },
            steps: 0,
        }
    }

    fn choices(&self, state: &State, out: &mut Vec<Step>) {
        if state.key.fault.is_some() {
            return;
        }
        for turn in [Turn::First, Turn::Second] {
            let Thread::Running(retry) = state.key.threads[turn.index()] else {
                continue;
            };
            out.push(Step {
                turn,
                spurious: false,
            });
            // A thread with a value read compares and exchanges next, if
            // its change makes a new value.
            if state.key.spurious_left && matches!(retry, Retry::Read(_)) {
                out.push(Step {
                    turn,
                    spurious: true,
                });
            }
        }
    }

    fn apply(&self, state: &mut State, step: Step) {
        state.steps += 1;
        let thread = step.turn.index();
        let Thread::Running(retry) = state.key.threads[thread] else {
            unreachable!("only a running thread is chosen");
        };
        let change = self.case.changes()[thread];
        let before = state.key.count;
        let value = Cell::new(before);
        let failed = Cell::new(false);
        let count = Plain {
            value: &value,
            swap: self.swap,
            fail: step.spurious,
            failed: &failed,
        };
        let stepped = retry.step(&count, |value| change.of(value));
        if failed.get() {
            state.key.spurious_left = false;
        }
        state.key.count = value.get();
        state.key.threads[thread] = match stepped {
            ControlFlow::Continue(retry) => Thread::Running(retry),
            ControlFlow::Break(result) => Thread::Done(result),
        };
        let ControlFlow::Break(result) = stepped else {
            return;
        };
        let fault = match result {
            Ok(returned) => {
                let expected = &mut state.key.expected;
                *expected = change.of(*expected).unwrap_or(*expected);
                (returned != before).then_some(Violation::StaleResult {
                    thread,
                    returned,
                    count: before,
                })
            }
            Err(returned) => change
                .of(returned)
                .is_some()
                .then_some(Violation::WrongRefusal { thread, returned }),
        };
        state.key.fault = state.key.fault.or(fault);
    }

    fn check(&self, state: &State) -> Result<(), Violation> {
        let Key {
            count,
            expected,
            fault,
            ..
        } = state.key;
        if count != expected {
            return Err(Violation::LostUpdate { count, expected });
        }
        if let Some(fault) = fault {
            return Err(fault);
        }
        if let Some(limit) = self.case.limit()
            && count > limit
        {
            return Err(Violation::OverLimit { count, limit });
        }
        Ok(())
    }

    fn settled(&self, state: &State) -> bool {
        self.eventually(state)
    }

    /// Both threads are done.
    fn eventually(&self, state: &State) -> bool {
        state
            .key
            .threads
            .iter()
            .all(|thread| matches!(thread, Thread::Done(_)))
    }

    fn copy(&self, state: &State) -> Option<State> {
        Some(state.clone())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// A copy, which the explorer and the audit go on from, steps as the
    /// state replayed from the start, in every case and on every count.
    #[test]
    fn a_copy_steps_as_the_state_it_was_taken_from() {
        for case in Case::ALL {
            for swap in [Swap::CompareExchange, Swap::SpuriousOnce, Swap::BlindStore] {
                let compared = crate::copies_step_alike(&BudgetRetry { case, swap }, 1_000)
                    .expect("a copy steps apart");
                assert!(compared > 0, "some state was copied");
            }
        }
    }
}
