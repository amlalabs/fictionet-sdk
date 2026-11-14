//! A lab's clock under a task that never waits.
//!
//! A lab moves its clock only when every task waits. A task that wakes
//! itself on every poll never waits, so the clock never moves, and a task
//! sleeping beside it never wakes. Nothing in a lab can stop that: it is a
//! program that does not let time pass, as a loop that never ends is a
//! program that does not halt. [`Task::Spins`] is that task, and the
//! explorer must report a cycle with the clock still. It is a control that
//! fails for good: a lab that ever stops a spinning task, or an explorer
//! that stops seeing one, makes it pass, and the check fails.
//!
//! [`Task::Sleeps`] is the same world with a task that sleeps instead, and
//! there the explorer must find that every property holds. [`Task::Hangs`]
//! waits for something that never comes, so the lab stalls, and the
//! explorer must report a deadlock: the second control.
//!
//! [`Task::Claims`] drives a layer stack whose one layer reports a change
//! from every advance and moves nothing, and runs the stack again at once
//! while the driver says its allowance ran out, as a runner does. Left
//! alone, it is [`Task::Spins`] by another road. The driver ends the stack
//! at its first advance, the task ends there, and the lab
//! ends: the explorer must find that every property holds, and a driver
//! that stops checking makes it report a cycle with the clock still.

use std::convert::Infallible;
use std::future::poll_fn;
use std::sync::{Arc, Mutex, MutexGuard};
use std::task::Poll;

use fictionet::stdlib::layer::{Admit, Budget, Driver, DriverError, Env, Layer, Top};
use fictionet::time::{Instant, ms};
use fictionet::{Cx, Seed};

use crate::lab::{LabRun, LabState};
use crate::{Model, StateKey};

/// The task the lab runs beside one that sleeps for 1 ms.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Task {
    /// Wakes itself on every poll, and never ends.
    Spins,
    /// Sleeps 1 ms twice, then ends.
    Sleeps,
    /// Waits for something that never comes, and never ends. Once the
    /// sleeper has woken, nothing is due, and the lab stalls: a control the
    /// explorer must report as a deadlock.
    Hangs,
    /// Runs a stack whose layer claims a change with nothing moved, again
    /// at once while its allowance runs out, and ends once the driver
    /// stops it.
    Claims,
}

/// A layer whose every advance reports a change, with no input taken and
/// no output made.
struct Claims;

impl Layer for Claims {
    type Lower = Top;
    type Upper = Top;
    type Report = ();
    type Timer = ();
    type Work = ();
    type Done = ();
    type Error = Infallible;

    fn on_event(
        &mut self,
        _: &mut Env<'_, ()>,
        e: Infallible,
    ) -> Result<Admit<Infallible>, Infallible> {
        match e {}
    }

    fn on_command(
        &mut self,
        _: &mut Env<'_, ()>,
        c: Infallible,
    ) -> Result<Admit<Infallible>, Infallible> {
        match c {}
    }

    fn advance(&mut self, _: &mut Env<'_, ()>) -> Result<bool, Infallible> {
        Ok(true)
    }

    fn take_command(&mut self, _: &mut Env<'_, ()>) -> Option<Infallible> {
        None
    }

    fn take_event(
        &mut self,
        _env: &mut fictionet::stdlib::layer::Env<'_, Self::Report, Self::Timer>,
    ) -> Option<Infallible> {
        None
    }
}

/// A lab of the world's root task, the [`Task`], and a task that sleeps.
pub struct LabClock {
    /// The task under test.
    pub task: Task,
}

/// The one choice: let the lab take its next turn.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Turn;

/// A lab of this world, between two turns.
pub struct Lab {
    run: LabRun,
    seen: Arc<Mutex<Seen>>,
}

/// What the world's tasks did, as the explorer reads it.
#[derive(Default)]
struct Seen {
    /// What ran in the last turn.
    ran: Ran,
    /// How many times the task under test has slept.
    slept: u8,
    /// The sleeper woke.
    woke: bool,
    /// The driver stopped the stack of [`Task::Claims`].
    stopped: bool,
    /// The world's context, for its clock.
    fcx: Option<Cx>,
}

/// Which tasks ran in a turn.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct Ran {
    /// The world's root task.
    root: bool,
    /// The task under test.
    task: bool,
    /// The sleeper.
    sleeper: bool,
}

/// What a state of the lab means.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Key {
    lab: LabState,
    ran: Ran,
    slept: u8,
    woke: bool,
    stopped: bool,
}

fn lock(seen: &Mutex<Seen>) -> MutexGuard<'_, Seen> {
    seen.lock().unwrap_or_else(|poisoned| poisoned.into_inner())
}

impl StateKey for Lab {
    type Key = Key;
    type Clock = Instant;

    fn key(&self) -> Key {
        let seen = lock(&self.seen);
        Key {
            lab: self.run.state(),
            ran: seen.ran,
            slept: seen.slept,
            woke: seen.woke,
            stopped: seen.stopped,
        }
    }

    fn clock(&self) -> Instant {
        lock(&self.seen).fcx.as_ref().map_or(Instant::ZERO, Cx::now)
    }
}

impl Model for LabClock {
    type State = Lab;
    type Choice = Turn;
    type Violation = Infallible;

    fn start(&self) -> Lab {
        let seen = Arc::new(Mutex::new(Seen::default()));
        let task = self.task;
        let world = {
            let seen = seen.clone();
            move |fcx: Cx| async move {
                {
                    let mut s = lock(&seen);
                    s.ran.root = true;
                    s.fcx = Some(fcx.clone());
                }
                let shared = seen.clone();
                fcx.spawn(move |fcx| async move {
                    match task {
                        Task::Spins => {
                            poll_fn(|cx| {
                                lock(&shared).ran.task = true;
                                cx.waker().wake_by_ref();
                                Poll::<()>::Pending
                            })
                            .await
                        }
                        Task::Sleeps => {
                            for _ in 0..2 {
                                lock(&shared).ran.task = true;
                                fcx.sleep(ms(1)).await?;
                                lock(&shared).slept += 1;
                            }
                        }
                        Task::Hangs => {
                            poll_fn(|_| {
                                lock(&shared).ran.task = true;
                                Poll::<()>::Pending
                            })
                            .await
                        }
                        Task::Claims => {
                            let mut driver = Driver::new(
                                Claims,
                                fictionet::Stream::new(Seed::from_u64(0)),
                                Budget::unlimited(),
                                fcx.now(),
                            );
                            let mut owner = fictionet::TaskWorks::<()>::new(&fcx);
                            poll_fn(|cx| {
                                lock(&shared).ran.task = true;
                                match owner.enter(|env| driver.run(env.room())) {
                                    // The driver ended the stack.
                                    Err(DriverError::Unmoved { .. }) => {
                                        lock(&shared).stopped = true;
                                        Poll::Ready(())
                                    }
                                    Ok(_) if driver.exhausted() => {
                                        cx.waker().wake_by_ref();
                                        Poll::Pending
                                    }
                                    Ok(_) => Poll::Ready(()),
                                    Err(error) => {
                                        panic!("the stack ended for another reason: {error}")
                                    }
                                }
                            })
                            .await
                        }
                    }
                    Ok(())
                });
                let shared = seen.clone();
                fcx.spawn(move |fcx| async move {
                    lock(&shared).ran.sleeper = true;
                    fcx.sleep(ms(1)).await?;
                    let mut s = lock(&shared);
                    s.ran.sleeper = true;
                    s.woke = true;
                    Ok(())
                });
                Ok(())
            }
        };
        Lab {
            run: LabRun::new(Seed::from_u64(0), world),
            seen,
        }
    }

    fn choices(&self, state: &Lab, out: &mut Vec<Turn>) {
        if state.run.state() == LabState::Running {
            out.push(Turn);
        }
    }

    fn apply(&self, state: &mut Lab, Turn: Turn) {
        lock(&state.seen).ran = Ran::default();
        state.run.turn();
    }

    fn check(&self, _: &Lab) -> Result<(), Infallible> {
        Ok(())
    }

    /// Every task of this world ends, so only a lab that ended is settled.
    /// A lab that stalled left a task waiting with nothing due to wake it,
    /// and the explorer reports that as a deadlock.
    fn settled(&self, state: &Lab) -> bool {
        state.run.state() == LabState::Ended
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Bounds, Verdict, explore, replay};

    const BOUNDS: Bounds = Bounds {
        states: 10_000,
        depth: 10_000,
    };

    /// The control: the explorer reports the spinning task's cycle, and
    /// the cycle it reports goes round in the real lab with the clock
    /// still, while the sleeper never wakes.
    #[test]
    fn a_task_that_wakes_itself_keeps_the_clock_still() {
        let model = LabClock { task: Task::Spins };
        let report = explore(&model, BOUNDS);
        let Verdict::ClockStill { path, cycle } = &report.verdict else {
            panic!("{report}");
        };
        let mut lab = replay(&model, path);
        let (key, clock) = (lab.key(), lab.clock());
        for _ in 0..3 {
            for &choice in cycle {
                model.apply(&mut lab, choice);
            }
            assert_eq!(lab.key(), key);
            assert_eq!(lab.clock(), clock);
        }
        assert!(!lock(&lab.seen).woke, "the sleeper never wakes");
    }

    /// The same world with a task that sleeps lets time pass, and ends.
    #[test]
    fn a_task_that_sleeps_lets_the_clock_move() {
        let model = LabClock { task: Task::Sleeps };
        let report = explore(&model, BOUNDS);
        assert!(matches!(report.verdict, Verdict::Holds), "{report}");
        let mut lab = model.start();
        while lab.run.state() == LabState::Running {
            model.apply(&mut lab, Turn);
        }
        assert_eq!(lab.run.state(), LabState::Ended);
        assert!(lock(&lab.seen).woke);
        assert_eq!(lab.clock(), Instant::ZERO + ms(2));
    }

    /// A stack whose layer claims a change with nothing moved is stopped by
    /// the driver, so its task ends, the sleeper wakes, and the lab ends.
    #[test]
    fn a_stack_that_claims_a_change_for_nothing_is_stopped() {
        let model = LabClock { task: Task::Claims };
        let report = explore(&model, BOUNDS);
        assert!(matches!(report.verdict, Verdict::Holds), "{report}");
        let mut lab = model.start();
        while lab.run.state() == LabState::Running {
            model.apply(&mut lab, Turn);
        }
        assert_eq!(lab.run.state(), LabState::Ended);
        let seen = lock(&lab.seen);
        assert!(seen.stopped, "the driver stopped the stack");
        assert!(seen.woke);
    }

    /// The control for a stall: a task that waits for nothing leaves the
    /// lab stalled once the sleeper has woken, and the explorer reports a
    /// deadlock there.
    #[test]
    fn a_task_that_waits_for_nothing_stalls_the_lab() {
        let model = LabClock { task: Task::Hangs };
        let report = explore(&model, BOUNDS);
        let Verdict::Deadlock { path } = &report.verdict else {
            panic!("{report}");
        };
        let lab = replay(&model, path);
        assert_eq!(lab.run.state(), LabState::Stalled);
        assert!(lock(&lab.seen).woke);
    }
}
