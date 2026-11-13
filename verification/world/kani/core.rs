//! Kani proofs over the world core. Compiled only under
//! `cargo kani -p fictionet`, as a child module of `src/world/mod.rs`, so
//! a harness can build an `Env` and read the core.

use std::time::Duration;

use super::core::{Core, SPAWNED};
use super::*;
use fictionet_buf::Fifo;

/// Any time the clock can hold: whole seconds and the nanoseconds within
/// one.
fn any_instant() -> Instant {
    let nanos = kani::any_where(|nanos: &u32| *nanos < 1_000_000_000);
    Instant::from_since_start(Duration::new(kani::any(), nanos))
}

/// For any time now and any two wake times asked for in one step,
/// `wake_at` refuses each that is not later than now, naming the time
/// asked for and now, and accepts each that is, and the step's wake is
/// the earlier of those it accepted.
#[kani::proof]
#[kani::unwind(4)]
fn wake_at_refuses_a_time_not_after_now_and_keeps_the_earliest() {
    let mut core = Core::new();
    core.now = any_instant();
    let me = core.add_proc(None, None);
    let (mut state, mut spawned) = ((), Fifo::<(ProcId, ()), SPAWNED>::new());
    let mut env = Env::new(&mut core, &mut state, &mut spawned, me, false);
    let now = env.now();
    let (first, second) = (any_instant(), any_instant());
    wakes_at(&mut env, first);
    wakes_at(&mut env, second);
    let kept = match (first > now, second > now) {
        (true, true) => Some(first.min(second)),
        (true, false) => Some(first),
        (false, true) => Some(second),
        (false, false) => None,
    };
    assert_eq!(env.finish().wake, kept);
}

/// Asks `env` to wake at `at`: accepted exactly when `at` is later than
/// now, and refused naming `at` and now otherwise.
fn wakes_at(env: &mut Env<'_, (), ()>, at: Instant) {
    let now = env.now();
    match env.wake_at(at) {
        Ok(()) => assert!(at > now),
        Err(refused) => {
            assert!(at <= now);
            assert_eq!(refused, NotAfterNow { at, now });
        }
    }
}

/// A proc that, in its one step, asks for the wake time the solver picks,
/// if any, and is done or not as the solver picks.
struct Chosen {
    wake: Option<Instant>,
    done: bool,
}

impl Step<(), Chosen> for Chosen {
    type Output = ();

    fn step(&mut self, env: &mut Env<'_, (), Chosen>) -> Poll<()> {
        if let Some(at) = self.wake {
            // A refused time is one that has come: nothing to wait for.
            let _ = env.wake_at(at);
        }
        if self.done {
            Poll::Ready(())
        } else {
            Poll::Pending
        }
    }
}

/// One proc, stepped once at any time: when `World::step` returns, it
/// returned `Ok`, nothing is ready, and the deadline is none or later
/// than the time of the step. The proc retired if it was done, and
/// otherwise its deadline is the time it asked for if that was later.
#[kani::proof]
#[kani::unwind(5)]
fn one_step_of_one_proc_keeps_the_step_guarantee() {
    let wake = if kani::any() {
        Some(any_instant())
    } else {
        None
    };
    let done = kani::any();
    let mut world: World<(), Chosen> = World::new(());
    world.spawn(None, Chosen { wake, done });
    let now = any_instant();
    assert!(world.step(now).is_ok());
    assert!(world.core.ready.is_empty());
    assert!(world.deadline().is_none_or(|at| at > now));
    if done {
        assert_eq!((world.live(), world.deadline()), (0, None));
    } else {
        assert_eq!(world.live(), 1);
        assert_eq!(world.deadline(), wake.filter(|&at| at > now));
    }
}

/// The room harnesses' world: a node of `LIMIT` bytes under the root, a
/// proc whose own node is under it, which holds `HELD` there and waits
/// for `need` more, and a second proc whose own node is under the limited
/// node if `under`, and under the root if not. Returns the core and the
/// second proc.
fn waiting_beside(need: usize, under: bool) -> (Core, ProcId) {
    let mut core = Core::new();
    let limited = core.add_budget(None, LIMIT);
    let waiter = core.add_proc(None, Some(limited));
    let other = core.add_proc(None, under.then_some(limited));
    assert!(core.charge(waiter, HELD).is_some());
    assert!(core.charge(waiter, need).is_none());
    core.wait_room(waiter, need, false);
    (core, other)
}

/// The limit of the room harnesses' node.
const LIMIT: usize = 4;

/// What the waiter holds in it.
const HELD: usize = 3;

/// A proc refused a charge that could fit in the node's whole limit waits
/// in its line, and holds back every charge that needs room in that node,
/// however small: any charge by a second proc whose node is under it is
/// refused.
#[kani::proof]
#[kani::unwind(5)]
fn a_wait_for_room_holds_back_every_charge_through_its_node() {
    let (mut core, other) = waiting_beside(LIMIT - HELD + 1, true);
    assert!(core.charge(other, kani::any()).is_none());
}

/// It holds back no charge that does not need room in that node: any
/// charge by a second proc whose node is under the root alone goes
/// through exactly when it fits there, beside what the waiter holds.
#[kani::proof]
#[kani::unwind(5)]
fn a_wait_for_room_holds_back_no_charge_through_other_nodes() {
    let (mut core, other) = waiting_beside(LIMIT - HELD + 1, false);
    let bytes: usize = kani::any();
    assert_eq!(
        core.charge(other, bytes).is_some(),
        bytes <= usize::MAX - HELD
    );
}

/// A proc refused a charge larger than the node's whole limit, which could
/// never fit, stands in no line and holds back nothing: any charge by a
/// second proc whose node is under the limited one goes through exactly
/// when it fits.
#[kani::proof]
#[kani::unwind(5)]
fn a_charge_that_could_never_fit_holds_back_nothing() {
    let (mut core, other) = waiting_beside(LIMIT + 1, true);
    let bytes: usize = kani::any();
    assert_eq!(core.charge(other, bytes).is_some(), bytes <= LIMIT - HELD);
}
