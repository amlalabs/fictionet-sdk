//! Kani proofs over the world core. Compiled only under
//! `cargo kani -p fictionet`, as a child module of `src/world/mod.rs`, so
//! a harness can build an `Env` and read the core.

use std::task::Poll;
use std::time::Duration;

use super::budget::Want;
use super::core::{Core, Declared, SPAWNED};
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
    let mut core = Core::new(any_instant(), ROOM_SKIP_BOUND);
    let me = core.add_proc(None, None);
    let (mut state, mut spawned) = ((), Fifo::<(ProcId, ()), SPAWNED>::new());
    let mut declared = Declared::default();
    let mut env = Env::new(
        &mut core,
        &mut state,
        &mut spawned,
        &mut declared,
        me,
        false,
    );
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
    assert_eq!(declared.wake, kept);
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

/// `waiter`, refused a charge of `need`, waits for that room in its node,
/// as a step that was refused it declares.
fn waits_to_charge(core: &mut Core, waiter: ProcId, need: usize) {
    let node = core.budget_of(waiter).expect("the waiter is live");
    core.wait_room(waiter, Want::Charge, node, need);
}

/// The room harnesses' world: a node of `LIMIT` bytes under the root, a
/// proc whose own node is under it, which holds `HELD` there and waits
/// for `need` more, and a second proc whose own node is under the limited
/// node if `under`, and under the root if not. No charge has passed the
/// wait, so it holds no reservation. Returns the core and the second
/// proc.
fn waiting_beside(need: usize, under: bool) -> (Core, ProcId) {
    let mut core = Core::new(Instant::ZERO, ROOM_SKIP_BOUND);
    let limited = core.add_budget(None, LIMIT);
    let waiter = core.add_proc(None, Some(limited));
    let other = core.add_proc(None, under.then_some(limited));
    assert!(core.charge(waiter, HELD).is_some());
    assert!(core.charge(waiter, need).is_none());
    waits_to_charge(&mut core, waiter, need);
    assert_eq!(core.budgets.reservation(limited), None);
    assert!(core.budgets.waits_hold());
    (core, other)
}

/// The limit of the room harnesses' node.
const LIMIT: usize = 4;

/// What the waiter holds in it.
const HELD: usize = 3;

/// A proc that waits for room in the node, without the node's reservation,
/// holds back no charge: any charge by a second proc whose node is under
/// that node goes through exactly when it fits beside the bytes held.
#[kani::proof]
#[kani::unwind(5)]
fn an_unreserved_wait_allows_every_charge_that_fits() {
    let (mut core, other) = waiting_beside(LIMIT - HELD + 1, true);
    let bytes: usize = kani::any();
    assert_eq!(core.charge(other, bytes).is_some(), bytes <= LIMIT - HELD);
}

/// The reservation harnesses' world: the node of `LIMIT` bytes, with the
/// skip bound at 0, so that a wait holds the node's reservation as soon as
/// it waits. A second proc holds `HELD` there, and the first, refused the
/// byte more than is left, waits with the reservation. Returns the core,
/// the two procs, the second proc's charge, and the bytes the first waits
/// for.
fn reserved() -> (Core, ProcId, ProcId, Charge, usize) {
    let mut core = Core::new(Instant::ZERO, 0);
    let limited = core.add_budget(None, LIMIT);
    let waiter = core.add_proc(None, Some(limited));
    let other = core.add_proc(None, Some(limited));
    let held = core.charge(other, HELD).unwrap();
    let need = LIMIT - HELD + 1;
    assert!(core.charge(waiter, need).is_none());
    waits_to_charge(&mut core, waiter, need);
    assert_eq!(core.budgets.reservation(limited), Some(waiter));
    (core, waiter, other, held, need)
}

/// A wait that holds the node's reservation holds back every charge of
/// another proc that would eat into the room it needs: while the node has
/// less room than the wait needs, any charge of a byte or more by the
/// second proc is refused, and a charge of nothing goes through.
#[kani::proof]
#[kani::unwind(5)]
fn a_reservation_holds_back_every_charge_that_eats_into_its_room() {
    let (mut core, _, other, _held, _) = reserved();
    let bytes: usize = kani::any();
    assert_eq!(core.charge(other, bytes).is_some(), bytes == 0);
}

/// Once the room is given back, a charge of the second proc goes through
/// exactly when it leaves the reserved room free.
#[kani::proof]
#[kani::unwind(5)]
fn a_reservation_holds_back_exactly_the_charges_that_eat_into_its_room() {
    let (mut core, _, other, held, need) = reserved();
    core.release(held);
    let bytes: usize = kani::any();
    assert_eq!(core.charge(other, bytes).is_some(), bytes <= LIMIT - need);
}

/// And the waiter gets the room it waited for once it is given back.
#[kani::proof]
#[kani::unwind(5)]
fn a_reserved_wait_gets_its_room_once_it_is_given_back() {
    let (mut core, waiter, _, held, need) = reserved();
    core.release(held);
    assert!(core.charge(waiter, need).is_some());
    assert!(core.budgets.waits_hold());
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
/// never fit, reserves nothing. Any charge by a second proc whose node is
/// under the limited one goes through exactly when it fits.
#[kani::proof]
#[kani::unwind(5)]
fn a_charge_that_could_never_fit_holds_back_nothing() {
    let (mut core, other) = waiting_beside(LIMIT + 1, true);
    let bytes: usize = kani::any();
    assert_eq!(core.charge(other, bytes).is_some(), bytes <= LIMIT - HELD);
}
