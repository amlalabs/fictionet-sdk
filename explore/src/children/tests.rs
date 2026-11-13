use super::*;
use crate::{Bounds, Verdict, explore, replay};

const BOUNDS: Bounds = Bounds {
    states: 1_000_000,
    depth: 10_000,
};

fn choices(model: &ChildrenOverMux, state: &Connection) -> Vec<Choice> {
    let mut out = Vec::new();
    model.choices(state, &mut out);
    out
}

/// Takes the first choice that `pick` likes, else the first, until none is
/// left, checking every state on the way.
fn walk(model: &ChildrenOverMux, pick: impl Fn(&Choice) -> bool) -> Connection {
    let mut state = model.start();
    for _ in 0..10_000 {
        assert_eq!(model.check(&state), Ok(()));
        let options = choices(model, &state);
        let Some(&choice) = options.iter().find(|c| pick(c)).or(options.first()) else {
            return state;
        };
        model.apply(&mut state, choice);
    }
    panic!("the environment never ran out of moves");
}

/// Every setup holds in every state the explorer reaches.
#[test]
fn every_setup_holds() {
    for setup in Setup::ALL {
        let report = explore(&ChildrenOverMux::holds(setup), BOUNDS);
        assert!(
            matches!(report.verdict, Verdict::Holds),
            "{setup:?}: {report}"
        );
    }
}

/// The explorations reach what their properties are about, so none holds
/// for want of it: a slot used again by a later generation and a result
/// for the child that had it before, an opening past the limit refused, a
/// write split under one unit of credit, an event handed back while its
/// child's budget has no room and taken once it has, a child closed for a
/// full place, payload kept and let go of, and a control command taken
/// while a child's commands fill every place they may.
#[test]
fn the_explorations_reach_what_they_check() {
    // No room in the child's budget: its event goes back to the mux, and
    // goes in once the room is given back.
    let budget = ChildrenOverMux::holds(Setup::Budget);
    let mut state = budget.start();
    budget.apply(&mut state, Choice::Open);
    let id = state.mux.handed[0].0;
    budget.apply(&mut state, Choice::Take);
    budget.apply(&mut state, Choice::Press(id));
    budget.apply(&mut state, Choice::Send(id, Kind::Data));
    assert!(state.mux.held.is_some());
    assert!(state.driver.layer().waits_for_memory());
    assert_eq!(budget.check(&state), Ok(()));
    budget.apply(&mut state, Choice::Relieve(id));
    assert!(state.mux.held.is_none());
    assert_eq!(state.books[&id].accepted, 1);
    assert_eq!(budget.check(&state), Ok(()));

    // A slot reused: open, reset, open again in the same place, and a
    // result for the first child, which reaches nothing.
    let ids = ChildrenOverMux::holds(Setup::Ids);
    let mut state = ids.start();
    ids.apply(&mut state, Choice::Open);
    let first = state.mux.handed[0].0;
    ids.apply(&mut state, Choice::Reset(first));
    ids.apply(&mut state, Choice::Open);
    let (second, place) = state.mux.handed[1];
    assert_eq!(
        place, state.mux.handed[0].1,
        "the second child has the first one's slot"
    );
    assert_ne!(first, second);
    ids.apply(
        &mut state,
        Choice::Result {
            target: first,
            fails: false,
        },
    );
    assert_eq!(ids.check(&state), Ok(()));
    assert_eq!(state.script(second, |s| s.results), Some(0));

    // Past the limit: the second child is refused, and the mux told.
    let refuse = ChildrenOverMux::holds(Setup::Refuse);
    let mut state = refuse.start();
    refuse.apply(&mut state, Choice::Open);
    refuse.apply(&mut state, Choice::Open);
    let refused = state.mux.handed[1].0;
    assert!(!state.is_open(refused));
    assert!(state.mux.inbound.contains(&Op::Close { id: refused }));

    // A write of two bytes under one unit of credit goes in two.
    let large = walk(&ChildrenOverMux::holds(Setup::LargeCommand), |c| {
        matches!(c, Choice::Want(_, 2) | Choice::Credit(_) | Choice::Take)
    });
    let book = large.books.values().next().expect("a child opened");
    assert!(book.sent >= 2, "{book:?}");

    // More events than its place holds: the stuck child is refused, and
    // the mux was never held.
    let full = ChildrenOverMux::holds(Setup::RefuseFull);
    let mut state = full.start();
    full.apply(&mut state, Choice::Open);
    let id = state.mux.handed[0].0;
    full.apply(&mut state, Choice::Flood(id));
    assert!(!state.is_open(id));
    assert!(state.mux.held.is_none());
    assert_eq!(full.check(&state), Ok(()));

    // Payload kept, then let go of: the credit goes back.
    let ready = ChildrenOverMux::holds(Setup::Readiness);
    let mut state = ready.start();
    ready.apply(&mut state, Choice::Open);
    let id = state.mux.handed[0].0;
    ready.apply(&mut state, Choice::Take);
    ready.apply(&mut state, Choice::Send(id, Kind::Data));
    assert_eq!(state.script(id, |s| s.held.len()), Some(1));
    ready.apply(&mut state, Choice::Release(id));
    assert_eq!(
        state.books[&id].granted, 2,
        "the window and the byte let go of"
    );

    // Every place a child's commands may fill, and the control command
    // still taken.
    let queue = ChildrenOverMux::holds(Setup::Queue);
    let mut state = queue.start();
    queue.apply(&mut state, Choice::Open);
    let id = state.mux.handed[0].0;
    queue.apply(&mut state, Choice::Credit(id));
    queue.apply(&mut state, Choice::Control);
    assert!(!state.control, "the control command was taken");
    queue.apply(&mut state, Choice::TakeAll);
    // The child's writes stopped where they would take a kept place: the
    // window's first grant is in the queue before them.
    assert_eq!(state.books[&id].sent + 1, SEND_PLACES as u64);
    assert_eq!(queue.check(&state), Ok(()));
}

/// A safety control: the explorer finds a state that breaks `property`,
/// and the path to it, run again, reaches that state.
fn breaks(variant: Variant, property: Property) {
    let model = ChildrenOverMux::control(variant);
    let report = explore(&model, BOUNDS);
    let Verdict::Violated { path, violation } = &report.verdict else {
        panic!("{variant:?}: {report}");
    };
    assert_eq!(violation.property(), property, "{variant:?}: {report}");
    let state = replay(&model, path);
    assert_eq!(
        model.check(&state).map_err(|broken| broken.property()),
        Err(property)
    );
}

/// A liveness control: the explorer finds a deadlock, and the state the
/// path to it reaches, run again, has not met `property`.
fn stalls(variant: Variant, property: Property) {
    let model = ChildrenOverMux::control(variant);
    let report = explore(&model, BOUNDS);
    let Verdict::Deadlock { path } = &report.verdict else {
        panic!("{variant:?}: {report}");
    };
    let state = replay(&model, path);
    assert!(choices(&model, &state).is_empty());
    assert_eq!(model.unmet(&state), [property], "{variant:?}: {report}");
}

#[test]
fn a_mux_blind_to_generations_delivers_a_stale_close() {
    breaks(Variant::GenerationBlindMux, Property::NoStaleDelivery);
}

#[test]
fn results_keyed_by_slot_reach_the_successor() {
    breaks(Variant::SlotKeyedResults, Property::NoStaleDelivery);
}

#[test]
fn writes_that_say_they_are_free_overspend_the_credit() {
    breaks(Variant::FreeWrites, Property::CommandCredit);
}

#[test]
fn data_that_says_it_is_free_overruns_the_window() {
    breaks(Variant::FreeData, Property::EventCredit);
}

#[test]
fn a_runtime_that_polls_cancelled_work_polls_a_closed_child() {
    breaks(Variant::PollsCancelled, Property::NoCancelledPoll);
}

#[test]
fn a_runtime_that_forgets_cancelled_jobs_runs_past_its_limit() {
    breaks(Variant::ForgetsCancelledJobs, Property::BoundedJobs);
}

#[test]
fn a_runner_deaf_to_credit_leaves_a_command_behind() {
    stalls(Variant::DeafToCredit, Property::CommandsGo);
}

#[test]
fn a_runner_deaf_to_room_leaves_a_command_behind() {
    stalls(Variant::DeafToRoom, Property::CommandsGo);
}

#[test]
fn a_runner_deaf_to_releases_keeps_credit_back() {
    stalls(Variant::DeafToReleases, Property::CreditReturns);
}

#[test]
fn unmarked_completions_wait_behind_refused_data() {
    stalls(Variant::UnmarkedCompletions, Property::CompletionProgress);
}

#[test]
fn memory_held_for_good_holds_up_the_connection() {
    stalls(Variant::MemoryHeldForGood, Property::ConnectionProgress);
}
