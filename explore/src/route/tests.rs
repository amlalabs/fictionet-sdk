use super::*;
use crate::{Bounds, Verdict, explore, replay};

const BOUNDS: Bounds = Bounds {
    states: 1_000_000,
    depth: 10_000,
};

fn choices<M: Model>(model: &M, state: &M::State) -> Vec<M::Choice> {
    let mut out = Vec::new();
    model.choices(state, &mut out);
    out
}

/// Applies `steps` in order, each of which must be one the model offers,
/// checking every state on the way.
fn walk<S: Stack>(model: &Routing<S>, steps: &[Choice]) -> Routed<S> {
    let mut state = model.start();
    for &step in steps {
        assert!(
            choices(model, &state).contains(&step),
            "{step:?} is not offered"
        );
        model.apply(&mut state, step);
        assert_eq!(model.check(&state), Ok(()), "after {step:?}");
    }
    state
}

/// Tokens go all the way through the real stack, both ways, across the
/// handover: `A` uses the first token from below, reaches its boundary
/// holding the other two and both from above, and hands them to `B` one
/// piece per token; `B` passes them on to the sinks.
#[test]
fn tokens_go_through_the_real_stack_and_across_the_handover() {
    let model = Routing::real(3, 2);
    let state = walk(
        &model,
        &[
            Choice::SendUp(3),
            Choice::SendDown(2),
            Choice::Room(Gate::LUp, 3),
            Choice::Deliver,
            Choice::Room(Gate::AUp, 3),
            Choice::Room(Gate::ADown, 2),
            Choice::Command,
            Choice::Order(Order::Use),
            Choice::Order(Order::Boundary { below: 1, above: 1 }),
            Choice::Room(Gate::BUp, 2),
            Choice::Room(Gate::Top, 1),
            Choice::Room(Gate::Top, 1),
            Choice::Room(Gate::BDown, 2),
            // The chain and the driver hold one piece each way at a time,
            // so room is given where a piece waits, one at a time.
            Choice::Room(Gate::LDown, 1),
            Choice::Room(Gate::LDown, 1),
            Choice::Room(Gate::Bottom, 1),
            Choice::Room(Gate::Bottom, 1),
        ],
    );
    let shared = state.shared.borrow();
    assert!(shared.b_live);
    assert_eq!(shared.handovers, 1);
    assert_eq!(shared.used, [1]);
    assert_eq!(state.owner.top.took, [2, 3]);
    assert_eq!(state.owner.bottom.took, [1, 2]);
    assert!(
        held_by(&state.driver).is_empty(),
        "nothing is left between parts"
    );
}

/// A refused piece waits between the parts: the stack's audit finds the
/// token there, and nowhere else.
#[test]
fn a_refused_piece_is_held_between_the_parts() {
    let model = Routing::real(2, 0);
    let state = walk(
        &model,
        &[
            Choice::SendUp(2),
            Choice::Room(Gate::LUp, 2),
            Choice::Deliver,
        ],
    );
    assert_eq!(state.shared.borrow().up[..2], [Stage::Passed(Role::L); 2]);
    let held = held_by(&state.driver);
    assert_eq!(times(&held, Mark::Up(1)), 1);
    assert_eq!(times(&held, Mark::Up(2)), 1);
    assert_eq!(times(&held, Mark::UpFirst(1)), 1);
    assert_eq!(times(&held, Mark::UpFirst(2)), 0);
}

#[test]
fn the_real_stack_keeps_every_property() {
    let report = explore(&Routing::real(2, 2), BOUNDS);
    assert!(matches!(report.verdict, Verdict::Holds), "{report}");
}

/// Explores `model`, which must break `property`, and runs its path again
/// as an ordinary test: the state it reaches breaks the same property.
fn breaks<S: Stack>(model: Routing<S>, property: Property) {
    let report = explore(&model, BOUNDS);
    let Verdict::Violated { path, violation } = &report.verdict else {
        panic!("{report}");
    };
    assert_eq!(violation.property(), property, "{report}");
    let state = replay(&model, path);
    assert_eq!(
        model.check(&state).map_err(|broken| broken.property()),
        Err(property)
    );
}

fn chain(flaw: ChainFlaw) -> Routing<ChainControl> {
    Routing {
        up: 3,
        down: 2,
        flaw,
        sends: Sends::Keep,
    }
}

fn switch(flaw: SwitchFlaw) -> Routing<SwitchControl> {
    Routing {
        up: 3,
        down: 2,
        flaw,
        sends: Sends::Keep,
    }
}

#[test]
fn a_part_that_drops_what_the_switch_refuses_loses_a_token() {
    breaks(chain(ChainFlaw::DropsBlocked), Property::UpConserved);
}

#[test]
fn a_part_that_keeps_the_whole_of_a_partly_taken_piece_doubles_a_token() {
    breaks(chain(ChainFlaw::KeepsWhole), Property::UpConserved);
}

#[test]
fn a_part_that_counts_a_refusal_as_progress_never_ends_a_run() {
    breaks(chain(ChainFlaw::BlockedMoves), Property::RunEnds);
}

#[test]
fn a_switch_that_lets_new_input_pass_the_leftovers_breaks_the_order() {
    breaks(switch(SwitchFlaw::NewFirst), Property::UpConserved);
}

#[test]
fn a_switch_that_puts_a_rest_behind_the_leftovers_breaks_the_order() {
    breaks(switch(SwitchFlaw::RestLast), Property::UpConserved);
}

#[test]
fn a_switch_that_drops_the_handovers_commands_loses_them() {
    breaks(switch(SwitchFlaw::DropsCommands), Property::DownConserved);
}

#[test]
fn a_switch_that_keeps_running_the_first_part_hands_over_again() {
    breaks(switch(SwitchFlaw::KeepsFirst), Property::HandoverOnce);
}

#[test]
fn a_carrier_side_that_drops_a_rest_loses_a_token() {
    breaks(
        Routing {
            sends: Sends::DropRest,
            ..Routing::real(3, 2)
        },
        Property::UpConserved,
    );
}

/// The completion passes the data waiting for it, and everything arrives
/// on every path.
#[test]
fn the_completion_passes_the_data_that_waits_for_it() {
    let model = Urgent {
        completion: Completion::Bypass,
    };
    let report = explore(&model, BOUNDS);
    assert!(matches!(report.verdict, Verdict::Holds), "{report}");
    let mut state = model.start();
    while let Some(&choice) = choices(&model, &state).first() {
        model.apply(&mut state, choice);
    }
    assert_eq!(state.pending(), None);
    assert_eq!(
        state.edge.borrow().top,
        [
            Flow::Written,
            Flow::Data(UPPER_DATA),
            Flow::Data(LOWER_DATA)
        ]
    );
}

/// Behind its data, the completion never reaches the part that waits for
/// it, so the run stops with nothing arrived past the data.
#[test]
fn a_completion_behind_its_data_is_a_deadlock() {
    let model = Urgent {
        completion: Completion::Behind,
    };
    let report = explore(&model, BOUNDS);
    let Verdict::Deadlock { path } = &report.verdict else {
        panic!("{report}");
    };
    let state = replay(&model, path);
    assert_eq!(state.pending(), Some(UrgentProperty::UrgentProgress));
    assert!(!state.edge.borrow().upper_saw);
    assert_eq!(times(&held_by(&state.driver), Mark::Up(LOWER_DATA)), 1);
}
