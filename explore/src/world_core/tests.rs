use super::*;
use crate::{Bounds, Verdict, explore, replay};

const BOUNDS: Bounds = Bounds {
    states: 1_000_000,
    depth: 10_000,
};

fn choices(model: &WorldCore, lab: &Lab) -> Vec<Choice> {
    let mut out = Vec::new();
    model.choices(lab, &mut out);
    out
}

/// The world runs to its end on the first choice of every state, and on
/// the way each wait the properties are about is taken: the pinger waits
/// for room on its link, the ponger waits to read, a wake fires, and the
/// second allocator waits for room by the core's account and its own.
#[test]
fn the_world_waits_in_every_way_the_properties_check() {
    let model = WorldCore {
        variant: Variant::Holds,
    };
    let mut lab = model.start();
    let (mut sent_wait, mut read_wait, mut fired, mut room_wait, mut says) =
        (false, false, false, false, false);
    for _ in 0..1000 {
        assert_eq!(model.check(&lab), Ok(()));
        let view = lab.world().view();
        for link in view.links() {
            sent_wait |= link.ends.iter().any(|end| end.send_wait.is_some());
            read_wait |= link.ends.iter().any(|end| end.recv_wait);
        }
        fired |= !lab.fired.is_empty();
        room_wait |= view.procs().any(|proc| proc.room.is_some());
        says |= lab.world().state().wants.is_some();
        let Some(&choice) = choices(&model, &lab).first() else {
            break;
        };
        model.apply(&mut lab, choice);
    }
    assert!(model.settled(&lab), "every proc ended");
    assert_eq!(lab.world().state().read, [0, 1, 2, 3]);
    assert!(sent_wait && read_wait && fired && room_wait && says);
}

#[test]
fn every_property_holds_in_every_state() {
    let report = explore(
        &WorldCore {
            variant: Variant::Holds,
        },
        BOUNDS,
    );
    assert!(matches!(report.verdict, Verdict::Holds), "{report}");
}

/// A proc that declares nothing is left with nothing to wake it once the
/// rest are done.
#[test]
fn a_proc_that_declares_nothing_is_a_deadlock() {
    let model = WorldCore {
        variant: Variant::Silent,
    };
    let report = explore(&model, BOUNDS);
    let Verdict::Deadlock { path } = &report.verdict else {
        panic!("{report}");
    };
    let lab = replay(&model, path);
    assert!(choices(&model, &lab).is_empty());
    assert_eq!(lab.world().live(), 1, "only the silent proc is left");
}

/// Explores `variant`, which must keep the clock still while wakes are
/// armed, and checks that the cycle the explorer reports goes round in
/// the real world with the clock still and the key unchanged.
fn keeps_the_clock_still(variant: Variant) {
    let model = WorldCore { variant };
    let report = explore(&model, BOUNDS);
    let Verdict::ClockStill { path, cycle } = &report.verdict else {
        panic!("{report}");
    };
    let mut lab = replay(&model, path);
    let (key, now) = (lab.key(), lab.clock());
    assert!(lab.world().view().procs().any(|proc| proc.wake.is_some()));
    for _ in 0..3 {
        for &choice in cycle {
            model.apply(&mut lab, choice);
        }
        assert_eq!(lab.key(), key);
        assert_eq!(lab.clock(), now);
    }
}

/// The spinning proc keeps the clock still while the others' wakes are
/// armed.
#[test]
fn a_proc_that_goes_again_for_nothing_keeps_the_clock_still() {
    keeps_the_clock_still(Variant::Spins);
}

/// A proc that spins and arms a wake on every step arms each after more
/// waits than the last: the key keeps only their order, so its cycle is
/// found.
#[test]
fn a_proc_that_goes_again_and_arms_a_wake_each_step_keeps_the_clock_still() {
    keeps_the_clock_still(Variant::ArmsAndSpins);
}

/// A proc that spins and spawns a child that ends at once puts each child
/// in a slot that held more values before: the key renumbers ids to what
/// they name, so its cycle is found.
#[test]
fn a_proc_that_goes_again_and_spawns_a_child_each_step_keeps_the_clock_still() {
    keeps_the_clock_still(Variant::SpawnsAndSpins);
}

/// Two procs that each hold the only way in to the other, and both read,
/// are left waiting for good.
#[test]
fn two_procs_that_each_wait_for_the_other_are_a_deadlock() {
    let model = WorldCore {
        variant: Variant::Crossed,
    };
    let report = explore(&model, BOUNDS);
    let Verdict::Deadlock { path } = &report.verdict else {
        panic!("{report}");
    };
    let lab = replay(&model, path);
    assert!(choices(&model, &lab).is_empty());
    assert_eq!(lab.world().live(), 2);
}

/// A lab that moves time while procs are ready leaves a fired wake
/// undelivered at the time it fired.
#[test]
fn a_lab_that_moves_time_with_procs_ready_breaks_wake_once() {
    let model = WorldCore {
        variant: Variant::HastyLab,
    };
    let report = explore(&model, BOUNDS);
    let Verdict::Violated { path, violation } = &report.verdict else {
        panic!("{report}");
    };
    let Broken::WakeNotDelivered {
        proc,
        wake,
        moved_to,
    } = *violation
    else {
        panic!("{report}");
    };
    assert!(moved_to > wake);
    // The step before the last fired the wake, and the last moved time
    // with that proc still ready.
    let (last, before) = path.split_last().expect("a path to a violation");
    assert_eq!(*last, Choice::Advance(moved_to));
    let lab = replay(&model, before);
    assert!(lab.world().view().ready().any(|ready| ready == proc));
    assert_eq!(lab.world().now(), wake);
}

/// An allocator that sleeps and tries again is not ready when the bytes
/// it says it waits for fit.
#[test]
fn an_allocator_that_polls_breaks_room_fits() {
    let model = WorldCore {
        variant: Variant::Polls,
    };
    let report = explore(&model, BOUNDS);
    let Verdict::Violated { path, violation } = &report.verdict else {
        panic!("{report}");
    };
    let Broken::RoomFits { waiter, need } = *violation else {
        panic!("{report}");
    };
    let lab = replay(&model, path);
    assert_eq!(Some(waiter), lab.world().state().wanter);
    let view = lab.world().view();
    let poller = proc(&view, waiter).expect("the poller has not retired");
    assert!(view.room(poller.budget) >= need && !poller.queued);
    assert_eq!(
        poller.room, None,
        "it no longer waits by the core's account"
    );
}

/// The tree runs as it is meant to: the root ends the branch, whose twig
/// is cancelled first, and its own end cancels its twig.
#[test]
fn the_tree_ends_children_first() {
    let model = WorldCore {
        variant: Variant::Holds,
    };
    let mut lab = model.start();
    while let Some(&choice) = choices(&model, &lab).first() {
        assert_eq!(model.check(&lab), Ok(()));
        model.apply(&mut lab, choice);
    }
    assert_eq!(
        lab.world().state().ended,
        [Role::BranchTwig, Role::Branch, Role::RootTwig]
    );
}

/// A root that says a twig it spawned under itself is the branch's sees
/// the branch end with that twig still alive.
#[test]
fn a_proc_said_to_be_under_another_that_is_not_breaks_cancel_reaches() {
    let model = WorldCore {
        variant: Variant::Strays,
    };
    let report = explore(&model, BOUNDS);
    let Verdict::Violated { path, violation } = &report.verdict else {
        panic!("{report}");
    };
    assert_eq!(
        *violation,
        Broken::CancelReaches {
            parent: Role::Branch,
            child: Role::BranchTwig,
        }
    );
    let lab = replay(&model, path);
    let tree = lab.world().state().tree;
    let view = lab.world().view();
    let (branch, twig) = (tree[Role::Branch.at()], tree[Role::BranchTwig.at()]);
    assert!(!view.is_live(branch.unwrap()) && view.is_live(twig.unwrap()));
}

/// A branch that notes its own end before it ends its twig ends before
/// its child.
#[test]
fn a_proc_that_ends_before_its_children_breaks_children_first() {
    let model = WorldCore {
        variant: Variant::EndsFirst,
    };
    let report = explore(&model, BOUNDS);
    let Verdict::Violated { path, violation } = &report.verdict else {
        panic!("{report}");
    };
    assert_eq!(
        *violation,
        Broken::ChildrenFirst {
            parent: Role::Branch,
            child: Role::BranchTwig,
        }
    );
    let lab = replay(&model, path);
    assert_eq!(lab.world().state().ended, [Role::Branch, Role::BranchTwig]);
}
