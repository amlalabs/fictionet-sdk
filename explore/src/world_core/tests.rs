use super::*;
use crate::{Bounds, Verdict, explore, replay};

const BOUNDS: Bounds = Bounds {
    states: 2_000_000,
    depth: 10_000,
};

fn choices(model: &WorldCore, lab: &Lab) -> Vec<Choice> {
    let mut out = Vec::new();
    model.choices(lab, &mut out);
    out
}

/// Applies `choice`, which must be one the model offers, and checks the
/// state it reaches.
fn take(model: &WorldCore, lab: &mut Lab, choice: Choice) {
    assert!(
        choices(model, lab).contains(&choice),
        "{choice:?} is offered"
    );
    model.apply(lab, choice);
    assert_eq!(model.check(lab), Ok(()));
}

/// The proc at the front of the ready queue.
fn front(lab: &Lab) -> ProcId {
    let view = lab.world().view();
    view.ready()
        .find(|&id| view.is_live(id))
        .expect("a proc is ready")
}

fn holds(bound: Bound) -> WorldCore {
    WorldCore {
        variant: Variant::Holds,
        bound,
    }
}

fn control(variant: Variant) -> WorldCore {
    WorldCore {
        variant,
        bound: Bound::CONTROLS,
    }
}

#[test]
fn shifted_clocks_have_the_same_keys_and_steps() {
    let model = control(Variant::LetsGo);
    let after_sleep = |elapsed| {
        replay(
            &model,
            &[
                Choice::Act(Action::Done),
                Choice::Act(Action::Sleep(ms(1))),
                Choice::Next,
                Choice::Advance(ms(elapsed)),
                Choice::Act(Action::Sleep(ms(1))),
                Choice::Next,
            ],
        )
    };
    let early = after_sleep(1);
    let late = after_sleep(2);
    assert_ne!(early.world.now(), late.world.now());
    assert_eq!(choices(&model, &early), choices(&model, &late));
    assert_eq!(early.key(), late.key());
    for choice in choices(&model, &early) {
        let mut early = model.copy(&early).expect("world copies");
        let mut late = model.copy(&late).expect("world copies");
        model.apply(&mut early, choice);
        model.apply(&mut late, choice);
        assert_eq!(early.key(), late.key());
    }
}

/// One path the explorer may choose takes each wait the properties are
/// about: a send waits for room on the link, a read waits for a packet,
/// a child waits for room in the node it shares, a post waits for room in
/// the full inbox, a wake fires, and a parent's end cancels its waiting
/// children. Every property holds on the way.
#[test]
fn the_free_procs_take_every_wait_the_properties_check() {
    let model = holds(Bound {
        procs: 2,
        spawns: 2,
        steps: 11,
    });
    let mut lab = model.start();
    let act = |lab: &mut Lab, action| take(&model, lab, Choice::Act(action));
    let (first, second) = (front(&lab), {
        let view = lab.world().view();
        view.ready().nth(1).expect("two procs start ready")
    });

    act(&mut lab, Action::Send);
    act(&mut lab, Action::Spawn { in_node: true });
    let one = {
        let view = lab.world().view();
        view.ready()
            .find(|&id| id != first && id != second)
            .expect("the child is ready")
    };
    assert_eq!(front(&lab), first);
    act(&mut lab, Action::Send);
    let sends = |lab: &Lab| {
        lab.world()
            .view()
            .links()
            .any(|link| link.ends.iter().any(|end| end.send_wait.is_some()))
    };
    assert!(sends(&lab), "the second send waits for room on the link");

    assert_eq!(front(&lab), one);
    act(&mut lab, Action::Charge(8));
    assert_eq!(front(&lab), second);
    act(&mut lab, Action::Spawn { in_node: true });
    assert_eq!(lab.world().state().spawns_left, 0);
    assert_eq!(front(&lab), one);
    act(&mut lab, Action::Post);
    let two = front(&lab);
    act(&mut lab, Action::Charge(8));
    let waits_for_room = proc(&lab.world().view(), two).and_then(|proc| proc.room);
    assert_eq!(waits_for_room, Some(8), "the second child waits for room");

    assert_eq!(front(&lab), second);
    act(&mut lab, Action::Recv);
    assert!(
        sends(&lab) && queued(&lab.world().view(), first),
        "the read made room, and the waiting sender is ready"
    );
    assert_eq!(front(&lab), one);
    act(&mut lab, Action::Post);
    assert!(lab.world().view().posts().any(|post| post.by == one));

    assert_eq!(front(&lab), first);
    act(&mut lab, Action::Recv);
    let reads = lab
        .world()
        .view()
        .links()
        .any(|link| link.ends.iter().any(|end| end.recv_wait));
    assert!(reads, "the first proc waits to read");

    assert_eq!(front(&lab), second);
    act(&mut lab, Action::Sleep(SLEEPS[0]));
    let at = lab
        .world()
        .deadline()
        .expect("every proc waits with a wake");
    let after = at.since_start() - lab.world().now().since_start();
    take(&model, &mut lab, Choice::Advance(after));
    assert_eq!(lab.fired, [(second, at)]);
    assert_eq!(front(&lab), second);

    act(&mut lab, Action::Done);
    let view = lab.world().view();
    assert!(
        !view.is_live(one) && !view.is_live(two),
        "its children went with it"
    );
    assert!(view.posts().next().is_none());
    assert!(lab.fired.is_empty());
    assert_eq!(front(&lab), first, "its closed end readied the reader");
    act(&mut lab, Action::Done);
    assert!(model.settled(&lab));
}

/// A step that finds nothing to do and nothing to wait for, a read of a
/// closed link, leaves the world as a sleep of the shortest time does.
#[test]
fn a_step_that_finds_nothing_sleeps() {
    let model = holds(Bound {
        procs: 2,
        spawns: 0,
        steps: 2,
    });
    let mut lab = model.start();
    take(&model, &mut lab, Choice::Act(Action::Close));
    let mut read = replay(&model, &[Choice::Act(Action::Close)]);
    take(&model, &mut read, Choice::Act(Action::Recv));
    take(&model, &mut lab, Choice::Act(Action::Sleep(SLEEPS[0])));
    assert!(lab.key() == read.key());
}

#[test]
fn every_property_holds_in_every_state_of_a_small_world() {
    let report = explore(
        &holds(Bound {
            procs: 2,
            spawns: 1,
            steps: 3,
        }),
        BOUNDS,
    );
    assert!(matches!(report.verdict, Verdict::Holds), "{report}");
}

/// A proc that declares nothing is left with nothing to wake it once the
/// rest are done.
#[test]
fn a_proc_that_declares_nothing_is_a_deadlock() {
    let model = control(Variant::Silent);
    let report = explore(&model, BOUNDS);
    let Verdict::Deadlock { path } = &report.verdict else {
        panic!("{report}");
    };
    let lab = replay(&model, path);
    assert!(choices(&model, &lab).is_empty());
    assert_eq!(lab.world().live(), 1, "only the silent proc is left");
    assert!(matches!(
        lab.world()
            .part(lab.world().view().procs().next().unwrap().id),
        Some(Part::Silent)
    ));
}

/// Explores `variant`, which must keep the clock still, and checks that
/// the cycle the explorer reports goes round in the real world with the
/// clock still and the key unchanged.
fn keeps_the_clock_still(variant: Variant) {
    let model = control(variant);
    let report = explore(&model, BOUNDS);
    let Verdict::ClockStill { path, cycle } = &report.verdict else {
        panic!("{report}");
    };
    let mut lab = replay(&model, path);
    let (key, now) = (lab.key(), lab.clock());
    for _ in 0..3 {
        for &choice in cycle {
            model.apply(&mut lab, choice);
        }
        assert!(lab.key() == key);
        assert_eq!(lab.clock(), now);
    }
}

/// The spinning proc keeps the clock still.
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
    let model = control(Variant::Crossed);
    let report = explore(&model, BOUNDS);
    let Verdict::Deadlock { path } = &report.verdict else {
        panic!("{report}");
    };
    let lab = replay(&model, path);
    assert!(choices(&model, &lab).is_empty());
    let view = lab.world().view();
    let live: Vec<_> = view.procs().map(|proc| proc.id).collect();
    assert_eq!(live.len(), 2);
    for id in live {
        assert!(matches!(lab.world().part(id), Some(Part::Reads(_))));
    }
}

/// A lab that moves time while procs are ready leaves a fired wake
/// undelivered at the time it fired.
#[test]
fn a_lab_that_moves_time_with_procs_ready_breaks_wake_once() {
    let model = control(Variant::HastyLab);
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
    let lab = replay(&model, before);
    assert_eq!(
        *last,
        Choice::Advance(moved_to.since_start() - lab.world().now().since_start())
    );
    assert!(lab.world().view().ready().any(|ready| ready == proc));
    assert_eq!(lab.world().now(), wake);
}

/// An allocator that sleeps and tries again is not ready when the bytes
/// it says it waits for fit.
#[test]
fn an_allocator_that_polls_breaks_room_fits() {
    let model = control(Variant::Polls);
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
    assert!(view.room_fits(waiter, need) && !poller.queued);
    assert_eq!(
        poller.room, None,
        "it no longer waits by the core's account"
    );
}

/// A variant's fixed procs with no free procs beside them.
fn shared(variant: Variant) -> WorldCore {
    WorldCore {
        variant,
        bound: Bound {
            procs: 0,
            spawns: 0,
            steps: 0,
        },
    }
}

/// Runs `model` on the first choice of every state until it settles,
/// checking every state on the way, and returns where it ends.
fn first_path(model: &WorldCore) -> Lab {
    let mut lab = model.start();
    for _ in 0..10_000 {
        if model.settled(&lab) {
            return lab;
        }
        let choice = *choices(model, &lab)
            .first()
            .expect("an unsettled state has a choice");
        take(model, &mut lab, choice);
    }
    panic!("the world settles");
}

/// With the skip bound at 0 the large wait holds the node's reservation
/// as soon as it waits, so the small proc's next charge is refused and
/// only its own timer frees the byte it holds; then the large wait is
/// served. Every property holds in every state.
#[test]
fn a_reserved_wait_is_served_once_the_small_procs_timer_ends_it() {
    let model = shared(Variant::SharedRoom);
    let report = explore(&model, BOUNDS);
    assert!(matches!(report.verdict, Verdict::Holds), "{report}");
    let lab = first_path(&model);
    let seen = lab.world().state();
    assert_eq!(seen.shared, Some([Outcome::Served, Outcome::TimedOut]));
    assert!(!seen.passed, "no small charge went through while it waited");
}

/// With the skip bound at 3 small charges pass the large wait, then it
/// holds the reservation and is served, before the small proc's rounds
/// run out. Every property holds in every state.
#[test]
fn a_wait_passed_over_up_to_the_bound_reserves_and_is_served() {
    let model = shared(Variant::SharedTraffic);
    let report = explore(&model, BOUNDS);
    assert!(matches!(report.verdict, Verdict::Holds), "{report}");
    let lab = first_path(&model);
    let seen = lab.world().state();
    assert!(seen.passed);
    assert_eq!(seen.shared, Some([Outcome::Served, Outcome::TimedOut]));
}

/// With a skip bound no path reaches, small charges keep passing the
/// large wait, and it is still waiting when the NoStarvation check looks,
/// before its own timer would end it.
#[test]
fn a_wait_that_never_reserves_breaks_no_starvation() {
    let model = shared(Variant::Starves);
    let report = explore(&model, BOUNDS);
    let Verdict::Violated {
        path,
        violation: Broken::Starved { now },
    } = &report.verdict
    else {
        panic!("{report}");
    };
    let lab = replay(&model, path);
    let seen = lab.world().state();
    assert!(seen.passed);
    assert_eq!(seen.shared.map(|shared| shared[0]), Some(Outcome::Waiting));
    assert!(*now >= Instant::ZERO + ms(SERVED_WITHIN));
    assert!(*now < Instant::ZERO + ms(LARGE_PATIENCE));
}

/// The tree runs as it is meant to: the root ends the branch, whose twig
/// is cancelled first, and its own end cancels its twig.
#[test]
fn the_tree_ends_children_first() {
    let model = shared(Variant::Tree);
    let lab = first_path(&model);
    assert_eq!(
        lab.world().state().ended,
        [Role::BranchTwig, Role::Branch, Role::RootTwig]
    );
}

/// A root that says a twig it spawned under itself is the branch's sees
/// the branch end with that twig still alive.
#[test]
fn a_proc_said_to_be_under_another_that_is_not_breaks_cancel_reaches() {
    let model = shared(Variant::Strays);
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
    let model = shared(Variant::EndsFirst);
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

/// A copy of a lab, which the explorer and the audit go on from, steps as
/// the lab replayed from the start, on the first states of the bound the
/// world must hold in.
#[test]
fn a_copy_steps_as_the_lab_it_was_taken_from() {
    let compared =
        crate::copies_step_alike(&holds(Bound::HOLDS), 2_000).expect("a copy steps apart");
    assert!(compared > 0, "some lab was copied");
}
