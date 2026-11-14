//! A proc that breaks a rule of its calls on the env: the call changes
//! nothing in the core and returns its neutral value, the world ends the
//! proc with the misstep that names the rule, and the other procs go on.

use std::cell::{Cell, RefCell};
use std::rc::Rc;

use super::*;

/// Makes `call` on `env`, and checks that it left the core as it was.
pub(super) fn changes_nothing<S, P, T>(
    env: &mut Env<'_, S, P>,
    call: impl FnOnce(&mut Env<'_, S, P>) -> T,
) -> T {
    let before = env.core().fork();
    let made = call(env);
    assert!(
        *env.core() == before,
        "a call that missteps leaves the core as it was"
    );
    made
}

/// A proc that sleeps until 5, then reads at `end` if it has one, which
/// it must still own open, and notes 7.
fn bystander(world: &mut World<Log, Proc<Log>>, end: Option<LinkEnd>) -> ProcId {
    let id = world.spawn(
        None,
        script(move |env| {
            if env.now() < at(5) {
                env.wake_at(at(5)).unwrap();
                return Poll::Pending;
            }
            if let Some(end) = end {
                assert_eq!(
                    env.recv(end),
                    Ok(None),
                    "its end is still its own, and open"
                );
            }
            note(env, 7);
            Poll::Ready(())
        }),
    );
    if let Some(end) = end {
        world.give(end, id);
    }
    id
}

/// Steps `world` at `when`, and checks that the world ended `proc` with
/// the misstep `misstep` names once the step is over, and then that the
/// bystander goes on to its end.
fn ends_alone(
    world: &mut World<Log, Proc<Log>>,
    when: Instant,
    proc: ProcId,
    misstep: impl FnOnce() -> Misstep,
) {
    let turn = world.step(when);
    assert_eq!(turn, Ok(Turn::Ended(proc, misstep())));
    assert!(world.part(proc).is_none(), "the world ended it");
    assert_eq!(world.step(when), Ok(Turn::Settled));
    assert_eq!(world.step(at(5)), Ok(Turn::Settled));
    assert_eq!(world.state().tags(), [7], "the bystander went on");
}

/// A world with a bystander that owns one end of a link, and the other
/// end, which belongs to no proc.
fn owned_link() -> (World<Log, Proc<Log>>, LinkEnd, LinkEnd) {
    let mut world = logged();
    let (end, free) = world.link(None);
    bystander(&mut world, Some(end));
    (world, end, free)
}

#[test]
fn a_proc_that_reads_another_procs_end_is_ended() {
    let (mut world, end, _) = owned_link();
    let bad = world.spawn(
        None,
        script(move |env| {
            assert_eq!(changes_nothing(env, |env| env.recv(end)), Err(Closed));
            Poll::Pending
        }),
    );
    ends_alone(&mut world, at(0), bad, || Misstep::ForeignEnd(end));
}

#[test]
fn a_proc_that_reads_another_procs_end_paid_is_ended() {
    let (mut world, end, _) = owned_link();
    let bad = world.spawn(
        None,
        script(move |env| {
            assert!(changes_nothing(env, |env| env.recv_paid(end).is_err()));
            Poll::Pending
        }),
    );
    ends_alone(&mut world, at(0), bad, || Misstep::ForeignEnd(end));
}

#[test]
fn a_proc_that_sends_from_another_procs_end_is_ended() {
    let (mut world, end, _) = owned_link();
    let bad = world.spawn(
        None,
        script(move |env| {
            let sent = changes_nothing(env, |env| env.send(end, Packet::new([2])));
            assert_eq!(sent, Ok(()), "dropped, as into a closed link");
            Poll::Ready(())
        }),
    );
    ends_alone(&mut world, at(0), bad, || Misstep::ForeignEnd(end));
}

#[test]
fn a_proc_that_closes_another_procs_end_is_ended() {
    let (mut world, end, _) = owned_link();
    let bad = world.spawn(
        None,
        script(move |env| {
            changes_nothing(env, |env| env.close(end));
            Poll::Ready(())
        }),
    );
    ends_alone(&mut world, at(0), bad, || Misstep::ForeignEnd(end));
}

#[test]
fn a_proc_that_waits_for_a_take_at_another_procs_end_is_ended() {
    let (mut world, end, _) = owned_link();
    let bad = world.spawn(
        None,
        script(move |env| {
            changes_nothing(env, |env| env.wait_taken(end));
            Poll::Pending
        }),
    );
    ends_alone(&mut world, at(0), bad, || Misstep::ForeignEnd(end));
}

#[test]
fn a_proc_that_counts_what_waits_at_a_link_not_its_own_is_ended() {
    let (mut world, end, free) = owned_link();
    // Neither end of the bystander's link is this proc's: not the
    // bystander's end, and not the end that belongs to no proc.
    for asked in [end, free] {
        let bad = world.spawn(
            None,
            script(move |env| {
                assert_eq!(changes_nothing(env, |env| env.waiting(asked)), 0);
                Poll::Pending
            }),
        );
        let turn = world.step(at(0));
        assert_eq!(turn, Ok(Turn::Ended(bad, Misstep::ForeignEnd(asked))));
        assert!(world.part(bad).is_none(), "the world ended it");
    }
    assert_eq!(world.step(at(0)), Ok(Turn::Settled));
    assert_eq!(world.step(at(5)), Ok(Turn::Settled));
    assert_eq!(world.state().tags(), [7], "the bystander went on");
}

#[test]
fn a_proc_counts_what_waits_at_its_own_end_and_at_the_end_it_is_linked_to() {
    let mut world = logged();
    let (mine, theirs) = world.link(None);
    spawn_with(
        &mut world,
        &[mine],
        script(move |env| {
            env.send(mine, Packet::new([1])).unwrap();
            env.send(mine, Packet::new([2])).unwrap();
            assert_eq!(env.waiting(theirs), 2, "what it sent, not yet taken");
            assert_eq!(env.waiting(mine), 0, "nothing sent to it");
            note(env, 1);
            Poll::Ready(())
        }),
    );
    assert_eq!(world.step(at(0)), Ok(Turn::Settled));
    assert_eq!(world.state().tags(), [1]);
}

#[test]
fn a_proc_that_hands_on_an_end_not_its_own_is_ended() {
    let (mut world, _, free) = owned_link();
    let bad = world.spawn(
        None,
        script(move |env| {
            let child = env.spawn(sleep(ms(5)));
            changes_nothing(env, |env| env.give(free, child));
            Poll::Ready(())
        }),
    );
    ends_alone(&mut world, at(0), bad, || Misstep::ForeignEnd(free));
}

#[test]
fn a_proc_that_lets_go_of_another_procs_end_is_ended() {
    let (mut world, end, _) = owned_link();
    let bad = world.spawn(
        None,
        script(move |env| {
            changes_nothing(env, |env| env.let_go(end));
            Poll::Ready(())
        }),
    );
    ends_alone(&mut world, at(0), bad, || Misstep::ForeignEnd(end));
}

/// A proc cannot take an end another proc owns: its owner lets it go or
/// gives it first.
#[test]
fn a_proc_that_takes_another_procs_end_is_ended() {
    let (mut world, end, _) = owned_link();
    let bad = world.spawn(
        None,
        script(move |env| {
            changes_nothing(env, |env| env.take(end));
            Poll::Ready(())
        }),
    );
    ends_alone(&mut world, at(0), bad, || Misstep::ForeignEnd(end));
}

#[test]
fn a_proc_that_takes_an_inbox_post_end_is_ended() {
    let mut world = logged();
    bystander(&mut world, None);
    let post = Rc::new(Cell::new(None));
    let made = Rc::clone(&post);
    let bad = world.spawn(
        None,
        script(move |env| {
            let (_, end) = env.inbox(None);
            made.set(Some(end));
            changes_nothing(env, |env| env.take(end));
            Poll::Ready(())
        }),
    );
    ends_alone(&mut world, at(0), bad, || {
        Misstep::PostEndTaken(post.get().expect("the proc made an inbox"))
    });
}

#[test]
fn a_proc_that_pays_for_a_link_outside_its_tree_is_ended() {
    let mut world = logged();
    bystander(&mut world, None);
    let other = world.budget(100);
    let bad = world.spawn(
        None,
        script(move |env| {
            let (a, b) = changes_nothing(env, |env| env.link_in(other, None));
            assert_eq!(env.recv(a), Err(Closed), "an end of no link");
            assert_eq!(env.recv(b), Err(Closed), "an end of no link");
            Poll::Ready(())
        }),
    );
    ends_alone(&mut world, at(0), bad, || Misstep::NodeOutsideTree(other));
}

#[test]
fn a_proc_that_spawns_into_a_node_outside_its_tree_is_ended() {
    let mut world = logged();
    bystander(&mut world, None);
    let other = world.budget(100);
    let spawned = Rc::new(Cell::new(None));
    let made = Rc::clone(&spawned);
    let bad = world.spawn(
        None,
        script(move |env| {
            made.set(Some(changes_nothing(env, |env| {
                env.spawn_in(other, sleep(ms(1)))
            })));
            Poll::Ready(())
        }),
    );
    ends_alone(&mut world, at(0), bad, || Misstep::NodeOutsideTree(other));
    let spawned = spawned.get().expect("the proc spawned");
    assert!(world.part(spawned).is_none(), "an id of no proc");
}

#[test]
fn a_proc_that_retires_a_node_outside_its_tree_is_ended() {
    let mut world = logged();
    bystander(&mut world, None);
    let other = world.budget(100);
    let bad = world.spawn(
        None,
        script(move |env| {
            changes_nothing(env, |env| env.retire(other));
            Poll::Ready(())
        }),
    );
    ends_alone(&mut world, at(0), bad, || Misstep::NodeOutsideTree(other));
    assert!(world.view().nodes().any(|node| node.id == other));
}

#[test]
fn a_proc_that_cancels_a_proc_not_under_it_is_ended() {
    let mut world = logged();
    let other = bystander(&mut world, None);
    let bad = world.spawn(
        None,
        script(move |env| {
            changes_nothing(env, |env| env.cancel(other));
            Poll::Ready(())
        }),
    );
    ends_alone(&mut world, at(0), bad, || Misstep::CancelOutsideTree(other));
}

#[test]
fn a_proc_that_retires_a_node_a_live_proc_charges_is_ended() {
    let mut world = logged();
    bystander(&mut world, None);
    let node = Rc::new(Cell::new(None));
    let made = Rc::clone(&node);
    let bad = world.spawn(
        None,
        script(move |env| {
            if env.now() == at(0) {
                let child = env.child_budget(1000);
                env.spawn_in(child, sleep(ms(5)));
                made.set(Some(child));
                env.wake_at(at(1)).unwrap();
                return Poll::Pending;
            }
            let child = made.get().expect("made at 0");
            changes_nothing(env, |env| env.retire(child));
            Poll::Ready(())
        }),
    );
    assert_eq!(world.step(at(0)), Ok(Turn::Settled));
    ends_alone(&mut world, at(1), bad, || {
        Misstep::RetiredCharged(node.get().expect("made at 0"))
    });
}

#[test]
fn a_proc_that_gives_back_a_charge_twice_is_ended() {
    let mut world = logged();
    bystander(&mut world, None);
    let bad = world.spawn(
        None,
        script(move |env| {
            let charge = env.charge(10).expect("room for ten bytes");
            let twin = charge.fork();
            env.release(charge);
            changes_nothing(env, |env| env.release(twin));
            Poll::Ready(())
        }),
    );
    ends_alone(&mut world, at(0), bad, || Misstep::ForeignCharge);
}

#[test]
fn a_proc_that_folds_a_charge_into_itself_is_ended() {
    let mut world = logged();
    bystander(&mut world, None);
    let bad = world.spawn(
        None,
        script(move |env| {
            let mut charge = env.charge(10).expect("room for ten bytes");
            // A copy of a charge is the same charge, held once.
            let twin = charge.fork();
            changes_nothing(env, |env| {
                let back = env.absorb(&mut charge, twin).expect_err("one charge");
                assert_eq!((charge.bytes(), back.bytes()), (10, 10));
            });
            Poll::Ready(())
        }),
    );
    ends_alone(&mut world, at(0), bad, || Misstep::ForeignCharge);
}

#[test]
fn a_proc_that_resizes_a_charge_it_gave_back_is_ended() {
    let mut world = logged();
    bystander(&mut world, None);
    let bad = world.spawn(
        None,
        script(move |env| {
            let charge = env.charge(10).expect("room for ten bytes");
            let mut twin = charge.fork();
            env.release(charge);
            changes_nothing(env, |env| assert!(!env.resize(&mut twin, 20)));
            Poll::Ready(())
        }),
    );
    ends_alone(&mut world, at(0), bad, || Misstep::ForeignCharge);
}

/// A charge given back twice is the misstep even while another charge of
/// the same size is held on its node: the second giving back changes
/// nothing, and the other charge is still given back.
#[test]
fn a_charge_given_back_twice_beside_a_like_charge_is_ended() {
    let mut world = logged();
    bystander(&mut world, None);
    let bad = world.spawn(
        None,
        script(move |env| {
            let charge = env.charge(10).expect("room for ten bytes");
            let other = env.charge(10).expect("room for ten more");
            let twin = charge.fork();
            env.release(charge);
            changes_nothing(env, |env| env.release(twin));
            env.release(other);
            Poll::Ready(())
        }),
    );
    ends_alone(&mut world, at(0), bad, || Misstep::ForeignCharge);
}

/// A proc that gives back a copy of another proc's charge is the one
/// ended: the copy gives nothing back, and the proc that made the charge
/// gives it back later and goes on.
#[test]
fn a_proc_that_gives_back_another_procs_charge_is_ended() {
    let mut world = logged();
    let copy: Rc<RefCell<Option<Charge>>> = Rc::default();
    let handed = copy.clone();
    let mut held = None;
    world.spawn(
        None,
        script(move |env| {
            if env.now() < at(5) {
                let charge = env.charge(10).expect("room for ten bytes");
                *handed.borrow_mut() = Some(charge.fork());
                held = Some(charge);
                env.wake_at(at(5)).unwrap();
                return Poll::Pending;
            }
            env.release(held.take().expect("made at 0"));
            note(env, 7);
            Poll::Ready(())
        }),
    );
    let bad = world.spawn(
        None,
        script(move |env| {
            let charge = copy.borrow_mut().take().expect("handed at 0");
            changes_nothing(env, |env| env.release(charge));
            Poll::Ready(())
        }),
    );
    ends_alone(&mut world, at(0), bad, || Misstep::ForeignCharge);
}

/// A charge given back twice is refused while a link's queue holds bytes
/// against the same node: those bytes are the queue's, and the packet
/// that holds them still leaves the queue and gives them back.
#[test]
fn a_charge_given_back_twice_leaves_a_queues_bytes_alone() {
    let mut world = logged();
    bystander(&mut world, None);
    let bad = world.spawn(
        None,
        script(move |env| {
            let (from, to) = env.link(None);
            assert_eq!(env.send(from, Packet::new([1; 64])), Ok(()));
            let charge = env.charge(10).expect("room for ten bytes");
            let twin = charge.fork();
            env.release(charge);
            env.release(twin);
            let read = env.recv(to).expect("open").expect("the packet is queued");
            assert_eq!(&*read, &[1; 64][..]);
            Poll::Ready(())
        }),
    );
    ends_alone(&mut world, at(0), bad, || Misstep::ForeignCharge);
}

/// A proc whose cancel spawns.
struct SpawnsInCancel;

impl Step<Log, SpawnsInCancel> for SpawnsInCancel {
    type Output = ();

    fn step(&mut self, env: &mut Env<'_, Log, SpawnsInCancel>) -> Poll<()> {
        env.wake_at(at(5)).unwrap();
        Poll::Pending
    }

    fn cancel(self, env: &mut Env<'_, Log, SpawnsInCancel>) {
        changes_nothing(env, |env| env.spawn(SpawnsInCancel));
        note(env, 1);
    }
}

/// A cancel that spawns makes nothing, and its proc retires as it would
/// have; the next step reports the misstep.
#[test]
fn a_cancel_that_spawns_makes_nothing_and_is_reported() {
    let mut world: World<Log, SpawnsInCancel> = World::new(Log::default());
    let cancelled = world.spawn(None, SpawnsInCancel);
    let other = world.spawn(None, SpawnsInCancel);
    assert_eq!(world.step(at(0)), Ok(Turn::Settled));
    world.cancel(cancelled);
    assert_eq!(world.state().tags(), [1], "its cancel ran");
    assert_eq!(world.live(), 1, "it retired, and spawned nothing");
    assert_eq!(
        world.step(at(1)),
        Ok(Turn::Ended(cancelled, Misstep::SpawnWhileCancelling))
    );
    assert_eq!(world.step(at(1)), Ok(Turn::Settled), "reported once");
    assert!(world.part(other).is_some(), "the other proc goes on");
}

#[test]
fn a_proc_refused_a_charge_past_the_arming_maximum_is_ended() {
    let mut world = logged();
    bystander(&mut world, None);
    assert_eq!(world.step(at(0)), Ok(Turn::Settled));
    world.core.arming = u64::MAX;
    let bad = world.spawn(
        None,
        script(move |env| {
            // The whole world's room, so that one more byte is refused.
            let all = env.charge(usize::MAX).expect("the root holds nothing");
            let more = changes_nothing(env, |env| env.charge(1));
            assert!(more.is_none(), "refused, with no wait");
            env.release(all);
            Poll::Pending
        }),
    );
    ends_alone(&mut world, at(0), bad, || Misstep::ArmingMaximum);
}

#[test]
fn a_proc_that_asks_for_a_wake_past_the_arming_maximum_is_ended() {
    let mut world = logged();
    bystander(&mut world, None);
    assert_eq!(world.step(at(0)), Ok(Turn::Settled));
    world.core.arming = u64::MAX;
    let bad = world.spawn(
        None,
        script(move |env| {
            env.wake_at(at(3)).unwrap();
            Poll::Pending
        }),
    );
    ends_alone(&mut world, at(0), bad, || Misstep::ArmingMaximum);
    assert_eq!(world.deadline(), None, "no wake was armed");
}
