//! Tests of the world core: the step algorithm and its order, the
//! guarantee at the end of a step, wakes, retiring, links and who owns
//! their ends, state, asks, budgets and forks. The lanes and the loops
//! have their own.

use std::collections::VecDeque;
use std::task::Poll;
use std::time::Duration;

use fictionet_buf::Fork;

use self::missteps::changes_nothing;
use super::*;
use crate::time::{Instant, ms};
use crate::{PACKET_COST, Packet};

mod missteps;

/// `n` milliseconds after the start.
pub(super) fn at(n: u64) -> Instant {
    Instant::from_since_start(ms(n))
}

/// What procs did, in order: a tag each, with the time.
#[derive(Debug, Default)]
pub(super) struct Log(pub(super) Vec<(u32, Instant)>);

impl Log {
    pub(super) fn tags(&self) -> Vec<u32> {
        self.0.iter().map(|&(tag, _)| tag).collect()
    }
}

impl AsMut<Log> for Log {
    fn as_mut(&mut self) -> &mut Log {
        self
    }
}

/// Notes `tag` in the world's log, at the step's time.
pub(super) fn note<S: AsMut<Log>, P>(env: &mut Env<'_, S, P>, tag: u32) {
    let now = env.now();
    env.state().as_mut().0.push((tag, now));
}

/// The procs of the tests' worlds, whose state is `S`.
pub(super) enum Proc<S> {
    Script(Script<S>),
    Naps(Naps),
    Spawner(Spawner),
    Parent(Parent),
    Middle(Middle),
    Leaf(Leaf),
    Sleep(Sleep),
    Recv(Recv),
}

/// A step written as a closure.
pub(super) struct Script<S>(Box<dyn Body<S>>);

/// What a [`Script`] runs each time it is stepped.
pub(super) trait Body<S>: FnMut(&mut Env<'_, S, Proc<S>>) -> Poll<()> {}

impl<S, F: FnMut(&mut Env<'_, S, Proc<S>>) -> Poll<()>> Body<S> for F {}

pub(super) fn script<S>(f: impl FnMut(&mut Env<'_, S, Proc<S>>) -> Poll<()> + 'static) -> Proc<S> {
    Proc::Script(Script(Box::new(f)))
}

impl<S: AsMut<Log>> Step<S, Proc<S>> for Proc<S> {
    type Output = ();

    fn step(&mut self, env: &mut Env<'_, S, Proc<S>>) -> Poll<()> {
        match self {
            Proc::Script(script) => (script.0)(env),
            Proc::Naps(naps) => naps.step(env),
            Proc::Spawner(spawner) => spawner.step(env),
            Proc::Parent(parent) => parent.step(env),
            Proc::Middle(middle) => middle.step(env),
            Proc::Leaf(leaf) => leaf.step(env),
            Proc::Sleep(sleep) => sleep.step(env),
            Proc::Recv(recv) => recv.step(env).map(drop),
        }
    }

    fn cancel(self, env: &mut Env<'_, S, Proc<S>>) {
        match self {
            Proc::Middle(middle) => middle.cancel(env),
            Proc::Leaf(leaf) => leaf.cancel(env),
            Proc::Script(_)
            | Proc::Naps(_)
            | Proc::Spawner(_)
            | Proc::Parent(_)
            | Proc::Sleep(_)
            | Proc::Recv(_) => {}
        }
    }
}

macro_rules! arms {
    ($($arm:ident),*) => {
        $(impl<S> From<$arm> for Proc<S> {
            fn from(part: $arm) -> Proc<S> {
                Proc::$arm(part)
            }
        })*
    };
}

arms!(Naps, Spawner, Parent, Middle, Leaf, Sleep, Recv);

/// A world of the tests' procs, with a log for its state.
pub(super) fn logged() -> World<Log, Proc<Log>> {
    World::new(Log::default())
}

/// Spawns `part` with no parent and hands it `ends`, which it uses: a
/// proc uses only ends that belong to it.
pub(super) fn spawn_with<S, P: Step<S, P, Output = ()>>(
    world: &mut World<S, P>,
    ends: &[LinkEnd],
    part: impl Into<P>,
) -> ProcId {
    let id = world.spawn(None, part);
    for &end in ends {
        world.give(end, id);
    }
    id
}

/// Notes its tag each time it is stepped, then naps for the next of its
/// naps, and is done when it has none left.
pub(super) struct Naps {
    tag: u32,
    naps: VecDeque<Duration>,
}

impl Naps {
    fn new(tag: u32, naps: &[u64]) -> Naps {
        Naps {
            tag,
            naps: naps.iter().map(|&n| ms(n)).collect(),
        }
    }
}

impl<S: AsMut<Log>, P> Step<S, P> for Naps {
    type Output = ();

    fn step(&mut self, env: &mut Env<'_, S, P>) -> Poll<()> {
        note(env, self.tag);
        match self.naps.pop_front() {
            Some(nap) => {
                env.wake_at(env.now() + nap)
                    .expect("every nap is longer than zero");
                Poll::Pending
            }
            None => Poll::Ready(()),
        }
    }
}

/// Notes its tag, spawns a [`Naps`] with no naps for each of its tags,
/// and waits until 100, so that its children are not cancelled.
pub(super) struct Spawner {
    tag: u32,
    children: Vec<u32>,
}

impl<S: AsMut<Log>, P: From<Naps>> Step<S, P> for Spawner {
    type Output = ();

    fn step(&mut self, env: &mut Env<'_, S, P>) -> Poll<()> {
        note(env, self.tag);
        for tag in std::mem::take(&mut self.children) {
            env.spawn(Naps::new(tag, &[]));
        }
        match env.wake_at(at(100)) {
            Ok(()) => Poll::Pending,
            Err(_) => Poll::Ready(()),
        }
    }
}

#[test]
fn procs_run_in_spawn_order_then_in_wake_order() {
    let mut world = logged();
    world.spawn(None, Naps::new(1, &[10]));
    world.spawn(None, Naps::new(2, &[5]));
    world.spawn(None, Naps::new(3, &[10]));
    assert_eq!(world.step(at(0)), Ok(Turn::Settled));
    // Due at 5, 10 and 10: by time, then in the order they were armed.
    assert_eq!(world.step(at(10)), Ok(Turn::Settled));
    assert_eq!(world.state().tags(), [1, 2, 3, 2, 1, 3]);
    assert!(world.state().0[3..].iter().all(|&(_, time)| time == at(10)));
    assert_eq!(world.live(), 0);
}

#[test]
fn a_part_view_does_not_follow_a_retired_id_into_a_reused_slot() {
    let mut world = logged();
    let retired = world.spawn(None, Naps::new(1, &[]));
    assert!(matches!(world.part(retired), Some(Proc::Naps(_))));
    assert_eq!(world.step(at(0)), Ok(Turn::Settled));
    assert!(world.part(retired).is_none());
    let replacement = world.spawn(None, Naps::new(2, &[1]));
    assert_eq!(retired.index(), replacement.index());
    assert!(world.part(retired).is_none());
    assert!(matches!(world.part(replacement), Some(Proc::Naps(_))));
    assert!(!world.view().room_fits(retired, 0));
}

#[test]
fn procs_spawned_in_a_step_run_after_it_in_spawn_order() {
    let mut world = logged();
    world.spawn(
        None,
        Spawner {
            tag: 1,
            children: vec![11, 12],
        },
    );
    world.spawn(None, Naps::new(2, &[]));
    assert_eq!(world.step(at(0)), Ok(Turn::Settled));
    // The spawned procs follow the ones already ready.
    assert_eq!(world.state().tags(), [1, 2, 11, 12]);
}

#[test]
fn a_proc_that_finishes_cancels_the_children_it_leaves() {
    let mut world = logged();
    let mut spawned = false;
    world.spawn(
        None,
        script(move |env| {
            if !spawned {
                spawned = true;
                env.spawn(Naps::new(11, &[50]));
                env.wake_at(at(10)).unwrap();
                return Poll::Pending;
            }
            Poll::Ready(())
        }),
    );
    assert_eq!(world.step(at(0)), Ok(Turn::Settled));
    assert_eq!(world.live(), 2);
    assert_eq!(world.step(at(10)), Ok(Turn::Settled));
    assert_eq!(world.live(), 0);
    assert_eq!(world.deadline(), None);
    assert_eq!(world.state().tags(), [11]);
}

#[test]
fn after_a_step_nothing_is_ready_and_the_deadline_is_later() {
    let mut world = logged();
    assert_eq!(world.deadline(), None);
    world.spawn(None, Naps::new(1, &[7, 3]));
    // A proc spawned from outside is due now.
    assert_eq!(world.deadline(), Some(at(0)));
    assert_eq!(world.step(at(0)), Ok(Turn::Settled));
    assert_eq!(world.deadline(), Some(at(7)));
    // A step before the deadline finds nothing to do and keeps it.
    assert_eq!(world.step(at(5)), Ok(Turn::Settled));
    assert_eq!(world.deadline(), Some(at(7)));
    assert_eq!(world.step(at(7)), Ok(Turn::Settled));
    assert_eq!(world.deadline(), Some(at(10)));
    assert_eq!(world.step(at(12)), Ok(Turn::Settled));
    assert_eq!(world.deadline(), None);
    assert_eq!(world.state().tags(), [1, 1, 1]);
}

#[test]
fn a_step_earlier_than_the_last_is_refused() {
    let mut world = logged();
    assert_eq!(world.step(at(10)), Ok(Turn::Settled));
    assert_eq!(
        world.step(at(5)),
        Err(WorldError::Backwards {
            last: at(10),
            now: at(5),
        })
    );
    assert_eq!(world.now(), at(10));
}

#[test]
fn wake_at_refuses_a_time_not_after_now() {
    let mut world = logged();
    world.spawn(
        None,
        script(|env| {
            let now = env.now();
            for time in [at(3), now] {
                let refused = env.wake_at(time);
                assert_eq!(refused, Err(NotAfterNow { at: time, now }));
                note(env, 0);
            }
            assert_eq!(env.wake_at(now + ms(1)), Ok(()));
            Poll::Ready(())
        }),
    );
    assert_eq!(world.step(at(10)), Ok(Turn::Settled));
    assert_eq!(world.state().0.len(), 2);
}

#[test]
fn a_proc_has_one_wake_the_earliest_asked() {
    let mut world = logged();
    let mut armed = false;
    world.spawn(
        None,
        script(move |env| {
            if armed {
                note(env, 1);
                return Poll::Ready(());
            }
            armed = true;
            env.wake_at(at(30)).unwrap();
            env.wake_at(at(20)).unwrap();
            env.wake_at(at(25)).unwrap();
            Poll::Pending
        }),
    );
    assert_eq!(world.step(at(0)), Ok(Turn::Settled));
    assert_eq!(world.deadline(), Some(at(20)));
    assert_eq!(world.step(at(20)), Ok(Turn::Settled));
    // Woken once, at the earliest time, and nothing is left armed.
    assert_eq!(world.state().0, [(1, at(20))]);
    assert_eq!(world.deadline(), None);
}

#[test]
fn a_fired_wake_is_taken_out() {
    let mut world = logged();
    let (end, _peer) = world.link(None);
    let mut woken = false;
    spawn_with(
        &mut world,
        &[end],
        script(move |env| {
            if !woken {
                woken = true;
                env.wake_at(at(10)).unwrap();
            } else {
                // Waits on the link alone now.
                assert_eq!(env.recv(end), Ok(None));
            }
            Poll::Pending
        }),
    );
    assert_eq!(world.step(at(0)), Ok(Turn::Settled));
    assert_eq!(world.deadline(), Some(at(10)));
    assert_eq!(world.step(at(10)), Ok(Turn::Settled));
    assert_eq!(world.deadline(), None);
}

/// Spawns a [`Middle`], hands it the end it was handed, and is done at
/// 10.
pub(super) struct Parent {
    end: LinkEnd,
    started: bool,
}

impl<S: AsMut<Log>, P: From<Middle>> Step<S, P> for Parent {
    type Output = ();

    fn step(&mut self, env: &mut Env<'_, S, P>) -> Poll<()> {
        if self.started {
            return Poll::Ready(());
        }
        self.started = true;
        let middle = env.spawn(Middle {
            end: self.end,
            started: false,
        });
        env.give(self.end, middle);
        env.wake_at(at(10)).unwrap();
        Poll::Pending
    }
}

/// Spawns a [`Leaf`], sends a packet through its end, and waits until
/// 100. Notes its cancel as 2.
pub(super) struct Middle {
    end: LinkEnd,
    started: bool,
}

impl<S: AsMut<Log>, P: From<Leaf>> Step<S, P> for Middle {
    type Output = ();

    fn step(&mut self, env: &mut Env<'_, S, P>) -> Poll<()> {
        if !self.started {
            self.started = true;
            env.spawn(Leaf);
            env.send(self.end, Packet::new([7])).unwrap();
        }
        env.wake_at(at(100)).unwrap();
        Poll::Pending
    }

    fn cancel(self, env: &mut Env<'_, S, P>) {
        note(env, 2);
    }
}

/// Waits until 200. Notes its cancel as 3.
pub(super) struct Leaf;

impl<S: AsMut<Log>, P> Step<S, P> for Leaf {
    type Output = ();

    fn step(&mut self, env: &mut Env<'_, S, P>) -> Poll<()> {
        env.wake_at(at(200)).unwrap();
        Poll::Pending
    }

    fn cancel(self, env: &mut Env<'_, S, P>) {
        note(env, 3);
    }
}

#[test]
fn retiring_cancels_children_first_takes_wakes_out_and_closes_ends() {
    let mut world = logged();
    let (end, peer) = world.link(None);
    let parent = world.spawn(
        None,
        Parent {
            end,
            started: false,
        },
    );
    world.give(end, parent);
    // Reads what the middle proc sent, then notes the close as 9.
    spawn_with(
        &mut world,
        &[peer],
        script(move |env| {
            loop {
                match env.recv(peer) {
                    Ok(Some(packet)) => note(env, u32::from(packet[0])),
                    Ok(None) => return Poll::Pending,
                    Err(Closed) => {
                        note(env, 9);
                        return Poll::Ready(());
                    }
                }
            }
        }),
    );
    assert_eq!(world.step(at(0)), Ok(Turn::Settled));
    assert_eq!(world.live(), 4);
    assert_eq!(world.deadline(), Some(at(10)));
    assert_eq!(world.step(at(10)), Ok(Turn::Settled));
    // The leaf is cancelled before the middle proc, its parent, and the
    // end the middle proc was handed closed with it, which the reader
    // saw.
    assert_eq!(world.state().tags(), [7, 3, 2, 9]);
    assert_eq!(world.live(), 0);
    assert_eq!(world.deadline(), None);
    assert!(!world.core.is_open(end));
}

/// A proc that ends a proc under it, at 5: the leaf under that proc is
/// cancelled first, then the proc, once the step that ended them
/// returns, and the end the ended proc held closes with it. The proc
/// that ended them goes on.
#[test]
fn a_proc_ends_a_proc_under_it_children_first() {
    let mut world = logged();
    let (end, peer) = world.link(None);
    let mut middle = None;
    let ender = world.spawn(
        None,
        script(move |env| {
            let Some(middle) = middle else {
                let spawned = env.spawn(Middle {
                    end,
                    started: false,
                });
                env.give(end, spawned);
                middle = Some(spawned);
                env.wake_at(at(5)).unwrap();
                return Poll::Pending;
            };
            if env.now() == at(5) {
                env.cancel(middle);
                note(env, 1);
                env.wake_at(at(8)).unwrap();
                return Poll::Pending;
            }
            note(env, 4);
            Poll::Ready(())
        }),
    );
    world.give(end, ender);
    // Reads the packet the middle proc sends, and is done.
    spawn_with(&mut world, &[peer], recv(peer));
    assert_eq!(world.step(at(0)), Ok(Turn::Settled));
    assert_eq!(world.live(), 3, "the ender, the middle proc and its leaf");
    assert_eq!(world.step(at(5)), Ok(Turn::Settled));
    // The note from the step that ended them comes first: the cancel
    // waits for that step to return.
    assert_eq!(world.state().tags(), [1, 3, 2]);
    assert_eq!(world.live(), 1, "the ender alone is left");
    assert!(!world.core.is_open(end));
    assert_eq!(world.step(at(8)), Ok(Turn::Settled));
    assert_eq!(world.state().tags(), [1, 3, 2, 4]);
}

/// An end let go of can be taken by another proc and stays open when
/// the proc that let it go retires.
#[test]
fn a_taken_end_moves_and_one_let_go_outlives_its_proc() {
    let mut world = logged();
    let (end, _peer) = world.link(None);
    // Releases `end` at 0, then is done at 3 without touching it again.
    let first = world.spawn(
        None,
        script(move |env| {
            if env.now() == at(3) {
                return Poll::Ready(());
            }
            assert_eq!(env.recv(end), Ok(None));
            env.let_go(end);
            env.wake_at(at(3)).unwrap();
            Poll::Pending
        }),
    );
    world.give(end, first);
    // At 1, takes `end`, reads nothing, and lets it go.
    world.spawn(
        None,
        script(move |env| {
            if env.now() < at(1) {
                env.wake_at(at(1)).unwrap();
                return Poll::Pending;
            }
            env.take(end);
            assert_eq!(env.recv(end), Ok(None));
            env.let_go(end);
            note(env, 1);
            Poll::Ready(())
        }),
    );
    assert_eq!(world.step(at(0)), Ok(Turn::Settled));
    assert_eq!(world.step(at(1)), Ok(Turn::Settled));
    assert_eq!(world.state().tags(), [1]);
    let view = world.view();
    let link = view.links().next().expect("the link is there");
    assert_eq!(link.ends[0].owner, None, "let go of");
    assert!(
        !link.ends[0].recv_wait,
        "its first owner waits there no more"
    );
    assert_eq!(world.step(at(3)), Ok(Turn::Settled));
    assert!(world.core.is_open(end), "it belongs to no proc");
    // The world's owner closes it.
    world.close(end);
    assert!(!world.core.is_open(end));
}

/// An end that belongs to no proc is the taker's, and taking it again
/// changes nothing: the taker uses it, and it closes when the taker
/// retires.
#[test]
fn a_taken_end_belongs_to_its_proc_and_closes_when_it_retires() {
    let mut world = logged();
    let (end, peer) = world.link(None);
    let sender = world.spawn(
        None,
        script(move |env| {
            if env.now() == at(0) {
                env.send(peer, Packet::new([7])).unwrap();
                env.wake_at(at(1)).unwrap();
                return Poll::Pending;
            }
            assert_eq!(env.recv(peer), Ok(Some(Packet::new([8]))));
            assert_eq!(env.recv(peer), Err(Closed));
            Poll::Ready(())
        }),
    );
    world.give(peer, sender);
    world.spawn(
        None,
        script(move |env| {
            env.take(end);
            env.take(end);
            assert_eq!(env.recv(end), Ok(Some(Packet::new([7]))));
            env.send(end, Packet::new([8])).unwrap();
            Poll::Ready(())
        }),
    );
    assert_eq!(world.step(at(0)), Ok(Turn::Settled));
    assert!(!world.core.is_open(end));
    assert_eq!(world.step(at(1)), Ok(Turn::Settled));
    assert_eq!(world.live(), 0);
}

/// The world's owner cancels a proc, its children first.
#[test]
fn the_owner_cancels_a_proc_children_first() {
    let mut world = logged();
    let (end, _peer) = world.link(None);
    let middle = world.spawn(
        None,
        Middle {
            end,
            started: false,
        },
    );
    world.give(end, middle);
    assert_eq!(world.step(at(0)), Ok(Turn::Settled));
    world.cancel(middle);
    assert_eq!(world.state().tags(), [3, 2]);
    assert_eq!(world.live(), 0);
    // A proc that has retired is passed over.
    world.cancel(middle);
    assert_eq!(world.live(), 0);
}

#[test]
fn an_end_closes_when_the_proc_it_belongs_to_retires() {
    let mut world = logged();
    let (end, peer) = world.link(None);
    // Reads what comes, then notes the close as 9.
    spawn_with(
        &mut world,
        &[peer],
        script(move |env| {
            loop {
                match env.recv(peer) {
                    Ok(Some(packet)) => note(env, u32::from(packet[0])),
                    Ok(None) => return Poll::Pending,
                    Err(Closed) => {
                        note(env, 9);
                        return Poll::Ready(());
                    }
                }
            }
        }),
    );
    // Sends at 0 and at 10, and is done at 20.
    let owner = world.spawn(
        None,
        script(move |env| {
            let now = env.now();
            if now == at(20) {
                return Poll::Ready(());
            }
            env.send(end, Packet::new([1])).unwrap();
            env.wake_at(now + ms(10)).unwrap();
            Poll::Pending
        }),
    );
    world.give(end, owner);
    assert_eq!(world.step(at(0)), Ok(Turn::Settled));
    assert!(world.core.is_open(end));
    assert_eq!(world.step(at(10)), Ok(Turn::Settled));
    assert!(world.core.is_open(end));
    assert_eq!(world.step(at(20)), Ok(Turn::Settled));
    // The proc it was handed to is done, and the end closed with it.
    assert_eq!(world.state().tags(), [1, 1, 9]);
    assert!(!world.core.is_open(end));
    assert_eq!(world.live(), 0);
}

#[test]
fn a_proc_waiting_for_a_take_is_readied_by_the_take_and_by_nothing_else() {
    let mut world = logged();
    let (mine, theirs) = world.link(None);
    // Notes 1 each time it is stepped. It sends two packets once, and
    // then each step waits for the other end to take one.
    let mut sent = false;
    spawn_with(
        &mut world,
        &[mine],
        script(move |env| {
            note(env, 1);
            if !sent {
                sent = true;
                env.send(mine, Packet::new([1])).unwrap();
                env.send(mine, Packet::new([2])).unwrap();
            }
            env.wait_taken(mine);
            Poll::Pending
        }),
    );
    // At 5 it does nothing but note 2. At 10 it takes a packet and notes
    // 3. At 15 it sends a packet to the waiting proc and notes 4. At 20
    // it closes its end and notes 5.
    let mut turn = 0;
    spawn_with(
        &mut world,
        &[theirs],
        script(move |env| {
            turn += 1;
            match turn {
                1 => {}
                2 => note(env, 2),
                3 => {
                    assert!(env.recv(theirs).unwrap().is_some());
                    note(env, 3);
                }
                4 => {
                    env.send(theirs, Packet::new([3])).unwrap();
                    note(env, 4);
                }
                _ => {
                    env.close(theirs);
                    note(env, 5);
                    return Poll::Ready(());
                }
            }
            env.wake_at(at(5 * turn)).unwrap();
            Poll::Pending
        }),
    );
    assert_eq!(world.step(at(0)), Ok(Turn::Settled));
    assert_eq!(world.state().tags(), [1]);
    // A step of the other end that takes nothing does not ready it.
    assert_eq!(world.step(at(5)), Ok(Turn::Settled));
    assert_eq!(world.state().tags(), [1, 2]);
    // The take readies it, in the same step.
    assert_eq!(world.step(at(10)), Ok(Turn::Settled));
    assert_eq!(world.state().tags(), [1, 2, 3, 1]);
    // A packet sent to it is not what it waits for.
    assert_eq!(world.step(at(15)), Ok(Turn::Settled));
    assert_eq!(world.state().tags(), [1, 2, 3, 1, 4]);
    // A close of the other end readies it.
    assert_eq!(world.step(at(20)), Ok(Turn::Settled));
    assert_eq!(world.state().tags(), [1, 2, 3, 1, 4, 5, 1]);
}

#[test]
fn ends_a_proc_makes_are_its_own_until_it_hands_them_on() {
    let mut world = logged();
    let (kept, _other) = world.link(None);
    let mut made = None;
    let maker = world.spawn(
        None,
        script(move |env| {
            let Some(mine) = made else {
                let (mine, theirs) = env.link(None);
                made = Some(mine);
                let reader = env.spawn(recv(theirs));
                env.give(theirs, reader);
                env.send(mine, Packet::new([1])).unwrap();
                env.wake_at(at(5)).unwrap();
                return Poll::Pending;
            };
            // The reader read its packet and is done, and the end it was
            // handed closed with it.
            if env.recv(mine) == Err(Closed) {
                note(env, 1);
            }
            Poll::Ready(())
        }),
    );
    world.give(kept, maker);
    assert_eq!(world.step(at(0)), Ok(Turn::Settled));
    assert_eq!(world.live(), 1);
    assert_eq!(world.step(at(5)), Ok(Turn::Settled));
    assert_eq!(world.state().tags(), [1]);
    // The end it was handed closed when it was done.
    assert!(!world.core.is_open(kept));
}

/// A world in which a proc handed one end of a link retires, leaving the
/// closed end named for it while the other end stays open, and then a
/// new proc is spawned: the retired proc's end, the new proc, and the
/// end still open.
fn retired_owner_then_spawn(world: &mut World<Log, Proc<Log>>) -> (ProcId, ProcId, LinkEnd) {
    let (handed, open) = world.link(None);
    let retired = world.spawn(None, script(|_| Poll::Ready(())));
    world.give(handed, retired);
    assert_eq!(world.step(at(0)), Ok(Turn::Settled));
    assert!(!world.view().is_live(retired));
    let spawned = world.spawn(None, sleep(ms(5)));
    (retired, spawned, open)
}

/// Whether an end of some link still names `id` as its owner.
fn names_owner(world: &World<Log, Proc<Log>>, id: ProcId) -> bool {
    world
        .view()
        .links()
        .flat_map(|link| link.ends)
        .any(|end| end.owner == Some(id))
}

#[test]
fn the_ends_of_a_retired_proc_belong_to_no_proc() {
    let mut world = logged();
    let (retired, spawned, open) = retired_owner_then_spawn(&mut world);
    assert_ne!(retired, spawned, "a new proc has an id of its own");
    assert!(!names_owner(&world, retired));
    assert!(world.core.owners_hold());
    // The link goes with both its ends closed.
    world.close(open);
    assert!(world.core.owners_hold());
}

#[cfg(feature = "explore")]
#[test]
fn a_reused_id_meets_no_end_of_the_proc_that_had_it() {
    let mut world = logged();
    world.set_mutation(super::Mutation::ReusesIds);
    let (retired, spawned, open) = retired_owner_then_spawn(&mut world);
    assert_eq!(retired, spawned, "the new proc has the retired one's id");
    assert!(!names_owner(&world, spawned));
    assert!(world.core.owners_hold());
    world.close(open);
    assert!(world.core.owners_hold());
}

/// A link whose limit is above half of what a count holds, with its queue
/// nearly full: a packet that would take the queue past the limit is
/// refused, and the queue's count stays as it was.
#[test]
fn a_nearly_full_queue_under_a_huge_limit_refuses_what_would_pass_it() {
    let mut world = logged();
    let limit = usize::MAX - 1;
    let (end, peer) = world.link(Some(limit));
    // A queue this full would take more memory than there is, so the test
    // sets its count. Only the link's limit is asked of it: a packet the
    // limit refuses never reaches the budget nodes.
    let held = limit - 8;
    world
        .core
        .links
        .rest_mut(peer.link)
        .expect("the link is here")
        .end_mut(peer.side)
        .held = held;
    spawn_with(
        &mut world,
        &[end],
        script(move |env| {
            let sent = env.send(end, Packet::new([1; 16]));
            assert!(sent.is_err(), "the packet does not fit under the limit");
            note(env, 1);
            Poll::Ready(())
        }),
    );
    assert_eq!(world.step(at(0)), Ok(Turn::Settled));
    assert_eq!(world.state().tags(), [1]);
    let ends = world.core.links.rest(peer.link).expect("the link is here");
    assert_eq!(ends.end(peer.side).held, held, "nothing was queued");
}

#[test]
fn a_full_link_refuses_and_a_read_wakes_the_sender() {
    let mut world = logged();
    // Room for one one-byte packet.
    let (end, peer) = world.link(Some(PACKET_COST + 1));
    let mut queued: VecDeque<u8> = VecDeque::from([1, 2, 3]);
    spawn_with(
        &mut world,
        &[end],
        script(move |env| {
            while let Some(&byte) = queued.front() {
                match env.send(end, Packet::new([byte])) {
                    Ok(()) => {
                        queued.pop_front();
                        note(env, u32::from(byte));
                    }
                    Err(packet) => {
                        assert_eq!(packet[0], byte, "a refused packet is handed back");
                        return Poll::Pending;
                    }
                }
            }
            Poll::Ready(())
        }),
    );
    let mut napped = false;
    spawn_with(
        &mut world,
        &[peer],
        script(move |env| {
            if !napped {
                napped = true;
                env.wake_at(at(10)).unwrap();
                return Poll::Pending;
            }
            loop {
                match env.recv(peer) {
                    Ok(Some(packet)) => note(env, 100 + u32::from(packet[0])),
                    Ok(None) => return Poll::Pending,
                    Err(Closed) => return Poll::Ready(()),
                }
            }
        }),
    );
    assert_eq!(world.step(at(0)), Ok(Turn::Settled));
    assert_eq!(world.state().tags(), [1]);
    assert_eq!(world.step(at(10)), Ok(Turn::Settled));
    // Each read made room, and the sender sent the next in the same step.
    assert_eq!(world.state().tags(), [1, 101, 2, 102, 3, 103]);
}

#[test]
fn a_closed_link_gives_what_was_sent_then_closed() {
    let mut world = logged();
    let (end, peer) = world.link(None);
    spawn_with(
        &mut world,
        &[end],
        script(move |env| {
            env.send(end, Packet::new([1])).unwrap();
            env.send(end, Packet::new([2])).unwrap();
            env.close(end);
            // Sent into a closed link: dropped.
            assert!(env.send(end, Packet::new([3])).is_ok());
            assert_eq!(env.recv(end), Err(Closed));
            Poll::Ready(())
        }),
    );
    spawn_with(
        &mut world,
        &[peer],
        script(move |env| {
            loop {
                match env.recv(peer) {
                    Ok(Some(packet)) => note(env, u32::from(packet[0])),
                    Ok(None) => return Poll::Pending,
                    Err(Closed) => break,
                }
            }
            // Sent toward the closed end: dropped too.
            assert!(env.send(peer, Packet::new([4])).is_ok());
            note(env, 9);
            Poll::Ready(())
        }),
    );
    assert_eq!(world.step(at(0)), Ok(Turn::Settled));
    assert_eq!(world.state().tags(), [1, 2, 9]);
}

/// A world's state with a queue of what its procs have for its owner.
#[derive(Default)]
struct Outbox {
    log: Log,
    sent: VecDeque<u32>,
}

impl AsMut<Log> for Outbox {
    fn as_mut(&mut self) -> &mut Log {
        &mut self.log
    }
}

#[test]
fn procs_and_the_owner_share_the_state() {
    let mut world: World<Outbox, Proc<Outbox>> = World::new(Outbox::default());
    world.state_mut().sent.push_back(1);
    world.spawn(
        None,
        script::<Outbox>(|env| {
            let first = env.state().sent.pop_front().unwrap();
            env.state().sent.push_back(first + 10);
            env.state().sent.push_back(first + 20);
            Poll::Ready(())
        }),
    );
    assert_eq!(world.step(at(0)), Ok(Turn::Settled));
    // What the proc left comes out in the order it was put in.
    assert_eq!(world.state_mut().sent.pop_front(), Some(11));
    assert_eq!(world.state_mut().sent.pop_front(), Some(21));
    assert_eq!(world.state_mut().sent.pop_front(), None);
}

/// A world's state with requests of the outside and their answers.
#[derive(Default)]
struct Asking {
    log: Log,
    requests: VecDeque<(AskId, u32)>,
    answers: Vec<(AskId, u64)>,
}

impl AsMut<Log> for Asking {
    fn as_mut(&mut self) -> &mut Log {
        &mut self.log
    }
}

#[test]
fn an_ask_is_answered_and_its_proc_readied() {
    let mut world: World<Asking, Proc<Asking>> = World::new(Asking::default());
    let mut asked = None;
    world.spawn(
        None,
        script::<Asking>(move |env| {
            let id = *asked.get_or_insert_with(|| {
                let id = env.ask();
                env.state().requests.push_back((id, 7));
                id
            });
            if !env.answered(id) {
                return Poll::Pending;
            }
            let &(_, answer) = env
                .state()
                .answers
                .iter()
                .find(|(answered, _)| *answered == id)
                .unwrap();
            note(env, u32::try_from(answer).unwrap());
            Poll::Ready(())
        }),
    );
    assert_eq!(world.step(at(0)), Ok(Turn::Settled));
    assert_eq!(world.deadline(), None);
    let (id, request) = world.state_mut().requests.pop_front().unwrap();
    world.state_mut().answers.push((id, u64::from(request) * 2));
    world.answer(id);
    assert_eq!(world.deadline(), Some(at(0)));
    assert_eq!(world.step(at(5)), Ok(Turn::Settled));
    assert_eq!(world.state().log.0, [(14, at(5))]);
    assert_eq!(world.live(), 0);
    // An answer to an ask whose proc is gone readies nothing.
    world.answer(id);
    assert_eq!(world.deadline(), None);
}

#[test]
fn an_ask_waited_on_again_keeps_its_id_and_readies_its_proc_for_each_answer() {
    let mut world: World<Asking, Proc<Asking>> = World::new(Asking::default());
    let mut asked = None;
    world.spawn(
        None,
        script::<Asking>(move |env| {
            let id = match asked {
                Some(id) => id,
                None => {
                    let id = env.ask();
                    env.state().requests.push_back((id, 0));
                    asked = Some(id);
                    id
                }
            };
            // Notes 1 for each answer taken, under the same id each time.
            if env.ask_again(id) == Some(true) {
                note(env, 1);
            }
            Poll::Pending
        }),
    );
    assert_eq!(world.step(at(0)), Ok(Turn::Settled));
    assert_eq!(world.deadline(), None, "it waits for the answer");
    let (id, _) = world.state_mut().requests.pop_front().unwrap();
    for round in 1..=3 {
        world.answer(id);
        assert_eq!(world.deadline(), Some(world.now()), "the answer readies it");
        assert_eq!(world.step(at(round)), Ok(Turn::Settled));
        assert_eq!(world.state().log.0.len(), round as usize);
        assert_eq!(world.deadline(), None, "it waits for the next answer");
    }
    assert_eq!(world.view().asks().count(), 1, "one ask, kept");
}

/// An ask kept outside the procs' steps goes when the outside forgets it:
/// its proc keeps it no longer, and an answer to it readies nothing.
#[test]
fn an_ask_the_outside_forgets_is_kept_no_longer() {
    let mut world: World<Asking, Proc<Asking>> = World::new(Asking::default());
    let mut asked = None;
    world.spawn(
        None,
        script::<Asking>(move |env| {
            let id = *asked.get_or_insert_with(|| {
                let id = env.ask();
                env.state().requests.push_back((id, 0));
                id
            });
            // Notes how many asks the proc keeps, each time it is stepped.
            let kept = u32::try_from(env.asks()).unwrap();
            note(env, kept);
            let _ = env.ask_again(id);
            env.wake_at(env.now() + Duration::from_millis(1)).unwrap();
            Poll::Pending
        }),
    );
    assert_eq!(world.step(at(0)), Ok(Turn::Settled));
    let (id, _) = world.state_mut().requests.pop_front().unwrap();
    world.forget(id);
    assert_eq!(world.view().asks().count(), 0);
    world.answer(id);
    assert_eq!(
        world.deadline(),
        Some(at(1)),
        "the answer readied nothing: only the proc's own wake is due"
    );
    assert_eq!(world.step(at(1)), Ok(Turn::Settled));
    assert_eq!(world.state().log.0, [(1, at(0)), (0, at(1))]);
}

/// Charges `need` bytes, holds them until `until`, then gives them back.
/// Notes its tag when it gets its charge.
fn charger(tag: u32, need: usize, until: Instant) -> Proc<Log> {
    let mut held = None;
    script(move |env| {
        if let Some(charge) = held.take() {
            env.release(charge);
            return Poll::Ready(());
        }
        let Some(charge) = env.charge(need) else {
            return Poll::Pending;
        };
        note(env, tag);
        held = Some(charge);
        env.wake_at(until).unwrap();
        Poll::Pending
    })
}

/// A proc that makes a node of `limit` bytes and spawns `parts` into it,
/// then waits until 1000.
fn in_budget(limit: usize, parts: Vec<Proc<Log>>) -> Proc<Log> {
    let mut parts = Some(parts);
    script(move |env| {
        if let Some(parts) = parts.take() {
            let budget = env.child_budget(limit);
            for part in parts {
                env.spawn_in(budget, part);
            }
        }
        env.wake_at(at(1000)).unwrap();
        Poll::Pending
    })
}

#[test]
fn a_refused_charge_waits_until_room_frees() {
    let mut world = logged();
    world.spawn(
        None,
        in_budget(100, vec![charger(1, 60, at(10)), charger(2, 60, at(20))]),
    );
    assert_eq!(world.step(at(0)), Ok(Turn::Settled));
    // The second charge did not fit beside the first.
    assert_eq!(world.state().0, [(1, at(0))]);
    assert_eq!(world.deadline(), Some(at(10)));
    assert_eq!(world.step(at(10)), Ok(Turn::Settled));
    // The first gave its charge back at 10, and the second got one then.
    assert_eq!(world.state().0, [(1, at(0)), (2, at(10))]);
    assert_eq!(world.deadline(), Some(at(20)));
}

/// Tries to charge `need` bytes with `try_charge`, and, when it is
/// refused, looks again at `again`. Notes its tag when it gets its charge,
/// which it then holds.
fn trier(tag: u32, need: usize, again: Instant) -> Proc<Log> {
    let mut held = None;
    script(move |env| {
        if held.is_some() {
            return Poll::Pending;
        }
        match env.room().try_charge(need) {
            Some(charge) => {
                note(env, tag);
                held = Some(charge);
            }
            None => env.wake_at(again).unwrap(),
        }
        Poll::Pending
    })
}

/// A charge tried with `try_charge` that does not fit is refused and
/// declares no wait: the room the holder frees at 10 does not ready the
/// trier, which gets its charge only when it looks again at 20.
#[test]
fn a_tried_charge_that_does_not_fit_is_refused_and_waits_for_nothing() {
    let mut world = logged();
    world.spawn(
        None,
        in_budget(100, vec![charger(1, 60, at(10)), trier(2, 60, at(20))]),
    );
    assert_eq!(world.step(at(0)), Ok(Turn::Settled));
    assert_eq!(world.state().0, [(1, at(0))], "refused at the limit");
    assert_eq!(world.deadline(), Some(at(10)));
    assert_eq!(world.step(at(10)), Ok(Turn::Settled));
    assert_eq!(
        world.state().0,
        [(1, at(0))],
        "the freed room readied no one"
    );
    assert_eq!(world.deadline(), Some(at(20)));
    assert_eq!(world.step(at(20)), Ok(Turn::Settled));
    assert_eq!(
        world.state().0,
        [(1, at(0)), (2, at(20))],
        "the next try fits in the freed room"
    );
}

/// The view's room fit says what the core does: a proc waiting for room
/// whose charge the view says fits is ready, and a proc stepped while it
/// waits takes its charge exactly when the view said it fits.
#[test]
fn the_room_fit_view_says_what_a_charge_does() {
    let mut world = logged();
    world.spawn(
        None,
        in_budget(
            10,
            vec![
                charger(1, 6, at(10)),
                charger(2, 8, at(20)),
                charger(3, 1, at(30)),
            ],
        ),
    );
    let mut waits = 0;
    for now in [0, 10, 20, 30] {
        world.advance(at(now)).unwrap();
        loop {
            let view = world.view();
            for proc in view.procs() {
                if let Some(need) = proc.room {
                    waits += 1;
                    assert!(!view.room_fits(proc.id, need) || proc.queued);
                }
            }
            let Some(next) = view.ready().find(|&id| view.is_live(id)) else {
                break;
            };
            let fits = view
                .procs()
                .find(|proc| proc.id == next)
                .and_then(|proc| proc.room)
                .map(|need| view.room_fits(next, need));
            let charged = world.state().tags().len();
            assert_eq!(world.step_one().map(|stepped| stepped.id), Some(next));
            if let Some(fits) = fits {
                assert_eq!(world.state().tags().len() > charged, fits);
            }
        }
    }
    assert!(waits > 0, "a charge waited for room");
    assert_eq!(world.state().tags().len(), 3, "every charge went through");
}

#[test]
fn a_release_too_small_wakes_nothing_and_waiters_go_oldest_first() {
    let mut world = logged();
    // Holds 30 until 10 and 70 until 20, filling the node.
    let mut held: Vec<Charge> = Vec::new();
    let holder = script(move |env| {
        if held.is_empty() {
            held.push(env.charge(30).unwrap());
            held.push(env.charge(70).unwrap());
            env.wake_at(at(10)).unwrap();
            return Poll::Pending;
        }
        let charge = held.remove(0);
        env.release(charge);
        if held.is_empty() {
            return Poll::Ready(());
        }
        env.wake_at(at(20)).unwrap();
        Poll::Pending
    });
    // Notes 10 plus its tag each time it is stepped, and its tag once it
    // has its charge, which it keeps.
    let waiter = |tag: u32, need: usize| {
        let mut charge = None;
        script(move |env| {
            note(env, 10 + tag);
            match env.charge(need) {
                Some(got) => {
                    note(env, tag);
                    charge = Some(got);
                    env.wake_at(at(1000)).unwrap();
                }
                None => assert!(charge.is_none()),
            }
            Poll::Pending
        })
    };
    world.spawn(
        None,
        in_budget(
            100,
            vec![holder, waiter(1, 50), waiter(2, 50), waiter(3, 80)],
        ),
    );
    assert_eq!(world.step(at(0)), Ok(Turn::Settled));
    assert_eq!(world.state().tags(), [11, 12, 13]);
    // Thirty bytes free: none of the three fits, so none is stepped.
    assert_eq!(world.step(at(10)), Ok(Turn::Settled));
    assert_eq!(world.state().tags(), [11, 12, 13]);
    // A hundred: the first two fit together and are readied, oldest
    // first, and take 50 each. The third does not fit beside them, so it
    // is not stepped.
    assert_eq!(world.step(at(20)), Ok(Turn::Settled));
    assert_eq!(world.state().tags(), [11, 12, 13, 11, 1, 12, 2]);
}

/// A proc that asks for `need` bytes each time it is stepped until it
/// has them: it notes its tag when it gets them and 100 plus its tag
/// each time it is refused.
fn asker(tag: u32, need: usize) -> Proc<Log> {
    let mut held = None;
    script(move |env| {
        if held.is_none() {
            match env.charge(need) {
                Some(got) => {
                    note(env, tag);
                    held = Some(got);
                }
                None => note(env, 100 + tag),
            }
        }
        env.wake_at(at(1000)).unwrap();
        Poll::Pending
    })
}

#[test]
fn a_release_readies_only_the_waiters_that_fit_together() {
    let mut world = logged();
    // Four askers of 60 bytes each wait behind a holder of all 100. When
    // the holder lets go, each would fit by itself, but only one fits.
    let parts = vec![
        charger(9, 100, at(10)),
        asker(1, 60),
        asker(2, 60),
        asker(3, 60),
        asker(4, 60),
    ];
    world.spawn(None, in_budget(100, parts));
    assert_eq!(world.step(at(0)), Ok(Turn::Settled));
    let before = world.state().tags().len();
    assert_eq!(world.step(at(10)), Ok(Turn::Settled));
    let after = world.state().tags()[before..].to_vec();
    let refused = after.iter().filter(|&&tag| tag > 100).count();
    assert_eq!(refused, 0, "no asker is stepped only to be refused");
    assert_eq!(after, [1], "the oldest asker gets its bytes");
}

#[test]
fn a_readied_waiter_that_gives_up_readies_the_next() {
    let mut world = logged();
    // The first asker is readied when the holder lets go, then gives up
    // without charging: the room it would have taken goes to the second.
    let mut asked = false;
    let quitter = script(move |env| {
        if !asked {
            asked = true;
            assert!(env.charge(60).is_none());
            return Poll::Pending;
        }
        note(env, 1);
        env.wake_at(at(1000)).unwrap();
        Poll::Pending
    });
    let parts = vec![charger(9, 100, at(10)), quitter, asker(2, 60)];
    world.spawn(None, in_budget(100, parts));
    assert_eq!(world.step(at(0)), Ok(Turn::Settled));
    assert_eq!(world.step(at(10)), Ok(Turn::Settled));
    assert!(world.state().tags().ends_with(&[1, 2]));
}

#[test]
fn a_readied_waiter_that_charges_less_readies_the_next() {
    let mut world = logged();
    // The first asker is readied for 60 bytes but takes 30: the 60 the
    // second asks for fit beside them.
    let mut asked = false;
    let mut held = None;
    let smaller = script(move |env| {
        if !asked {
            asked = true;
            assert!(env.charge(60).is_none());
            return Poll::Pending;
        }
        if held.is_none() {
            held = env.charge(30);
            note(env, 1);
        }
        env.wake_at(at(1000)).unwrap();
        Poll::Pending
    });
    let parts = vec![charger(9, 100, at(10)), smaller, asker(2, 60)];
    world.spawn(None, in_budget(100, parts));
    assert_eq!(world.step(at(0)), Ok(Turn::Settled));
    assert_eq!(world.step(at(10)), Ok(Turn::Settled));
    assert!(world.state().tags().ends_with(&[1, 2]));
}

#[test]
fn a_charge_larger_than_the_whole_limit_waits_for_its_own_timer() {
    let mut world = logged();
    let mut waiting = charge(200);
    let mut armed = false;
    let part = script(move |env| {
        if let Poll::Ready(got) = waiting.step(env) {
            env.release(got);
            note(env, 1);
            return Poll::Ready(());
        }
        if !armed {
            armed = true;
            env.wake_at(at(50)).unwrap();
            return Poll::Pending;
        }
        if env.now() >= at(50) {
            note(env, 2);
            return Poll::Ready(());
        }
        Poll::Pending
    });
    world.spawn(None, in_budget(100, vec![part]));
    assert_eq!(world.step(at(0)), Ok(Turn::Settled));
    assert_eq!(world.deadline(), Some(at(50)));
    assert_eq!(world.step(at(50)), Ok(Turn::Settled));
    // Nothing refused it: it waited, and its timer ended the wait.
    assert_eq!(world.state().0, [(2, at(50))]);
}

/// A world's state with a budget node and a charge its procs leave there.
#[derive(Default)]
struct Nodes {
    log: Log,
    outer: Option<BudgetId>,
    stray: Option<Charge>,
}

impl AsMut<Log> for Nodes {
    fn as_mut(&mut self) -> &mut Log {
        &mut self.log
    }
}

#[test]
fn what_a_link_queues_counts_against_the_node_of_the_proc_that_made_it() {
    let mut world = logged();
    let each = roomy(0).chunk().capacity() + PACKET_COST;
    // In a node with room for three packets, sends until one is refused,
    // at most ten, and notes how many went; then notes whether a charge of
    // one packet's worth fits.
    let part = script(move |env| {
        let (mine, _theirs) = env.link(None);
        let mut sent = 0;
        while sent < 10 && env.send(mine, roomy(0)).is_ok() {
            sent += 1;
        }
        note(env, sent);
        let charge = env.charge(each);
        note(env, u32::from(charge.is_some()));
        if let Some(charge) = charge {
            env.release(charge);
        }
        env.wake_at(at(100)).unwrap();
        Poll::Pending
    });
    world.spawn(None, in_budget(3 * each, vec![part]));
    assert_eq!(world.step(at(0)), Ok(Turn::Settled));
    // Three went, and the node had no room left for the charge.
    assert_eq!(world.state().tags(), [3, 0]);
}

/// Two procs that each hold 50 of a node of 100 for 10 ms (11 for the
/// second), give it back and charge again, until 200, beside one that
/// waits for 80 from the start: the times it got them, in a world whose
/// skip bound is `skips`.
fn large_under_small_traffic(skips: usize) -> Vec<Instant> {
    let mut world = logged().with_room_skip_bound(skips);
    let small = |slower: u64| {
        let mut held: Option<Charge> = None;
        script(move |env| {
            if let Some(charge) = held.take() {
                env.release(charge);
            }
            if env.now() >= at(200) {
                return Poll::Ready(());
            }
            if let Some(charge) = env.charge(50) {
                held = Some(charge);
                env.wake_at(env.now() + ms(10 + slower)).unwrap();
            }
            Poll::Pending
        })
    };
    // Waits for 80, and notes when it gets them.
    let big = script(|env| match env.charge(80) {
        Some(charge) => {
            note(env, 80);
            env.release(charge);
            Poll::Ready(())
        }
        None => Poll::Pending,
    });
    world.spawn(None, in_budget(100, vec![small(0), small(1), big]));
    while let Some(now) = world.deadline().filter(|&now| now < at(200)) {
        assert_eq!(world.step(now), Ok(Turn::Settled));
    }
    world.state().0.iter().map(|&(_, when)| when).collect()
}

#[test]
fn a_reservation_collects_room_for_a_large_wait_under_small_traffic() {
    // The small charges at 10 and 11 pass the wait, which then holds the
    // reservation: the first small one's charge at 20 would eat into its
    // 80, and waits, and at 22 the second gives its 50 back and the large
    // wait has the whole node.
    assert_eq!(large_under_small_traffic(2), [at(22)]);
    // With a bound the traffic never reaches, the small charges take the
    // room back each time it frees, and the large wait gets none.
    assert_eq!(large_under_small_traffic(1000), []);
}

/// Asks the outside once, and counts the answer.
#[derive(Debug, Default, PartialEq, Eq, Hash, Fork)]
struct Asks {
    requests: Vec<AskId>,
    got: u32,
}

#[derive(Debug, PartialEq, Eq, Hash, Fork)]
struct Asker(Option<AskId>);

impl Step<Asks, Asker> for Asker {
    type Output = ();

    fn step(&mut self, env: &mut Env<'_, Asks, Asker>) -> Poll<()> {
        let id = match self.0 {
            Some(id) => id,
            None => {
                let id = env.ask();
                env.state().requests.push(id);
                self.0 = Some(id);
                id
            }
        };
        if !env.answered(id) {
            return Poll::Pending;
        }
        env.state().got += 1;
        Poll::Ready(())
    }
}

#[test]
fn a_fork_whose_owner_answers_its_asks_in_flight_goes_on() {
    let mut world: World<Asks, Asker> = World::new(Asks::default());
    world.spawn(None, Asker(None));
    assert_eq!(world.step(at(0)), Ok(Turn::Settled));
    // The owner took the request before the fork.
    let request = world.state_mut().requests.pop().unwrap();
    let mut fork = world.fork();
    for branch in [&mut world, &mut fork] {
        let in_flight: Vec<AskId> = branch.asks_in_flight().collect();
        assert_eq!(in_flight, [request]);
        for ask in in_flight {
            branch.answer(ask);
        }
        assert_eq!(lab(branch, &mut Edge::new()), Ok(()));
        assert_eq!(branch.state().got, 1);
        assert_eq!(branch.asks_in_flight().count(), 0);
    }
}

#[test]
fn a_child_node_counts_in_its_parent_and_retiring_it_gives_its_bytes_back() {
    let mut world: World<Nodes, Proc<Nodes>> = World::new(Nodes::default());
    let mut started = false;
    world.spawn(
        None,
        script::<Nodes>(move |env| {
            if started {
                // Gives back a charge whose node has retired: nothing.
                let stray = env.state().stray.take().unwrap();
                env.release(stray);
                return Poll::Ready(());
            }
            started = true;
            let outer = env.child_budget(100);
            env.state().outer = Some(outer);
            // Makes a node of 80 under the outer one, spawns a proc into
            // it that charges all 80 and keeps them, and is done at 10.
            env.spawn_in(
                outer,
                script(|env| {
                    if env.now() == at(10) {
                        return Poll::Ready(());
                    }
                    let inner = env.child_budget(80);
                    env.spawn_in(
                        inner,
                        script::<Nodes>(|env| {
                            let charge = env.charge(80).unwrap();
                            env.state().stray = Some(charge);
                            env.wake_at(at(100)).unwrap();
                            Poll::Pending
                        }),
                    );
                    env.wake_at(at(10)).unwrap();
                    Poll::Pending
                }),
            );
            env.wake_at(at(20)).unwrap();
            Poll::Pending
        }),
    );
    assert_eq!(world.step(at(0)), Ok(Turn::Settled));
    let outer = world.state().outer.unwrap();
    // The inner node's charge counts in the outer one.
    assert_eq!(world.core.room(outer), 20);
    // The proc that made the inner node is done at 10, which retires its
    // own node and the inner one under it, and gives the 80 back.
    assert_eq!(world.step(at(10)), Ok(Turn::Settled));
    assert_eq!(world.core.room(outer), 100);
    assert_eq!(world.step(at(20)), Ok(Turn::Settled));
    assert_eq!(world.live(), 0);
}

/// Rings the proc whose id the state names, once.
struct Rings(bool);

impl Step<Option<ProcId>, RingProc> for Rings {
    type Output = ();

    fn step(&mut self, env: &mut Env<'_, Option<ProcId>, RingProc>) -> Poll<()> {
        if !self.0 {
            self.0 = true;
            let sleeper = env.state().expect("the sleeper left its id");
            env.ring(sleeper);
            // A ring of itself is one more step, as `again` is.
            env.ring(env.id());
            return Poll::Pending;
        }
        Poll::Ready(())
    }
}

/// Leaves its id in the state and waits for nothing: done when it is
/// stepped a second time.
struct Sleeps(bool);

impl Step<Option<ProcId>, RingProc> for Sleeps {
    type Output = ();

    fn step(&mut self, env: &mut Env<'_, Option<ProcId>, RingProc>) -> Poll<()> {
        if self.0 {
            return Poll::Ready(());
        }
        self.0 = true;
        *env.state() = Some(env.id());
        Poll::Pending
    }
}

enum RingProc {
    Rings(Rings),
    Sleeps(Sleeps),
}

impl Step<Option<ProcId>, RingProc> for RingProc {
    type Output = ();

    fn step(&mut self, env: &mut Env<'_, Option<ProcId>, RingProc>) -> Poll<()> {
        match self {
            RingProc::Rings(part) => part.step(env),
            RingProc::Sleeps(part) => part.step(env),
        }
    }
}

#[test]
fn a_ring_steps_a_proc_that_waits_for_nothing() {
    let mut world: World<Option<ProcId>, RingProc> = World::new(None);
    let sleeper = world.spawn(None, RingProc::Sleeps(Sleeps(false)));
    assert_eq!(world.step(at(0)), Ok(Turn::Settled));
    // It left nothing to wait for, so nothing steps it.
    assert_eq!(world.deadline(), None);
    assert!(world.view().is_live(sleeper));
    let ringer = world.spawn(None, RingProc::Rings(Rings(false)));
    assert_eq!(world.step(at(0)), Ok(Turn::Settled));
    assert!(!world.view().is_live(sleeper), "the ring stepped it");
    assert!(!world.view().is_live(ringer), "its own ring stepped it");
    // A ring of a proc that has retired, by the owner or a proc, is heard
    // by none.
    world.ring(sleeper);
    assert_eq!(world.deadline(), None);
}

/// Waits for nothing, and notes each step it is given.
fn holder(tag: u32) -> Proc<Log> {
    script(move |env| {
        note(env, tag);
        Poll::Pending
    })
}

#[test]
fn a_step_lent_to_a_proc_charges_and_waits_as_that_proc() {
    let mut world = logged();
    let owner = world.spawn(None, holder(7));
    let mut held: Option<Charge> = None;
    let mut asked = false;
    let user = world.spawn(
        None,
        script(move |env| {
            let me = env.id();
            if let Some(charge) = held.take() {
                // Only the proc that holds it gives it back.
                let given = env.enter(owner, |env| {
                    assert_eq!(env.id(), owner);
                    env.release(charge);
                });
                assert_eq!(given, Some(()));
                return Poll::Ready(());
            }
            if !asked {
                asked = true;
                held = env
                    .enter(owner, |env| {
                        // A wait declared here is the owner's.
                        env.wake_at(at(5)).unwrap();
                        env.charge(10)
                    })
                    .flatten();
                assert!(held.is_some());
                assert_eq!(env.id(), me);
                env.wake_at(at(9)).unwrap();
            }
            Poll::Pending
        }),
    );
    assert_eq!(world.step(at(0)), Ok(Turn::Settled));
    assert_eq!(world.state().tags(), [7], "the owner's first step");
    assert_eq!(world.deadline(), Some(at(5)), "the wait is the owner's");
    assert_eq!(world.step(at(5)), Ok(Turn::Settled));
    assert_eq!(world.state().tags(), [7, 7], "its own step ran for it");
    assert!(world.view().is_live(user));
    assert_eq!(world.step(at(9)), Ok(Turn::Settled));
    assert!(
        !world.view().is_live(user),
        "no misstep: the owner gave back"
    );
    assert!(world.view().is_live(owner));
}

#[test]
fn the_owner_enters_a_proc_it_keeps_for_what_it_holds() {
    let mut world = logged();
    let keeper = world.spawn(None, holder(3));
    assert_eq!(world.step(at(0)), Ok(Turn::Settled));
    let (charge, end) = world
        .enter(keeper, |env| {
            let (mine, _other) = env.link(None);
            (env.charge(10).unwrap(), mine)
        })
        .unwrap();
    assert_eq!(charge.bytes(), 10);
    assert_eq!(world.enter(keeper, |env| env.release(charge)), Some(()));
    assert_eq!(world.step(at(0)), Ok(Turn::Settled));
    // What it made is its own, and goes with it.
    world.cancel(keeper);
    assert_eq!(world.enter(keeper, |_| ()), None);
    assert!(
        !world
            .view()
            .links()
            .flat_map(|link| link.ends)
            .any(|at| at.end == Some(end) && at.open)
    );
}

/// The end `end` of `world`'s first link, read from its view: how many
/// packets wait there.
fn queued_at(world: &World<Log, Proc<Log>>, end: LinkEnd) -> usize {
    world
        .view()
        .links()
        .flat_map(|link| link.ends)
        .find(|at| at.end == Some(end))
        .map_or(0, |at| at.queued)
}

#[test]
fn a_paid_receive_takes_a_packet_only_with_its_charge() {
    let mut world = logged();
    let each = roomy(0).chunk().capacity() + PACKET_COST;
    // A link the root pays for: a sender at one end sends two packets and
    // is done.
    let (theirs, mine) = world.link(None);
    let mut sent = false;
    spawn_with(
        &mut world,
        &[theirs],
        script(move |env| {
            if !sent {
                sent = true;
                env.send(theirs, roomy(1)).unwrap();
                env.send(theirs, roomy(2)).unwrap();
            }
            Poll::Ready(())
        }),
    );
    // A reader in a node with room for one packet: it keeps the first
    // packet's charge until 5 ms, so the second waits in the link.
    let mut held: Option<Charge> = None;
    let reader = script(move |env| {
        if env.now() >= at(5)
            && let Some(charge) = held.take()
        {
            env.release(charge);
        }
        loop {
            match env.recv_paid(mine) {
                Ok(Some((packet, charge))) => {
                    note(env, u32::from(packet[0]));
                    assert_eq!(charge.bytes(), each);
                    match held {
                        None => held = Some(charge),
                        Some(_) => env.release(charge),
                    }
                }
                Ok(None) => {
                    if held.is_some() {
                        env.wake_at(at(5)).unwrap();
                    }
                    return Poll::Pending;
                }
                Err(Closed) => {
                    if let Some(charge) = held.take() {
                        env.release(charge);
                    }
                    return Poll::Ready(());
                }
            }
        }
    });
    let mut reader = Some(reader);
    spawn_with(
        &mut world,
        &[mine],
        script(move |env| {
            if let Some(reader) = reader.take() {
                let node = env.child_budget(each);
                let child = env.spawn_in(node, reader);
                env.give(mine, child);
            }
            env.wake_at(at(100)).unwrap();
            Poll::Pending
        }),
    );
    assert_eq!(world.step(at(0)), Ok(Turn::Settled));
    assert_eq!(world.state().tags(), [1], "the second has no room yet");
    assert_eq!(queued_at(&world, mine), 1, "it stays in the link, in order");
    assert_eq!(world.step(at(5)), Ok(Turn::Settled));
    assert_eq!(
        world.state().tags(),
        [1, 2],
        "the room came, and with it the packet"
    );
    assert_eq!(queued_at(&world, mine), 0);
}

#[test]
fn a_proc_the_owner_spawns_into_a_node_charges_it() {
    let mut world = logged();
    let node = world.budget(10);
    // Each charges 6 and holds it for 1 ms, or notes that it did not fit.
    let part = || {
        let mut held: Option<Charge> = None;
        script(move |env| {
            if let Some(charge) = held.take() {
                env.release(charge);
                return Poll::Ready(());
            }
            held = env.room().try_charge(6);
            note(env, u32::from(held.is_some()));
            if held.is_none() {
                return Poll::Ready(());
            }
            env.wake_at(at(1)).unwrap();
            Poll::Pending
        })
    };
    world.spawn_in(node, part());
    world.spawn_in(node, part());
    assert_eq!(world.step(at(0)), Ok(Turn::Settled));
    assert_eq!(world.state().tags(), [1, 0], "the two share the node");
}

#[test]
fn a_paid_receive_within_one_node_is_always_taken() {
    let mut world = logged();
    let each = roomy(0).chunk().capacity() + PACKET_COST;
    let part = script(move |env| {
        // The link counts in this proc's own node, which its one packet
        // fills.
        let (a, b) = env.link(None);
        env.send(a, roomy(7)).unwrap();
        assert!(
            env.room().try_charge(1).is_none(),
            "the queue fills the node"
        );
        let (packet, charge) = env.recv_paid(b).unwrap().expect("the bytes only move");
        note(env, u32::from(packet[0]));
        assert!(
            env.room().try_charge(1).is_none(),
            "the charge fills it now"
        );
        env.release(charge);
        let one = env.room().try_charge(1).expect("given back");
        env.release(one);
        Poll::Ready(())
    });
    world.spawn(None, in_budget(each, vec![part]));
    assert_eq!(world.step(at(0)), Ok(Turn::Settled));
    assert_eq!(world.state().tags(), [7]);
}

#[test]
fn the_owner_rings_a_proc_for_what_it_put_in_the_state() {
    let mut world: World<Option<ProcId>, RingProc> = World::new(None);
    let sleeper = world.spawn(None, RingProc::Sleeps(Sleeps(false)));
    assert_eq!(world.step(at(0)), Ok(Turn::Settled));
    world.ring(sleeper);
    assert_eq!(world.deadline(), Some(at(0)));
    assert_eq!(world.step(at(0)), Ok(Turn::Settled));
    assert_eq!(world.live(), 0);
}

#[test]
fn a_charge_folded_into_another_counts_what_the_two_did() {
    let mut world = logged();
    let part = script(|env| {
        let mut kept = env.charge(30).unwrap();
        let more = env.charge(50).unwrap();
        assert!(env.absorb(&mut kept, more).is_ok());
        assert_eq!(kept.bytes(), 80);
        // The node of 100 holds 80, as before the fold.
        assert!(env.room().try_charge(21).is_none());
        let beside = env.room().try_charge(20).unwrap();
        env.release(beside);
        // The one charge gives back what the two held.
        env.release(kept);
        let whole = env.room().try_charge(100).unwrap();
        env.release(whole);
        note(env, 1);
        Poll::Ready(())
    });
    world.spawn(None, in_budget(100, vec![part]));
    assert_eq!(world.step(at(0)), Ok(Turn::Settled));
    assert_eq!(world.state().tags(), [1]);
}

#[test]
fn a_charge_resized_counts_its_new_bytes_and_no_others() {
    let mut world = logged();
    let part = script(|env| {
        let mut charge = env.charge(10).unwrap();
        assert!(env.resize(&mut charge, 60));
        assert_eq!(charge.bytes(), 60);
        // The node of 100 has room for 40 more, and no more.
        assert!(env.room().try_charge(41).is_none());
        let beside = env.room().try_charge(40).unwrap();
        env.release(beside);
        assert!(env.resize(&mut charge, 20));
        assert_eq!(charge.bytes(), 20);
        let beside = env.room().try_charge(80).unwrap();
        env.release(beside);
        // To the size it has: nothing changes.
        assert!(env.resize(&mut charge, 20));
        env.release(charge);
        let whole = env.room().try_charge(100).unwrap();
        env.release(whole);
        note(env, 1);
        Poll::Ready(())
    });
    world.spawn(None, in_budget(100, vec![part]));
    assert_eq!(world.step(at(0)), Ok(Turn::Settled));
    assert_eq!(world.state().tags(), [1]);
}

#[test]
fn a_charge_that_cannot_grow_stays_as_it_was_and_waits_for_the_difference() {
    let mut world = logged();
    let mut held: Option<Charge> = None;
    let holder = script(move |env| match held.take() {
        None => {
            held = Some(env.charge(50).unwrap());
            env.wake_at(at(10)).unwrap();
            Poll::Pending
        }
        Some(charge) => {
            env.release(charge);
            Poll::Ready(())
        }
    });
    let mut mine: Option<Charge> = None;
    let grower = script(move |env| {
        let charge = mine.get_or_insert_with(|| env.charge(30).unwrap());
        if !env.resize(charge, 80) {
            assert_eq!(charge.bytes(), 30, "a refused charge is as it was");
            return Poll::Pending;
        }
        assert_eq!(charge.bytes(), 80);
        note(env, 2);
        env.release(mine.take().unwrap());
        Poll::Ready(())
    });
    world.spawn(None, in_budget(100, vec![holder, grower]));
    assert_eq!(world.step(at(0)), Ok(Turn::Settled));
    // Nothing wakes the grower but the room it waits for.
    assert_eq!(world.deadline(), Some(at(10)));
    assert_eq!(world.step(at(10)), Ok(Turn::Settled));
    assert_eq!(world.state().0, [(2, at(10))]);
}

#[test]
fn again_steps_once_more_in_the_same_step() {
    let mut world = logged();
    let (end, _peer) = world.link(None);
    let mut left = 3u32;
    spawn_with(
        &mut world,
        &[end],
        script(move |env| {
            env.send(end, Packet::new([0])).unwrap();
            note(env, left);
            left -= 1;
            if left == 0 {
                return Poll::Ready(());
            }
            env.again();
            Poll::Pending
        }),
    );
    assert_eq!(world.step(at(0)), Ok(Turn::Settled));
    assert_eq!(world.state().tags(), [3, 2, 1]);
    assert_eq!(world.live(), 0);
}

#[test]
fn a_world_is_send_when_its_state_and_procs_are() {
    fn send<T: Send>() {}
    send::<World<Trace, Part>>();
}

// Forks.

/// What the procs of a forking world saw, in order.
#[derive(Debug, Default, PartialEq, Eq, Hash, Fork)]
struct Trace(Vec<(u32, Instant)>);

impl Trace {
    fn note<P>(env: &mut Env<'_, Trace, P>, tag: u32) {
        let now = env.now();
        env.state().0.push((tag, now));
    }
}

/// A packet whose capacity is well past its one byte, as a packet a stack
/// made in a larger buffer is: a queue counts its capacity.
fn roomy(byte: u8) -> Packet {
    let mut bytes = Vec::with_capacity(64);
    bytes.push(byte);
    Packet::new(bytes)
}

/// The procs of the forking test world, each built from the primitives.
#[derive(Debug, PartialEq, Eq, Hash, Fork)]
enum Part {
    /// Sends `left` roomy packets, numbered down, through a limited link,
    /// each as the link has room, then closes its end.
    Pinger {
        end: LinkEnd,
        left: u8,
        sending: Option<SendPacket>,
    },
    /// Reads a packet, notes it, and naps 3, until the link closes.
    Ponger {
        end: LinkEnd,
        reading: Recv,
        napping: Option<Sleep>,
    },
    /// Waits for `need` bytes in its node, notes its tag, holds them for
    /// `hold`, then gives them back.
    Hog {
        tag: u32,
        hold: u64,
        charging: Charging,
        holding: Option<(Charge, Sleep)>,
    },
    /// Makes a node of `limit` bytes, spawns a hog into it for each of
    /// `hogs` (tag, need, hold), and stays until they are done.
    Boss {
        limit: usize,
        hogs: Vec<(u32, usize, u64)>,
        waiting: Sleep,
    },
}

/// A boss of `limit` bytes over `hogs`.
fn boss(limit: usize, hogs: &[(u32, usize, u64)]) -> Part {
    Part::Boss {
        limit,
        hogs: hogs.to_vec(),
        waiting: sleep(ms(100)),
    }
}

impl Step<Trace, Part> for Part {
    type Output = ();

    fn step(&mut self, env: &mut Env<'_, Trace, Part>) -> Poll<()> {
        match self {
            Part::Pinger { end, left, sending } => loop {
                if let Some(send) = sending {
                    if send.step(env).is_pending() {
                        return Poll::Pending;
                    }
                    *sending = None;
                }
                if *left == 0 {
                    env.close(*end);
                    return Poll::Ready(());
                }
                *sending = Some(send(*end, roomy(*left)));
                *left -= 1;
            },
            Part::Ponger {
                end,
                reading,
                napping,
            } => loop {
                if let Some(nap) = napping {
                    if nap.step(env).is_pending() {
                        return Poll::Pending;
                    }
                    *napping = None;
                }
                match reading.step(env) {
                    Poll::Pending => return Poll::Pending,
                    Poll::Ready(Ok(packet)) => {
                        Trace::note(env, u32::from(packet[0]));
                        *reading = recv(*end);
                        *napping = Some(sleep(ms(3)));
                    }
                    Poll::Ready(Err(Closed)) => return Poll::Ready(()),
                }
            },
            Part::Hog {
                tag,
                hold,
                charging,
                holding,
            } => {
                if holding.is_none() {
                    let Poll::Ready(charge) = charging.step(env) else {
                        return Poll::Pending;
                    };
                    Trace::note(env, *tag);
                    *holding = Some((charge, sleep(ms(*hold))));
                }
                let (_, nap) = holding.as_mut().expect("set above");
                if nap.step(env).is_pending() {
                    return Poll::Pending;
                }
                let (charge, _) = holding.take().expect("set above");
                env.release(charge);
                Poll::Ready(())
            }
            Part::Boss {
                limit,
                hogs,
                waiting,
            } => {
                if !hogs.is_empty() {
                    let node = env.child_budget(*limit);
                    for (tag, need, hold) in hogs.drain(..) {
                        env.spawn_in(
                            node,
                            Part::Hog {
                                tag,
                                hold,
                                charging: charge(need),
                                holding: None,
                            },
                        );
                    }
                }
                waiting.step(env)
            }
        }
    }
}

/// A world with a pinger and a ponger on a link with room for one roomy
/// packet, set up by `more` too.
fn forking(more: impl FnOnce(&mut World<Trace, Part>)) -> World<Trace, Part> {
    let mut world = World::new(Trace::default());
    let limit = roomy(0).chunk().capacity() + PACKET_COST;
    let (end, peer) = world.link(Some(limit));
    spawn_with(
        &mut world,
        &[end],
        Part::Pinger {
            end,
            left: 4,
            sending: None,
        },
    );
    spawn_with(
        &mut world,
        &[peer],
        Part::Ponger {
            end: peer,
            reading: recv(peer),
            napping: None,
        },
    );
    more(&mut world);
    world
}

/// Steps `world` at its deadline `turns` times, or until it has none.
fn run_turns<S, P: Step<S, P, Output = ()>>(world: &mut World<S, P>, turns: usize) -> usize {
    for turn in 0..turns {
        let Some(now) = world.deadline() else {
            return turn;
        };
        assert_eq!(world.step(now), Ok(Turn::Settled));
    }
    turns
}

/// Forks the world `make` builds at every turn, runs each fork and its
/// original to the end, and checks that each equals the straight run.
fn each_fork_goes_on_as_the_straight_run(make: impl Fn() -> World<Trace, Part>) {
    const ENOUGH: usize = 1000;
    let mut straight = make();
    let turns = run_turns(&mut straight, ENOUGH);
    assert!(turns < ENOUGH, "the straight run ends");
    assert!(!straight.state().0.is_empty());
    for turn in 0..=turns {
        let mut world = make();
        assert_eq!(run_turns(&mut world, turn), turn);
        let mut fork = world.fork();
        run_turns(&mut fork, ENOUGH);
        run_turns(&mut world, ENOUGH);
        for branch in [&fork, &world] {
            assert_eq!(branch.state(), straight.state(), "forked at turn {turn}");
            assert_eq!(branch.now(), straight.now());
            assert_eq!(branch.live(), straight.live());
            assert_eq!(branch.deadline(), straight.deadline());
        }
    }
}

#[test]
fn a_fork_at_every_turn_goes_on_as_the_straight_run() {
    each_fork_goes_on_as_the_straight_run(|| {
        forking(|world| {
            world.spawn(None, boss(100, &[(21, 60, 4), (22, 60, 4), (23, 30, 2)]));
        })
    });
}

#[test]
fn a_fork_of_a_limited_link_goes_on_as_the_straight_run() {
    each_fork_goes_on_as_the_straight_run(|| forking(|_| {}));
}

#[test]
fn a_fork_of_a_paying_budget_goes_on_as_the_straight_run() {
    each_fork_goes_on_as_the_straight_run(|| {
        let mut world = World::new(Trace::default());
        world.spawn(None, boss(100, &[(1, 70, 5), (2, 70, 5), (3, 70, 5)]));
        world
    });
}

#[test]
fn a_fork_and_its_original_go_their_own_ways() {
    let mut world = forking(|_| {});
    assert_eq!(world.step(at(0)), Ok(Turn::Settled));
    let mut fork = world.fork();
    run_turns(&mut world, 1000);
    // None of that reached the fork.
    assert!(fork.state().0.len() < world.state().0.len());
    let before = fork.state().0.clone();
    // And a fork that runs further changes nothing in its source.
    let mut again = fork.fork();
    run_turns(&mut again, 1000);
    assert_eq!(fork.state().0, before);
    run_turns(&mut fork, 1000);
    assert_eq!(fork.state(), world.state());
}

/// A charge held across a fork is given back in the fork to the fork's
/// tree alone: its original still counts it, and its proc gives it back
/// there too, with no misstep in either world.
#[test]
fn a_charge_given_back_in_a_fork_stays_held_in_its_original() {
    let mut world: World<Trace, Part> = World::new(Trace::default());
    world.spawn(None, boss(100, &[(1, 60, 5)]));
    let root = world.core.root;
    while world.core.room(root) == usize::MAX {
        let now = world
            .deadline()
            .expect("the hog charges before the world ends");
        assert_eq!(world.step(now), Ok(Turn::Settled));
    }
    let held = world.core.room(root);
    assert_eq!(held, usize::MAX - 60, "the hog holds its charge");
    let mut fork = world.fork();
    run_turns(&mut fork, 1000);
    assert_eq!(
        fork.core.room(root),
        usize::MAX,
        "the fork gave the charge back"
    );
    assert_eq!(world.core.room(root), held, "the original still holds it");
    run_turns(&mut world, 1000);
    assert_eq!(
        world.core.room(root),
        usize::MAX,
        "the original gave it back"
    );
    assert_eq!(fork.state(), world.state());
}

// Room reservations, inboxes, and who pays for a link.

#[test]
fn a_full_node_does_not_hold_back_a_sibling_while_their_parent_has_room() {
    let mut world = logged();
    // Fills its node of 100, then waits for 10 more.
    let mut held = Vec::new();
    let full = script(move |env| {
        if held.is_empty() {
            held.push(env.charge(100).unwrap());
        }
        if let Some(more) = env.charge(10) {
            held.push(more);
            note(env, 1);
            return Poll::Ready(());
        }
        Poll::Pending
    });
    // Charges 50 twice beside it, under the same parent.
    let mut kept = Vec::new();
    let sibling = script(move |env| {
        for _ in 0..2 {
            let Some(charge) = env.charge(50) else {
                return Poll::Pending;
            };
            kept.push(charge);
            note(env, 2);
        }
        env.wake_at(at(1000)).unwrap();
        Poll::Pending
    });
    world.spawn(
        None,
        in_budget(
            1000,
            vec![in_budget(100, vec![full]), in_budget(100, vec![sibling])],
        ),
    );
    assert_eq!(world.step(at(0)), Ok(Turn::Settled));
    // The first waits for room in its own node; the parent has room, so
    // the sibling's charges go through.
    assert_eq!(world.state().tags(), [2, 2]);
}

#[test]
fn a_small_charge_passes_a_large_waiter_at_the_shared_parent() {
    let mut world = logged();
    // Under a parent of 100: one holds 60 until 10, one waits for 60,
    // and one that comes after takes 30, which fits beside the first.
    let parts = vec![
        in_budget(1000, vec![charger(1, 60, at(10))]),
        in_budget(1000, vec![charger(2, 60, at(20))]),
        in_budget(1000, vec![charger(3, 30, at(30))]),
    ];
    world.spawn(None, in_budget(100, parts));
    assert_eq!(world.step(at(0)), Ok(Turn::Settled));
    assert_eq!(world.state().0, [(1, at(0)), (3, at(0))]);
    assert_eq!(world.step(at(10)), Ok(Turn::Settled));
    assert_eq!(world.state().0, [(1, at(0)), (3, at(0)), (2, at(10))]);
}

/// Runs `body` as one step of `who`, as the world steps a proc: what it
/// waited for at its ends, for answers and for its wake is forgotten
/// first, and what the step declared is installed after.
fn in_step<T>(
    core: &mut super::core::Core,
    who: ProcId,
    body: impl FnOnce(&mut Env<'_, (), ()>) -> T,
) -> T {
    core.clear_waits(who);
    let mut state = ();
    let mut spawned = fictionet_buf::Fifo::<(ProcId, ()), { super::core::SPAWNED }>::new();
    let mut declared = super::core::Declared::default();
    let mut env = Env::new(core, &mut state, &mut spawned, &mut declared, who, false);
    let out = body(&mut env);
    core.install(who, declared.wake, declared.again);
    assert!(
        core.budgets.waits_hold(),
        "the waits for room are indexed right"
    );
    assert!(core.owners_hold(), "each proc counts the ends it owns");
    out
}

/// A step of `who` that charges `bytes`.
fn charge_in(core: &mut super::core::Core, who: ProcId, bytes: usize) -> Option<Charge> {
    in_step(core, who, |env| env.charge(bytes))
}

/// A step of `who` that sends `packet` from `end`.
fn send_in(
    core: &mut super::core::Core,
    who: ProcId,
    end: LinkEnd,
    packet: Packet,
) -> Result<(), Packet> {
    in_step(core, who, |env| env.send(end, packet))
}

/// The procs in the ready queue, front first, taken off it.
fn readied(core: &mut super::core::Core) -> Vec<ProcId> {
    assert!(
        core.budgets.waits_hold(),
        "the waits for room are indexed right"
    );
    assert!(core.owners_hold(), "each proc counts the ends it owns");
    std::iter::from_fn(|| core.next_ready()).collect()
}

/// A core whose skip bound is `skips`, with a node of `limit` bytes and
/// `procs` procs under it, each with its own node there.
fn shared(skips: usize, limit: usize, procs: usize) -> (super::core::Core, BudgetId, Vec<ProcId>) {
    let mut core = logged().with_room_skip_bound(skips).core;
    let node = core.add_budget(None, limit);
    let procs = (0..procs)
        .map(|_| core.add_proc(None, Some(node)))
        .collect();
    (core, node, procs)
}

#[test]
fn a_release_readies_the_waits_that_now_fit_oldest_first() {
    let (mut core, _, procs) = shared(8, 100, 4);
    let [holder, large, first, second] = procs[..] else {
        unreachable!()
    };
    let kept = core.charge(holder, 60).unwrap();
    let given = core.charge(holder, 40).unwrap();
    for (who, need) in [(large, 80), (first, 20), (second, 20)] {
        assert!(charge_in(&mut core, who, need).is_none());
    }
    // Forty free: the two small waits fit, in the order they came; the
    // large one, older than both, does not. Each steps as it leaves the
    // queue, as in a world.
    core.release(given);
    assert_eq!(core.next_ready(), Some(first));
    let first_charge = charge_in(&mut core, first, 20).unwrap();
    assert_eq!(core.next_ready(), Some(second));
    let second_charge = charge_in(&mut core, second, 20).unwrap();
    assert_eq!(readied(&mut core), []);
    core.release(kept);
    assert_eq!(readied(&mut core), [], "sixty free is not eighty");
    core.release(first_charge);
    assert_eq!(readied(&mut core), [large]);
    assert!(charge_in(&mut core, large, 80).is_some());
    core.release(second_charge);
}

#[test]
fn a_wait_passed_over_as_often_as_the_bound_holds_the_reservation_until_served() {
    let (mut core, node, procs) = shared(2, 100, 3);
    let [holder, waiter, younger] = procs[..] else {
        unreachable!()
    };
    let held = core.charge(holder, 60).unwrap();
    assert!(charge_in(&mut core, waiter, 80).is_none());
    // Two charges pass the wait, which then holds the reservation: a
    // charge that would eat into its eighty is refused.
    let first = charge_in(&mut core, younger, 10).unwrap();
    assert_eq!(core.budgets.reservation(node), None);
    let second = charge_in(&mut core, younger, 10).unwrap();
    assert_eq!(core.budgets.reservation(node), Some(waiter));
    assert!(charge_in(&mut core, younger, 1).is_none());
    core.release(first);
    core.release(second);
    assert!(charge_in(&mut core, younger, 1).is_none());
    // A hundred free: twenty may go to another proc, which leaves the
    // eighty, and twenty-one may not.
    core.release(held);
    assert!(charge_in(&mut core, younger, 21).is_none());
    let beside = charge_in(&mut core, younger, 20).unwrap();
    let served = charge_in(&mut core, waiter, 80).unwrap();
    assert_eq!(core.budgets.reservation(node), None);
    core.release(beside);
    assert!(charge_in(&mut core, younger, 20).is_some());
    core.release(served);
}

#[test]
fn a_reserved_wait_gets_the_room_released_and_a_younger_wait_does_not() {
    let (mut core, node, procs) = shared(0, 100, 3);
    let [holder, waiter, younger] = procs[..] else {
        unreachable!()
    };
    let held = core.charge(holder, 60).unwrap();
    // With the bound at 0 the wait holds the reservation at once.
    assert!(charge_in(&mut core, waiter, 80).is_none());
    assert_eq!(core.budgets.reservation(node), Some(waiter));
    assert!(charge_in(&mut core, younger, 30).is_none());
    // A hundred free: thirty for the younger wait would eat into the
    // eighty, so only the reserved wait is readied.
    core.release(held);
    assert_eq!(readied(&mut core), [waiter]);
    let served = charge_in(&mut core, waiter, 80).unwrap();
    assert_eq!(readied(&mut core), [], "twenty is not thirty");
    core.release(served);
    assert_eq!(readied(&mut core), [younger]);
    assert!(charge_in(&mut core, younger, 30).is_some());
}

#[test]
fn a_reservation_goes_when_its_wait_ends_or_its_proc_retires() {
    for retires in [false, true] {
        let (mut core, node, procs) = shared(0, 100, 3);
        let [holder, waiter, younger] = procs[..] else {
            unreachable!()
        };
        let held = core.charge(holder, 60).unwrap();
        assert!(charge_in(&mut core, waiter, 80).is_none());
        assert!(charge_in(&mut core, younger, 30).is_none());
        if retires {
            core.retire_proc(waiter);
        } else {
            // A step that does not ask for the room again ends the wait.
            in_step(&mut core, waiter, |_| ());
        }
        assert_eq!(core.budgets.reservation(node), None);
        assert_eq!(readied(&mut core), [younger]);
        assert!(charge_in(&mut core, younger, 30).is_some());
        core.release(held);
    }
}

#[test]
fn a_wait_asked_for_again_keeps_its_age_and_reservation() {
    let (mut core, node, procs) = shared(0, 100, 3);
    let [holder, waiter, younger] = procs[..] else {
        unreachable!()
    };
    let held = core.charge(holder, 60).unwrap();
    assert!(charge_in(&mut core, waiter, 80).is_none());
    // Woken for something else, it asks again, and still holds the node.
    assert!(charge_in(&mut core, waiter, 80).is_none());
    assert_eq!(core.budgets.reservation(node), Some(waiter));
    assert!(charge_in(&mut core, younger, 1).is_none());
    core.release(held);
    assert!(charge_in(&mut core, waiter, 80).is_some());
}

#[test]
fn a_reservation_at_a_full_child_holds_nothing_in_a_roomy_parent() {
    let mut core = logged().with_room_skip_bound(0).core;
    let parent = core.add_budget(None, 1000);
    let child = core.add_budget(Some(parent), 100);
    let waiter = core.add_proc(None, Some(child));
    let sibling = core.add_proc(None, Some(parent));
    let held = core.charge(waiter, 100).unwrap();
    assert!(charge_in(&mut core, waiter, 1).is_none());
    assert_eq!(core.budgets.reservation(child), Some(waiter));
    assert_eq!(core.budgets.reservation(parent), None);
    let beside = charge_in(&mut core, sibling, 900).unwrap();
    core.release(beside);
    core.release(held);
}

#[test]
fn a_reservation_lets_a_charge_of_nothing_through() {
    let (mut core, _, procs) = shared(0, 100, 2);
    let [waiter, younger] = procs[..] else {
        unreachable!()
    };
    let held = core.charge(younger, 60).unwrap();
    assert!(charge_in(&mut core, waiter, 80).is_none());
    let nothing = charge_in(&mut core, younger, 0).unwrap();
    assert!(charge_in(&mut core, younger, 1).is_none());
    core.release(nothing);
    core.release(held);
}

/// A link paid for by `node`, of which `sender` sends from one end and
/// `reader` reads the other, or an inbox `reader` reads, which `sender`
/// posts to.
fn paid_link(
    core: &mut super::core::Core,
    node: BudgetId,
    inbox: bool,
    reader: ProcId,
    sender: ProcId,
) -> (LinkEnd, LinkEnd) {
    let (read, send) = if inbox {
        core.inbox(None, node)
    } else {
        core.link(None, Some(node))
    };
    core.give(read, reader);
    if !inbox {
        core.give(send, sender);
    }
    (read, send)
}

/// What a packet counts against a link's paying node.
fn counted(packet: &Packet) -> usize {
    super::link::cost(packet).expect("a small packet has a cost")
}

#[test]
fn sends_and_posts_leave_the_room_a_charge_has_reserved() {
    for inbox in [false, true] {
        let each = counted(&Packet::new([1]));
        let (mut core, node, procs) = shared(1, 4 * each, 3);
        let [holder, waiter, sender] = procs[..] else {
            unreachable!()
        };
        let (read, send) = paid_link(&mut core, node, inbox, holder, sender);
        let held = core.charge(holder, 3 * each).unwrap();
        assert!(charge_in(&mut core, waiter, 2 * each).is_none());
        // One packet passes the wait, which then holds the reservation.
        assert!(send_in(&mut core, sender, send, Packet::new([1])).is_ok());
        assert!(matches!(core.take(read), super::core::Taken::Packet(_)));
        assert!(send_in(&mut core, sender, send, Packet::new([2])).is_err());
        core.release(held);
        assert!(send_in(&mut core, sender, send, Packet::new([2])).is_ok());
        assert!(charge_in(&mut core, waiter, 2 * each).is_some());
    }
}

#[test]
fn a_waiting_send_or_post_holds_a_reservation_until_it_is_served_or_retires() {
    for retires in [false, true] {
        for inbox in [false, true] {
            let need = counted(&Packet::new([1, 2]));
            let (mut core, node, procs) = shared(1, 2 * need, 3);
            let [holder, sender, younger] = procs[..] else {
                unreachable!()
            };
            let (_, send) = paid_link(&mut core, node, inbox, holder, sender);
            let held = core.charge(holder, need + 1).unwrap();
            let packet = send_in(&mut core, sender, send, Packet::new([1, 2]))
                .expect_err("the packet needs more than the room left");
            let passing = charge_in(&mut core, younger, 1).unwrap();
            assert_eq!(core.budgets.reservation(node), Some(sender));
            assert!(charge_in(&mut core, younger, 1).is_none());
            if retires {
                core.retire_proc(sender);
                assert_eq!(core.budgets.reservation(node), None);
                assert!(charge_in(&mut core, younger, need - 2).is_some());
            } else {
                // Asked for again in a later step, the wait keeps it.
                let packet =
                    send_in(&mut core, sender, send, packet).expect_err("the room is still short");
                assert!(charge_in(&mut core, younger, 1).is_none());
                core.release(held);
                assert!(send_in(&mut core, sender, send, packet).is_ok());
                assert_eq!(core.budgets.reservation(node), None);
                assert!(charge_in(&mut core, younger, need - 1).is_some());
            }
            core.release(passing);
        }
    }
}

#[test]
fn an_end_let_go_or_given_while_a_send_on_it_waits_leaves_no_wait_behind() {
    for hand in 0..2 {
        let need = counted(&Packet::new([1, 2]));
        let (mut core, node, procs) = shared(0, need, 3);
        let [reader, sender, other] = procs[..] else {
            unreachable!()
        };
        let (_, send) = paid_link(&mut core, node, false, reader, sender);
        let held = core.charge(reader, 1).unwrap();
        // In one step the send is refused, which with the bound at 0
        // reserves the node, and the end goes: to no proc, or to another.
        in_step(&mut core, sender, |env| {
            assert!(env.send(send, Packet::new([1, 2])).is_err());
            if hand == 0 {
                env.let_go(send);
            } else {
                env.give(send, other);
            }
        });
        assert_eq!(core.budgets.reservation(node), None);
        assert!(core.budgets.waits_of(sender).next().is_none());
        core.release(held);
    }
}

#[test]
fn a_wait_for_room_to_send_on_a_link_that_closes_is_readied() {
    for inbox in [false, true] {
        let need = counted(&Packet::new([1, 2]));
        let (mut core, node, procs) = shared(8, need, 2);
        let [reader, sender] = procs[..] else {
            unreachable!()
        };
        let (read, send) = paid_link(&mut core, node, inbox, reader, sender);
        let held = core.charge(reader, 1).unwrap();
        assert!(send_in(&mut core, sender, send, Packet::new([1, 2])).is_err());
        assert_eq!(readied(&mut core), []);
        // The link closes: the packet would be dropped now, which is a send
        // that goes through, so the sender is readied to make it.
        core.close(read);
        assert_eq!(readied(&mut core), [sender]);
        assert!(send_in(&mut core, sender, send, Packet::new([1, 2])).is_ok());
        core.release(held);
    }
}

#[test]
fn what_a_link_in_a_childs_node_holds_counts_against_that_node() {
    let mut world = logged();
    let each = PACKET_COST + 1;
    world.spawn(
        None,
        script(move |env| {
            let node = env.child_budget(2 * each);
            let (mine, _theirs) = env.link_in(node, None);
            let mut sent = 0;
            while sent < 5 && env.send(mine, Packet::new([1])).is_ok() {
                sent += 1;
            }
            note(env, sent);
            // This proc's own node still has room: the link's packets
            // count against the child node alone.
            let charge = env.charge(1000).unwrap();
            env.release(charge);
            env.wake_at(at(10)).unwrap();
            Poll::Pending
        }),
    );
    assert_eq!(world.step(at(0)), Ok(Turn::Settled));
    assert_eq!(world.state().tags(), [2]);
}

/// The ends of an inbox: its read end and its post end.
#[derive(Default)]
struct Mail {
    log: Log,
    inbox: Option<(LinkEnd, LinkEnd)>,
}

impl AsMut<Log> for Mail {
    fn as_mut(&mut self) -> &mut Log {
        &mut self.log
    }
}

/// Posts `tag` to the inbox in the state, waiting while it is full, and
/// notes the tag once it is in.
fn poster(tag: u8) -> Proc<Mail> {
    script::<Mail>(move |env| {
        let (_, post) = env.state().inbox.unwrap();
        match env.send(post, Packet::new([tag])) {
            Ok(()) => {
                note(env, 100 + u32::from(tag));
                Poll::Ready(())
            }
            Err(_) => Poll::Pending,
        }
    })
}

/// A world whose first proc makes an inbox with room for `room` one-byte
/// packets, reads one packet at each of the times in `reads`, noting
/// each, and stays until 1000; and whose next procs post to it.
fn mail(room: usize, reads: &[u64], posters: &[u8]) -> World<Mail, Proc<Mail>> {
    let mut world = World::new(Mail::default());
    let mut reads: VecDeque<Instant> = reads.iter().map(|&n| at(n)).collect();
    world.spawn(
        None,
        script::<Mail>(move |env| {
            let read = match env.state().inbox {
                Some((read, _)) => read,
                None => {
                    let ends = env.inbox(Some(room * (PACKET_COST + 1)));
                    env.state().inbox = Some(ends);
                    ends.0
                }
            };
            if reads.front().is_some_and(|&time| time <= env.now()) {
                reads.pop_front();
                if let Ok(Some(packet)) = env.recv(read) {
                    note(env, u32::from(packet[0]));
                }
            }
            let next = reads.front().copied().unwrap_or(at(1000));
            match env.wake_at(next) {
                Ok(()) => Poll::Pending,
                Err(_) => Poll::Ready(()),
            }
        }),
    );
    for &tag in posters {
        world.spawn(None, poster(tag));
    }
    world
}

#[test]
fn many_procs_post_to_one_inbox_and_its_reader_reads_them_in_order() {
    let mut world = mail(10, &[1, 2, 3], &[1, 2, 3]);
    assert_eq!(world.step(at(0)), Ok(Turn::Settled));
    assert_eq!(world.state().log.tags(), [101, 102, 103]);
    for time in 1..=3 {
        assert_eq!(world.step(at(time)), Ok(Turn::Settled));
    }
    assert_eq!(world.state().log.tags(), [101, 102, 103, 1, 2, 3]);
}

#[test]
fn posters_to_a_full_inbox_wait_and_are_readied_oldest_first() {
    // Room for one packet: the first post goes in, and the next two wait.
    let mut world = mail(1, &[5, 10, 15], &[1, 2, 3]);
    assert_eq!(world.step(at(0)), Ok(Turn::Settled));
    assert_eq!(world.state().log.tags(), [101]);
    // Each read makes room for one, and readies the oldest that waits.
    assert_eq!(world.step(at(5)), Ok(Turn::Settled));
    assert_eq!(world.state().log.tags(), [101, 1, 102]);
    assert_eq!(world.step(at(10)), Ok(Turn::Settled));
    assert_eq!(world.state().log.tags(), [101, 1, 102, 2, 103]);
    assert_eq!(world.step(at(15)), Ok(Turn::Settled));
    assert_eq!(world.state().log.tags(), [101, 1, 102, 2, 103, 3]);
}

/// A poster readied for room that ends without posting leaves the room to
/// the poster behind it, which is readied and posts.
#[test]
fn a_poster_that_gives_up_its_turn_readies_the_next() {
    let mut world = mail(1, &[5], &[1]);
    let mut tried = false;
    world.spawn(
        None,
        script::<Mail>(move |env| {
            if tried {
                return Poll::Ready(());
            }
            tried = true;
            let (_, post) = env.state().inbox.unwrap();
            assert!(env.send(post, Packet::new([2])).is_err());
            Poll::Pending
        }),
    );
    world.spawn(None, poster(3));
    assert_eq!(world.step(at(0)), Ok(Turn::Settled));
    assert_eq!(world.state().log.tags(), [101]);
    assert_eq!(world.step(at(5)), Ok(Turn::Settled));
    assert_eq!(world.state().log.tags(), [101, 1, 103]);
    assert_eq!(world.live(), 1, "only the reader is left");
}

#[test]
fn an_inbox_closes_with_its_reader_and_readies_its_posters() {
    let mut world = mail(1, &[], &[1, 2]);
    assert_eq!(world.step(at(0)), Ok(Turn::Settled));
    assert_eq!(world.state().log.tags(), [101]);
    assert_eq!(world.live(), 2);
    // The reader is done at 1000: the inbox closes, and the waiting
    // poster is readied, and its post dropped, as a send into a closed
    // link is.
    assert_eq!(world.step(at(1000)), Ok(Turn::Settled));
    let read = world.state().inbox.unwrap().0;
    assert!(!world.core.is_open(read));
    assert_eq!(world.state().log.tags(), [101, 102]);
    assert_eq!(world.live(), 0);
}

#[test]
fn only_the_reader_reads_an_inbox() {
    let mut world = mail(1, &[], &[]);
    assert_eq!(world.step(at(0)), Ok(Turn::Settled));
    let reader = world.spawn(
        None,
        script::<Mail>(|env| {
            let (_, post) = env.state().inbox.unwrap();
            let read = changes_nothing(env, |env| env.recv(post));
            assert_eq!(read, Err(Closed), "a misstep reads as closed");
            Poll::Ready(())
        }),
    );
    let post = world.state().inbox.unwrap().1;
    assert_eq!(
        world.step(at(1)),
        Ok(Turn::Ended(reader, Misstep::ForeignEnd(post)))
    );
    assert!(world.part(reader).is_none());
}
