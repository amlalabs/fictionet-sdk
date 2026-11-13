//! Tests of the combinators and of `steps!`, on the core primitives.

use std::ops::ControlFlow::{self, Break, Continue};
use std::task::Poll;

use fictionet_buf::Fork;

use super::super::tests::{Log, at, logged, note, script, spawn_with};
use super::super::*;
use crate::Packet;
use crate::time::{Instant, ms};

/// Sleeps as its `inner` does, and notes its tag in the log if it is
/// cancelled, so a test sees which steps a combinator cancelled.
struct Watch {
    tag: u32,
    inner: Sleep,
}

fn watch(tag: u32, millis: u64) -> Watch {
    Watch {
        tag,
        inner: sleep(ms(millis)),
    }
}

impl<S: AsMut<Log>, P> Step<S, P> for Watch {
    type Output = ();

    fn step(&mut self, env: &mut Env<'_, S, P>) -> Poll<()> {
        self.inner.step(env)
    }

    fn cancel(self, env: &mut Env<'_, S, P>) {
        note(env, self.tag);
    }
}

/// Runs `program` as a proc of a logged world, holding `ends`, and notes
/// what it ends with, through `tag`.
fn run<T: 'static>(
    world: &mut World<Log, super::super::tests::Proc<Log>>,
    ends: &[LinkEnd],
    mut program: impl Step<Log, super::super::tests::Proc<Log>, Output = T> + 'static,
    tag: impl Fn(T) -> u32 + 'static,
) -> ProcId {
    spawn_with(
        world,
        ends,
        script(move |env| match program.step(env) {
            Poll::Ready(output) => {
                note(env, tag(output));
                Poll::Ready(())
            }
            Poll::Pending => Poll::Pending,
        }),
    )
}

#[test]
fn done_is_ready_at_once_with_its_value() {
    let mut world = logged();
    run(&mut world, &[], done(7u32), |value| value);
    world.step(at(0)).unwrap();
    assert_eq!(world.state().0, [(7, at(0))]);
}

#[test]
fn then_makes_the_second_step_from_the_first_output_and_runs_it_at_once() {
    let mut world = logged();
    let (end, peer) = world.link(None);
    // Waits 2 ms, then sends the byte it carried.
    run(
        &mut world,
        &[end],
        then(sleep(ms(2)), (end, 9u8), |(end, byte), ()| {
            send(end, Packet::new([byte]))
        }),
        |()| 1,
    );
    // Reads it, and is done with its first byte in the same step.
    run(
        &mut world,
        &[peer],
        then(recv(peer), (), |(), got| done(got.map_or(0, |p| p[0]))),
        u32::from,
    );
    lab(&mut world, &mut Edge::new()).unwrap();
    assert_eq!(world.state().0, [(1, at(2)), (9, at(2))]);
}

#[test]
fn map_turns_the_output_with_what_it_carries() {
    let mut world = logged();
    run(
        &mut world,
        &[],
        map(sleep(ms(3)), 40u32, |base, ()| base + 2),
        |value| value,
    );
    lab(&mut world, &mut Edge::new()).unwrap();
    assert_eq!(world.state().0, [(42, at(3))]);
}

#[test]
fn select_ends_with_the_first_done_and_cancels_the_other() {
    let mut world = logged();
    run(
        &mut world,
        &[],
        select(watch(1, 5), sleep(ms(2))),
        |won| match won {
            Selected::First(()) => 10,
            Selected::Second(()) => 20,
        },
    );
    lab(&mut world, &mut Edge::new()).unwrap();
    assert_eq!(
        world.state().0,
        [(1, at(2)), (20, at(2))],
        "the slower side is cancelled when the faster is done"
    );
}

#[test]
fn select_prefers_the_first_when_both_are_done_in_one_step() {
    let mut world = logged();
    run(
        &mut world,
        &[],
        select(sleep(ms(2)), watch(2, 2)),
        |won| match won {
            Selected::First(()) => 10,
            Selected::Second(()) => 20,
        },
    );
    lab(&mut world, &mut Edge::new()).unwrap();
    assert_eq!(world.state().0, [(2, at(2)), (10, at(2))]);
}

#[test]
fn join_ends_with_both_outputs_once_both_are_done() {
    let mut world = logged();
    run(
        &mut world,
        &[],
        join(
            map(sleep(ms(3)), 1u32, |n, ()| n),
            map(sleep(ms(5)), 2u32, |n, ()| n),
        ),
        |(a, b)| a * 10 + b,
    );
    lab(&mut world, &mut Edge::new()).unwrap();
    assert_eq!(world.state().0, [(12, at(5))]);
}

#[test]
fn timeout_ends_with_the_output_when_it_comes_in_time() {
    let mut world = logged();
    let (end, peer) = world.link(None);
    run(
        &mut world,
        &[end],
        then(sleep(ms(1)), end, |end, ()| send(end, Packet::new([5]))),
        |()| 1,
    );
    run(
        &mut world,
        &[peer],
        timeout(ms(3), recv(peer)),
        |got| match got {
            Ok(Ok(packet)) => u32::from(packet[0]),
            Ok(Err(Closed)) => 100,
            Err(Elapsed) => 200,
        },
    );
    lab(&mut world, &mut Edge::new()).unwrap();
    assert_eq!(world.state().0, [(1, at(1)), (5, at(1))]);
}

#[test]
fn timeout_cancels_its_step_when_the_time_comes() {
    let mut world = logged();
    run(
        &mut world,
        &[],
        timeout(ms(3), watch(4, 10)),
        |ended| match ended {
            Ok(()) => 10,
            Err(Elapsed) => 20,
        },
    );
    lab(&mut world, &mut Edge::new()).unwrap();
    assert_eq!(world.state().0, [(4, at(3)), (20, at(3))]);
    assert_eq!(world.deadline(), None, "the cancelled sleep left no wake");
}

#[test]
fn repeat_runs_its_body_until_it_breaks() {
    let mut world = logged();
    run(
        &mut world,
        &[],
        repeat(0u32, |n| {
            map(sleep(ms(1)), n, |n, ()| {
                if n == 3 {
                    Break(n * 10)
                } else {
                    Continue(n + 1)
                }
            })
        }),
        |value| value,
    );
    lab(&mut world, &mut Edge::new()).unwrap();
    assert_eq!(world.state().0, [(30, at(4))], "four turns of 1 ms");
}

/// Two watches: one alone, the other in a then.
type Watches = Join<Watch, Then<Log, Cancelled, Watch, (), Done<()>>, (), ()>;

/// A parent that spawns a [`Cancelled::Child`] and is done at 1 ms, which
/// cancels the child while its parts still run.
enum Cancelled {
    Parent(bool),
    Child(Watches),
}

impl Step<Log, Cancelled> for Cancelled {
    type Output = ();

    fn step(&mut self, env: &mut Env<'_, Log, Cancelled>) -> Poll<()> {
        match self {
            Cancelled::Parent(spawned) if !*spawned => {
                *spawned = true;
                env.spawn(Cancelled::Child(join(
                    watch(1, 10),
                    then(watch(2, 10), (), |(), ()| done(())),
                )));
                env.wake_at(at(1)).unwrap();
                Poll::Pending
            }
            Cancelled::Parent(_) => Poll::Ready(()),
            Cancelled::Child(program) => program.step(env).map(drop),
        }
    }

    fn cancel(self, env: &mut Env<'_, Log, Cancelled>) {
        match self {
            Cancelled::Parent(_) => {}
            Cancelled::Child(program) => program.cancel(env),
        }
    }
}

#[test]
fn cancelling_a_combinator_cancels_every_part_still_running() {
    let mut world: World<Log, Cancelled> = World::new(Log::default());
    world.spawn(None, Cancelled::Parent(false));
    lab(&mut world, &mut Edge::new()).unwrap();
    assert_eq!(world.now(), at(1));
    let mut tags = world.state().tags();
    tags.sort_unstable();
    assert_eq!(tags, [1, 2], "both running parts were cancelled");
}

// Cancelling gives back what a combinator holds.

/// What each program charges before it is cancelled.
const BYTES: usize = 100;

/// The room a proc's own node has: its own and every node's above it.
fn room_of(world: &World<Log, super::super::tests::Proc<Log>>, id: ProcId) -> usize {
    let view = world.view();
    let proc = view
        .procs()
        .find(|proc| proc.id == id)
        .expect("the proc runs to 10 ms");
    view.room(proc.budget)
}

/// Runs `program` in a select against a sleep of 5 ms, in a proc that
/// goes on to 10 ms, and checks that the program holds a charge of
/// [`BYTES`] at the start and has given it back by 5 ms, by which time it
/// was cancelled: by its own parts, or by the select.
fn gives_back<T: 'static>(
    program: impl Step<Log, super::super::tests::Proc<Log>, Output = T> + 'static,
) {
    let mut world = logged();
    let mut racing = Some(select(program, sleep(ms(5))));
    let id = world.spawn(
        None,
        script(move |env| {
            if let Some(race) = &mut racing {
                if race.step(env).is_pending() {
                    return Poll::Pending;
                }
                racing = None;
            }
            match env.wake_at(at(10)) {
                Ok(()) => Poll::Pending,
                Err(_) => Poll::Ready(()),
            }
        }),
    );
    world.step(at(0)).unwrap();
    let full = usize::MAX;
    assert_eq!(
        room_of(&world, id),
        full - BYTES,
        "the program holds its charge"
    );
    world.step(at(5)).unwrap();
    assert_eq!(room_of(&world, id), full, "cancelling gave the charge back");
}

#[test]
fn a_cancelled_then_gives_back_what_it_carries() {
    gives_back(then(charge(BYTES), (), |(), held| {
        then(sleep(ms(10)), held, |held, ()| done(held))
    }));
}

#[test]
fn a_cancelled_then_cancels_its_second_step_with_what_that_holds() {
    gives_back(then(charge(BYTES), (), |(), held| {
        then(sleep(ms(1)), held, |held, ()| {
            map(sleep(ms(10)), held, |held, ()| held)
        })
    }));
}

#[test]
fn a_cancelled_map_gives_back_what_it_carries() {
    gives_back(then(charge(BYTES), (), |(), held| {
        map(sleep(ms(10)), held, |held, ()| held)
    }));
}

#[test]
fn a_cancelled_join_gives_back_the_output_of_a_finished_first_half() {
    gives_back(then(charge(BYTES), (), |(), held| {
        join(done(held), sleep(ms(10)))
    }));
}

#[test]
fn a_cancelled_join_gives_back_the_output_of_a_finished_second_half() {
    gives_back(then(charge(BYTES), (), |(), held| {
        join(sleep(ms(10)), done(held))
    }));
}

#[test]
fn a_select_gives_back_what_its_losing_side_holds() {
    gives_back(then(charge(BYTES), (), |(), held| {
        select(sleep(ms(3)), map(sleep(ms(10)), held, |held, ()| held))
    }));
}

#[test]
fn a_timeout_gives_back_what_its_step_holds_when_the_time_comes() {
    gives_back(then(charge(BYTES), (), |(), held| {
        timeout(ms(3), map(sleep(ms(10)), held, |held, ()| held))
    }));
}

#[test]
fn a_cancelled_timeout_gives_back_what_its_step_holds() {
    gives_back(then(charge(BYTES), (), |(), held| {
        timeout(ms(20), map(sleep(ms(10)), held, |held, ()| held))
    }));
}

#[test]
fn a_cancelled_repeat_gives_back_what_its_body_holds() {
    gives_back(then(charge(BYTES), (), |(), held| {
        repeat(held, |held| {
            map(sleep(ms(10)), held, |held, ()| Break(held))
        })
    }));
}

/// A done that a select cancels before it is ever stepped gives its value
/// back.
#[test]
fn a_done_cancelled_before_it_is_stepped_gives_back_its_value() {
    let mut world = logged();
    let mut program = Some(then(charge(BYTES), (), |(), held| {
        select(sleep(std::time::Duration::ZERO), done(held))
    }));
    let id = world.spawn(
        None,
        script(move |env| {
            if let Some(running) = &mut program
                && let Poll::Ready(won) = running.step(env)
            {
                note(env, u32::from(matches!(won, Selected::First(()))));
                program = None;
            }
            match env.wake_at(at(10)) {
                Ok(()) => Poll::Pending,
                Err(_) => Poll::Ready(()),
            }
        }),
    );
    world.step(at(0)).unwrap();
    assert_eq!(world.state().tags(), [1], "the sleep won");
    assert_eq!(
        room_of(&world, id),
        usize::MAX,
        "the done gave its charge back"
    );
}

// Times relative to the clock.

/// A sleep under a timeout: two times, the sleep's and the timeout's.
#[derive(PartialEq, Eq, Hash, Fork)]
struct Nap(Timeout<Sleep>);

impl Step<(), Nap> for Nap {
    type Output = ();

    fn step(&mut self, env: &mut Env<'_, (), Nap>) -> Poll<()> {
        self.0.step(env).map(drop)
    }
}

impl Rebase for Nap {
    fn rebase(&mut self, now: Instant) {
        self.0.rebase(now);
    }
}

/// A world of one nap of `millis` that started at `start`.
fn sleeping(start: u64, millis: u64) -> World<(), Nap> {
    let mut world = World::new(());
    world.spawn(None, Nap(timeout(ms(millis + 5), sleep(ms(millis)))));
    world.step(at(start)).unwrap();
    world
}

#[test]
fn worlds_that_differ_only_in_when_they_are_rebase_alike() {
    assert!(sleeping(0, 3).rebased() == sleeping(10, 3).rebased());
    assert!(sleeping(0, 3).rebased() != sleeping(0, 4).rebased());
    assert!(sleeping(0, 3) != sleeping(10, 3), "unrebased, they differ");
    assert_eq!(sleeping(10, 3).rebased().now(), Instant::ZERO);
    assert_eq!(sleeping(10, 3).rebased().deadline(), Some(at(3)));
}

// Programs of steps!, in a world that forks.

/// What the programs of the forking world saw: a tag each, with the time.
#[derive(Debug, Default, PartialEq, Eq, Hash, Fork)]
struct Seen(Vec<(u8, Instant)>);

/// Notes a byte in [`Seen`], or nothing for `None`.
#[derive(Debug, PartialEq, Eq, Hash, Fork)]
struct Saw(Option<u8>);

impl<P> Step<Seen, P> for Saw {
    type Output = ();

    fn step(&mut self, env: &mut Env<'_, Seen, P>) -> Poll<()> {
        if let Some(byte) = self.0 {
            let now = env.now();
            env.state().0.push((byte, now));
        }
        Poll::Ready(())
    }
}

/// Gives a charge back.
#[derive(Debug, PartialEq, Eq, Hash, Fork)]
struct Free(Option<Charge>);

impl<S, P> Step<S, P> for Free {
    type Output = ();

    fn step(&mut self, env: &mut Env<'_, S, P>) -> Poll<()> {
        env.release(self.0.take().expect("a free is stepped once"));
        Poll::Ready(())
    }
}

/// Sends 0, 1 and 2 from its end, 1 ms apart.
type Counter = Repeat<
    (LinkEnd, u8),
    Then<
        Seen,
        Programs,
        SendPacket,
        (LinkEnd, u8),
        Then<Seen, Programs, Sleep, (LinkEnd, u8), Done<ControlFlow<(), (LinkEnd, u8)>>>,
    >,
>;

fn counter(end: LinkEnd) -> Counter {
    repeat((end, 0u8), |(end, n)| {
        steps! {
            [end, n]
            <- send(end, Packet::new([n]));
            <- sleep(ms(1));
            done(if n == 2 { Break(()) } else { Continue((end, n + 1)) })
        }
    })
}

/// Reads its end and notes each byte, until nothing comes for 3 ms or
/// the link closes.
type Reader = Repeat<
    LinkEnd,
    Then<
        Seen,
        Programs,
        Timeout<Recv>,
        (LinkEnd,),
        Then<Seen, Programs, Saw, (LinkEnd, Option<u8>), Done<ControlFlow<(), LinkEnd>>>,
    >,
>;

fn reader(end: LinkEnd) -> Reader {
    repeat(end, |end| {
        steps! {
            [end]
            let got = <- timeout(ms(3), recv(end));
            let byte = match got {
                Ok(Ok(packet)) => Some(packet[0]),
                Ok(Err(Closed)) | Err(Elapsed) => None,
            };
            [end, byte]
            <- Saw(byte);
            done(match byte {
                Some(_) => Continue(end),
                None => Break(()),
            })
        }
    })
}

/// Takes 64 bytes of its node, holds them 2 ms, gives them back, and
/// notes 100.
type Hog = Then<
    Seen,
    Programs,
    Charging,
    (),
    Then<Seen, Programs, Sleep, (Charge,), Then<Seen, Programs, Free, (), Saw>>,
>;

fn hog() -> Hog {
    steps! {
        let held = <- charge(64);
        [held]
        <- sleep(ms(2));
        []
        <- Free(Some(held));
        Saw(Some(100))
    }
}

/// The procs of the forking world.
#[derive(Fork)]
enum Programs {
    Counter(Counter),
    Reader(Reader),
    Hog(Hog),
}

impl Step<Seen, Programs> for Programs {
    type Output = ();

    fn step(&mut self, env: &mut Env<'_, Seen, Programs>) -> Poll<()> {
        match self {
            Programs::Counter(program) => program.step(env),
            Programs::Reader(program) => program.step(env),
            Programs::Hog(program) => program.step(env),
        }
    }
}

fn programs() -> World<Seen, Programs> {
    let mut world = World::new(Seen::default());
    let (end, peer) = world.link(None);
    spawn_with(&mut world, &[end], Programs::Counter(counter(end)));
    spawn_with(&mut world, &[peer], Programs::Reader(reader(peer)));
    world.spawn(None, Programs::Hog(hog()));
    world
}

/// Steps `world` at its deadline `turns` times, or until it has none.
fn run_turns(world: &mut World<Seen, Programs>, turns: usize) -> usize {
    for turn in 0..turns {
        let Some(now) = world.deadline() else {
            return turn;
        };
        world.step(now).unwrap();
    }
    turns
}

#[test]
fn programs_of_steps_run_on_the_core_primitives() {
    let mut world = programs();
    lab(&mut world, &mut Edge::new()).unwrap();
    let mut seen = world.state().0.clone();
    seen.sort_unstable_by_key(|&(byte, at)| (at, byte));
    assert_eq!(
        seen,
        [(0, at(0)), (1, at(1)), (2, at(2)), (100, at(2))],
        "each byte read as it is sent, and the hog done after 2 ms"
    );
    // The counter ended at 3 ms, its end closed, and the reader read
    // Closed then, so nothing waits on a timer.
    assert_eq!(world.now(), at(3));
    assert_eq!(world.live(), 0);
}

#[test]
fn a_program_of_steps_forked_mid_flight_goes_on_as_the_straight_run() {
    const ENOUGH: usize = 100;
    let mut straight = programs();
    let turns = run_turns(&mut straight, ENOUGH);
    assert!(turns < ENOUGH, "the straight run ends");
    for turn in 0..=turns {
        let mut world = programs();
        assert_eq!(run_turns(&mut world, turn), turn);
        let mut fork = world.fork();
        run_turns(&mut fork, ENOUGH);
        run_turns(&mut world, ENOUGH);
        for branch in [&fork, &world] {
            assert_eq!(branch.state(), straight.state(), "forked at turn {turn}");
            assert_eq!(branch.now(), straight.now());
            assert_eq!(branch.live(), 0);
        }
    }
}
