//! Tests of the world core: the step algorithm and its order, the
//! guarantee at the end of a step, wakes, retiring, links, states, asks,
//! budgets and forks. The lanes and the loops have their own.

use std::collections::VecDeque;
use std::task::Poll;
use std::time::Duration;

use fictionet_buf::{Audit, Charge, Fork, Held, Id};

use super::*;
use crate::time::{Instant, ms};
use crate::{Packet, Seed};

/// `n` milliseconds after the start.
pub(super) fn at(n: u64) -> Instant {
    Instant::from_since_start(ms(n))
}

/// What procs did, in order: a tag each, with the time.
#[derive(Debug, Default, Audit, Fork)]
pub(super) struct Log(pub(super) Vec<(u32, Instant)>);

impl Log {
    pub(super) fn tags(&self) -> Vec<u32> {
        self.0.iter().map(|&(tag, _)| tag).collect()
    }
}

/// Notes `tag` in `log`, at the step's time.
pub(super) fn note<K: Kind>(env: &mut Env<'_, K>, log: Id<Log>, tag: u32) {
    let now = env.now();
    env.state(log).0.push((tag, now));
}

/// A step written as a closure, for tests in an opaque world. The
/// closures here capture only ids and counters, which hold no charge.
pub(super) struct Script<F>(F);

impl<F> Audit for Script<F> {
    fn audit(&self, _: &mut Held) {}
}

impl<F: FnMut(&mut Env<'_>) -> Poll<()>> Step for Script<F> {
    type Output = ();

    fn step(&mut self, env: &mut Env<'_>) -> Poll<()> {
        (self.0)(env)
    }
}

pub(super) fn script<F: FnMut(&mut Env<'_>) -> Poll<()> + 'static>(f: F) -> Script<F> {
    Script(f)
}

/// Notes its tag each time it is stepped, then naps for the next of its
/// naps, and is done when it has none left.
#[derive(Audit, Fork)]
struct Naps {
    tag: u32,
    log: Id<Log>,
    naps: VecDeque<Duration>,
}

impl Naps {
    fn new(tag: u32, log: Id<Log>, naps: &[u64]) -> Naps {
        Naps {
            tag,
            log,
            naps: naps.iter().map(|&n| ms(n)).collect(),
        }
    }
}

impl<K: Kind> Step<K> for Naps {
    type Output = ();

    fn step(&mut self, env: &mut Env<'_, K>) -> Poll<()> {
        let now = env.now();
        env.state(self.log).0.push((self.tag, now));
        match self.naps.pop_front() {
            Some(nap) => {
                env.wake_at(now + nap)
                    .expect("every nap is longer than zero");
                Poll::Pending
            }
            None => Poll::Ready(()),
        }
    }
}

/// Notes its tag, spawns a [`Naps`] with no naps for each of its tags,
/// and waits until 100, so that its children are not cancelled.
#[derive(Audit, Fork)]
struct Spawner {
    tag: u32,
    log: Id<Log>,
    children: Vec<u32>,
}

impl<K: Kind> Step<K> for Spawner
where
    Naps: Part<K>,
{
    type Output = ();

    fn step(&mut self, env: &mut Env<'_, K>) -> Poll<()> {
        note(env, self.log, self.tag);
        for tag in std::mem::take(&mut self.children) {
            env.spawn(Naps::new(tag, self.log, &[]));
        }
        match env.wake_at(at(100)) {
            Ok(()) => Poll::Pending,
            Err(_) => Poll::Ready(()),
        }
    }
}

#[test]
fn procs_run_in_spawn_order_then_in_wake_order() {
    let mut world = World::new(Seed::from_u64(1));
    let log = world.add_state(Log::default());
    world.spawn(None, Naps::new(1, log, &[10]));
    world.spawn(None, Naps::new(2, log, &[5]));
    world.spawn(None, Naps::new(3, log, &[10]));
    world.step(at(0)).unwrap();
    // Due at 5, 10 and 10: by time, then in the order they were armed.
    world.step(at(10)).unwrap();
    assert_eq!(world.state(log).unwrap().tags(), [1, 2, 3, 2, 1, 3]);
    assert!(
        world.state(log).unwrap().0[3..]
            .iter()
            .all(|&(_, time)| time == at(10))
    );
    assert_eq!(world.live(), 0);
}

#[test]
fn procs_spawned_in_a_step_run_after_it_in_spawn_order() {
    let mut world = World::new(Seed::from_u64(1));
    let log = world.add_state(Log::default());
    world.spawn(
        None,
        Spawner {
            tag: 1,
            log,
            children: vec![11, 12],
        },
    );
    world.spawn(None, Naps::new(2, log, &[]));
    world.step(at(0)).unwrap();
    // The spawned procs follow the ones already ready.
    assert_eq!(world.state(log).unwrap().tags(), [1, 2, 11, 12]);
}

#[test]
fn a_proc_that_finishes_cancels_the_children_it_leaves() {
    let mut world = World::new(Seed::from_u64(1));
    let log = world.add_state(Log::default());
    let mut spawned = false;
    world.spawn(
        None,
        script(move |env| {
            if !spawned {
                spawned = true;
                env.spawn(Naps::new(11, log, &[50]));
                env.wake_at(at(10)).unwrap();
                return Poll::Pending;
            }
            Poll::Ready(())
        }),
    );
    world.step(at(0)).unwrap();
    assert_eq!(world.live(), 2);
    world.step(at(10)).unwrap();
    assert_eq!(world.live(), 0);
    assert_eq!(world.deadline(), None);
    assert_eq!(world.state(log).unwrap().tags(), [11]);
}

#[test]
fn after_a_step_nothing_is_ready_and_the_deadline_is_later() {
    let mut world = World::new(Seed::from_u64(1));
    let log = world.add_state(Log::default());
    assert_eq!(world.deadline(), None);
    world.spawn(None, Naps::new(1, log, &[7, 3]));
    // A proc spawned from outside is due now.
    assert_eq!(world.deadline(), Some(at(0)));
    world.step(at(0)).unwrap();
    assert_eq!(world.deadline(), Some(at(7)));
    // A step before the deadline finds nothing to do and keeps it.
    world.step(at(5)).unwrap();
    assert_eq!(world.deadline(), Some(at(7)));
    world.step(at(7)).unwrap();
    assert_eq!(world.deadline(), Some(at(10)));
    world.step(at(12)).unwrap();
    assert_eq!(world.deadline(), None);
    assert_eq!(world.state(log).unwrap().tags(), [1, 1, 1]);
}

#[test]
fn a_step_earlier_than_the_last_is_refused() {
    let mut world = World::new(Seed::from_u64(1));
    world.step(at(10)).unwrap();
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
    let mut world = World::new(Seed::from_u64(1));
    let log = world.add_state(Log::default());
    world.spawn(
        None,
        script(move |env| {
            let now = env.now();
            for time in [at(3), now] {
                let refused = env.wake_at(time);
                assert_eq!(refused, Err(NotAfterNow { at: time, now }));
                env.state(log).0.push((0, time));
            }
            assert_eq!(env.wake_at(now + ms(1)), Ok(()));
            Poll::Ready(())
        }),
    );
    world.step(at(10)).unwrap();
    assert_eq!(world.state(log).unwrap().0.len(), 2);
}

#[test]
fn a_proc_has_one_wake_the_earliest_asked() {
    let mut world = World::new(Seed::from_u64(1));
    let id = world.spawn(
        None,
        script(|env| {
            env.wake_at(at(30)).unwrap();
            env.wake_at(at(20)).unwrap();
            env.wake_at(at(25)).unwrap();
            Poll::Pending
        }),
    );
    world.step(at(0)).unwrap();
    assert_eq!(world.core.wake_entries(id), 1);
    assert_eq!(world.deadline(), Some(at(20)));
}

#[test]
fn a_fired_wake_is_taken_out_of_the_set() {
    let mut world = World::new(Seed::from_u64(1));
    let (end, _peer) = world.link(None);
    let mut woken = false;
    let id = world.spawn(
        None,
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
    world.step(at(0)).unwrap();
    assert_eq!(world.core.wake_entries(id), 1);
    world.step(at(10)).unwrap();
    assert_eq!(world.core.wake_entries(id), 0);
    assert_eq!(world.deadline(), None);
}

/// Spawns a [`Middle`] and is done at 10.
struct Parent {
    log: Id<Log>,
    end: LinkEnd,
    started: bool,
}

impl Audit for Parent {
    fn audit(&self, _: &mut Held) {}
}

impl Step for Parent {
    type Output = ();

    fn step(&mut self, env: &mut Env<'_>) -> Poll<()> {
        if self.started {
            return Poll::Ready(());
        }
        self.started = true;
        env.spawn(Middle {
            log: self.log,
            end: self.end,
            started: false,
        });
        env.wake_at(at(10)).unwrap();
        Poll::Pending
    }
}

/// Spawns a [`Leaf`], sends a packet through its end, which makes the end
/// its own, and waits until 100. Notes its cancel as 2.
struct Middle {
    log: Id<Log>,
    end: LinkEnd,
    started: bool,
}

impl Audit for Middle {
    fn audit(&self, _: &mut Held) {}
}

impl Step for Middle {
    type Output = ();

    fn step(&mut self, env: &mut Env<'_>) -> Poll<()> {
        if !self.started {
            self.started = true;
            env.spawn(Leaf { log: self.log });
            env.send(self.end, Packet::new([7])).unwrap();
        }
        env.wake_at(at(100)).unwrap();
        Poll::Pending
    }

    fn cancel(self, env: &mut Env<'_>) {
        let now = env.now();
        env.state(self.log).0.push((2, now));
    }
}

/// Waits until 200. Notes its cancel as 3.
struct Leaf {
    log: Id<Log>,
}

impl Audit for Leaf {
    fn audit(&self, _: &mut Held) {}
}

impl Step for Leaf {
    type Output = ();

    fn step(&mut self, env: &mut Env<'_>) -> Poll<()> {
        env.wake_at(at(200)).unwrap();
        Poll::Pending
    }

    fn cancel(self, env: &mut Env<'_>) {
        let now = env.now();
        env.state(self.log).0.push((3, now));
    }
}

#[test]
fn retiring_cancels_children_first_takes_wakes_out_and_closes_ends() {
    let mut world = World::new(Seed::from_u64(1));
    let log = world.add_state(Log::default());
    let (end, peer) = world.link(None);
    world.spawn(
        None,
        Parent {
            log,
            end,
            started: false,
        },
    );
    // Reads what the middle proc sent, then notes the close as 9.
    world.spawn(
        None,
        script(move |env| {
            loop {
                match env.recv(peer) {
                    Ok(Some(packet)) => note(env, log, u32::from(packet[0])),
                    Ok(None) => return Poll::Pending,
                    Err(Closed) => {
                        note(env, log, 9);
                        return Poll::Ready(());
                    }
                }
            }
        }),
    );
    world.step(at(0)).unwrap();
    assert_eq!(world.live(), 4);
    assert_eq!(world.deadline(), Some(at(10)));
    world.step(at(10)).unwrap();
    // The leaf is cancelled before the middle proc, its parent, and the
    // middle proc's end closed, which the reader saw.
    assert_eq!(world.state(log).unwrap().tags(), [7, 3, 2, 9]);
    assert_eq!(world.live(), 0);
    assert_eq!(world.deadline(), None);
    assert!(!world.core.is_open(end));
}

#[test]
fn a_full_link_refuses_and_a_read_wakes_the_sender() {
    let mut world = World::new(Seed::from_u64(1));
    let log = world.add_state(Log::default());
    // Room for one one-byte packet.
    let (end, peer) = world.link(Some(crate::PACKET_COST + 1));
    let mut queued: VecDeque<u8> = VecDeque::from([1, 2, 3]);
    world.spawn(
        None,
        script(move |env| {
            while let Some(&byte) = queued.front() {
                match env.send(end, Packet::new([byte])) {
                    Ok(()) => {
                        queued.pop_front();
                        note(env, log, u32::from(byte));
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
    world.spawn(
        None,
        script(move |env| {
            if !napped {
                napped = true;
                env.wake_at(at(10)).unwrap();
                return Poll::Pending;
            }
            loop {
                match env.recv(peer) {
                    Ok(Some(packet)) => note(env, log, 100 + u32::from(packet[0])),
                    Ok(None) => return Poll::Pending,
                    Err(Closed) => return Poll::Ready(()),
                }
            }
        }),
    );
    world.step(at(0)).unwrap();
    assert_eq!(world.state(log).unwrap().tags(), [1]);
    world.step(at(10)).unwrap();
    // Each read made room, and the sender sent the next in the same step.
    assert_eq!(world.state(log).unwrap().tags(), [1, 101, 2, 102, 3, 103]);
    // The sender was done, its end closed, and the reader saw it.
    assert_eq!(world.live(), 0);
}

#[test]
fn a_closed_link_gives_what_was_sent_then_closed() {
    let mut world = World::new(Seed::from_u64(1));
    let log = world.add_state(Log::default());
    let (end, peer) = world.link(None);
    world.spawn(
        None,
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
    world.spawn(
        None,
        script(move |env| {
            loop {
                match env.recv(peer) {
                    Ok(Some(packet)) => note(env, log, u32::from(packet[0])),
                    Ok(None) => return Poll::Pending,
                    Err(Closed) => break,
                }
            }
            // Sent toward the closed end: dropped too.
            assert!(env.send(peer, Packet::new([4])).is_ok());
            note(env, log, 9);
            Poll::Ready(())
        }),
    );
    world.step(at(0)).unwrap();
    assert_eq!(world.state(log).unwrap().tags(), [1, 2, 9]);
}

#[derive(Debug, PartialEq, Audit, Fork)]
struct Counter(u64);

#[test]
fn states_are_reached_by_typed_id() {
    let mut world = World::new(Seed::from_u64(1));
    let first = world.add_state(Counter(1));
    let second = world.add_state(Counter(10));
    let log = world.add_state(Log::default());
    world.spawn(
        None,
        script(move |env| {
            env.state(first).0 += 1;
            env.state(second).0 += 5;
            let made = env.add_state(Counter(100));
            env.state(made).0 += 1;
            let total = env.state(first).0 + env.state(second).0 + env.state(made).0;
            note(env, log, u32::try_from(total).unwrap());
            Poll::Ready(())
        }),
    );
    world.step(at(0)).unwrap();
    assert_eq!(world.state(first), Some(&Counter(2)));
    assert_eq!(world.state(second), Some(&Counter(15)));
    assert_eq!(world.state(log).unwrap().tags(), [118]);
}

#[derive(Debug, PartialEq, Audit, Fork)]
struct Note(u32);

#[test]
fn events_come_out_in_the_order_they_were_emitted() {
    let mut world = World::new(Seed::from_u64(1));
    world.spawn(
        None,
        script(|env| {
            env.emit(Note(1));
            env.emit(Counter(5));
            env.emit(Note(2));
            Poll::Ready(())
        }),
    );
    world.step(at(0)).unwrap();
    assert_eq!(world.event::<Note>(), Some(Note(1)));
    assert_eq!(world.event::<Note>(), Some(Note(2)));
    assert_eq!(world.event::<Note>(), None);
    assert_eq!(world.event::<Counter>(), Some(Counter(5)));
}

#[derive(Debug, Audit)]
struct Lookup(u32);

impl Ask for Lookup {
    type Reply = u64;
}

#[test]
fn an_ask_is_answered_and_its_proc_readied() {
    let mut world = World::new(Seed::from_u64(1));
    let log = world.add_state(Log::default());
    let mut asked = None;
    world.spawn(
        None,
        script(move |env| {
            let id = *asked.get_or_insert_with(|| env.ask(Lookup(7)));
            match env.reply(id) {
                Some(reply) => {
                    note(env, log, u32::try_from(reply).unwrap());
                    Poll::Ready(())
                }
                None => Poll::Pending,
            }
        }),
    );
    world.step(at(0)).unwrap();
    assert_eq!(world.deadline(), None);
    let (id, Lookup(number)) = world.ask::<Lookup>().unwrap();
    assert!(world.ask::<Lookup>().is_none());
    world.answer(id, u64::from(number) * 2);
    assert_eq!(world.deadline(), Some(at(0)));
    world.step(at(5)).unwrap();
    assert_eq!(world.state(log).unwrap().0, [(14, at(5))]);
    assert_eq!(world.live(), 0);
    // A reply to an ask whose proc is gone is dropped.
    world.answer(id, 0);
    assert_eq!(world.deadline(), None);
}

/// Charges `need` bytes, holds them until `until`, then gives them back.
/// Notes its tag when it gets its charge.
#[derive(Audit)]
struct Charger {
    tag: u32,
    log: Id<Log>,
    need: usize,
    until: Instant,
    charge: Option<Charge>,
}

impl Step for Charger {
    type Output = ();

    fn step(&mut self, env: &mut Env<'_>) -> Poll<()> {
        if let Some(charge) = self.charge.take() {
            env.release(charge);
            return Poll::Ready(());
        }
        let Some(charge) = env.charge(self.need) else {
            return Poll::Pending;
        };
        let now = env.now();
        env.state(self.log).0.push((self.tag, now));
        self.charge = Some(charge);
        env.wake_at(self.until).unwrap();
        Poll::Pending
    }
}

#[test]
fn a_refused_charge_waits_until_room_frees() {
    let mut world = World::new(Seed::from_u64(1));
    let log = world.add_state(Log::default());
    let mut started = false;
    world.spawn(
        None,
        script(move |env| {
            if !started {
                started = true;
                let budget = env.child_budget(100);
                for (tag, until) in [(1, at(10)), (2, at(20))] {
                    env.spawn_in(
                        budget,
                        Charger {
                            tag,
                            log,
                            need: 60,
                            until,
                            charge: None,
                        },
                    );
                }
            }
            env.wake_at(at(1000)).unwrap();
            Poll::Pending
        }),
    );
    world.step(at(0)).unwrap();
    // The second charge did not fit beside the first.
    assert_eq!(world.state(log).unwrap().0, [(1, at(0))]);
    assert_eq!(world.deadline(), Some(at(10)));
    world.step(at(10)).unwrap();
    // The first gave its charge back at 10, and the second got one then.
    assert_eq!(world.state(log).unwrap().0, [(1, at(0)), (2, at(10))]);
    assert_eq!(world.deadline(), Some(at(20)));
}

/// Calls `again` without doing anything.
struct Idle;

impl Audit for Idle {
    fn audit(&self, _: &mut Held) {}
}

impl Step for Idle {
    type Output = ();

    fn step(&mut self, env: &mut Env<'_>) -> Poll<()> {
        env.again();
        Poll::Pending
    }
}

#[cfg(debug_assertions)]
#[test]
#[should_panic(expected = "Idle")]
fn again_with_no_work_fails_naming_the_step() {
    let mut world = World::new(Seed::from_u64(1));
    world.spawn(None, Idle);
    let _ = world.step(at(0));
}

#[test]
fn again_after_work_steps_once_more_in_the_same_step() {
    let mut world = World::new(Seed::from_u64(1));
    let log = world.add_state(Log::default());
    let (end, _peer) = world.link(None);
    let mut left = 3u32;
    world.spawn(
        None,
        script(move |env| {
            env.send(end, Packet::new([0])).unwrap();
            note(env, log, left);
            left -= 1;
            if left == 0 {
                return Poll::Ready(());
            }
            env.again();
            Poll::Pending
        }),
    );
    world.step(at(0)).unwrap();
    assert_eq!(world.state(log).unwrap().tags(), [3, 2, 1]);
    assert_eq!(world.live(), 0);
}

/// Sends a random byte, waits for it to come back, then naps 5 and goes
/// again, `rounds` times, then closes its end. Notes each byte that comes
/// back.
#[derive(Audit, Fork)]
struct Ping {
    log: Id<Log>,
    end: LinkEnd,
    rounds: u32,
    phase: PingPhase,
}

#[derive(Audit, Fork)]
enum PingPhase {
    Send,
    Await,
    Nap(Instant),
}

impl<K: Kind> Step<K> for Ping {
    type Output = ();

    fn step(&mut self, env: &mut Env<'_, K>) -> Poll<()> {
        loop {
            match self.phase {
                PingPhase::Send => {
                    if self.rounds == 0 {
                        env.close(self.end);
                        return Poll::Ready(());
                    }
                    let mut byte = [0];
                    env.entropy().fill(&mut byte);
                    if let Err(_full) = env.send(self.end, Packet::new(byte)) {
                        return Poll::Pending;
                    }
                    self.phase = PingPhase::Await;
                }
                PingPhase::Await => match env.recv(self.end) {
                    Ok(Some(packet)) => {
                        let now = env.now();
                        env.state(self.log).0.push((u32::from(packet[0]), now));
                        self.rounds -= 1;
                        self.phase = PingPhase::Nap(now + ms(5));
                    }
                    Ok(None) => return Poll::Pending,
                    Err(Closed) => return Poll::Ready(()),
                },
                PingPhase::Nap(until) => match env.wake_at(until) {
                    Ok(()) => return Poll::Pending,
                    Err(_) => self.phase = PingPhase::Send,
                },
            }
        }
    }
}

/// Naps 3, then sends back what it read, until the link closes.
#[derive(Audit, Fork)]
struct Pong {
    end: LinkEnd,
    until: Option<Instant>,
}

impl<K: Kind> Step<K> for Pong {
    type Output = ();

    fn step(&mut self, env: &mut Env<'_, K>) -> Poll<()> {
        let until = *self.until.get_or_insert(env.now() + ms(3));
        if env.wake_at(until).is_ok() {
            return Poll::Pending;
        }
        match env.recv(self.end) {
            Ok(Some(packet)) => {
                // Room is unlimited on this link.
                env.send(self.end, packet).unwrap();
                let until = env.now() + ms(3);
                self.until = Some(until);
                env.wake_at(until).unwrap();
                Poll::Pending
            }
            Ok(None) => Poll::Pending,
            Err(Closed) => Poll::Ready(()),
        }
    }
}

/// A forking world with a ping and a pong, and its log.
fn ping_pong(seed: u64) -> (World<Forks>, Id<Log>, LinkEnd) {
    let mut world = World::forking(Seed::from_u64(seed));
    let log = world.add_state(Log::default());
    let (end, peer) = world.link(None);
    world.spawn(
        None,
        Ping {
            log,
            end,
            rounds: 4,
            phase: PingPhase::Send,
        },
    );
    world.spawn(
        None,
        Pong {
            end: peer,
            until: None,
        },
    );
    (world, log, peer)
}

/// Steps `world` from deadline to deadline until it has nothing left.
fn run_out<K: Kind>(world: &mut World<K>) {
    while let Some(now) = world.deadline() {
        world.step(now).unwrap();
    }
}

#[test]
fn a_fork_and_its_original_go_their_own_ways() {
    let (mut world, log, peer) = ping_pong(3);
    world.step(at(0)).unwrap();
    // The ping's byte waits in the link while the pong naps.
    assert_eq!(world.core.queued(peer), 1);
    let mut fork = world.fork();

    // The original runs to the end: it reads the packet, draws from its
    // stream, and changes its log.
    run_out(&mut world);
    assert_eq!(world.live(), 0);
    let straight = world.state(log).unwrap().0.clone();
    assert_eq!(straight.len(), 4);

    // None of that reached the fork.
    assert_eq!(fork.core.queued(peer), 1);
    assert_eq!(fork.live(), 2);
    assert!(fork.state(log).unwrap().0.is_empty());
    assert_eq!(fork.deadline(), Some(at(3)));

    // The fork then runs the same way, drawing the same bytes.
    run_out(&mut fork);
    assert_eq!(fork.state(log).unwrap().0, straight);

    // And a fork of a fork that runs further changes nothing in its
    // source.
    let (mut world, log, _) = ping_pong(3);
    world.step(at(0)).unwrap();
    let mut fork = world.fork();
    run_out(&mut fork);
    assert!(world.state(log).unwrap().0.is_empty());
    run_out(&mut world);
    assert_eq!(world.state(log).unwrap().0, straight);
}
