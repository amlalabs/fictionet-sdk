//! The world core with thousands of procs, in the shape the network takes:
//! one proc per connection, each with its own budget node, fed by one
//! dispatcher proc over a link of its own. A connection charges for each
//! packet it takes, holds the charge until a retransmit-like timer gives
//! it back, parks when its node is full, and ends after a while, when the
//! dispatcher opens a new connection in its place. Another puts every
//! connection under one shared node with room for half of them, where
//! charges of one to three packets' worth wait for each other's room. A
//! last bench runs procs that do nothing but sleep and wake. Before the
//! benches it prints the size of a run's proc slot.

use std::collections::VecDeque;
use std::task::Poll;

use divan::Bencher;
use divan::counter::ItemsCount;
use fictionet::Packet;
use fictionet::time::{Instant, ms};
use fictionet::world::{BudgetId, Charge, Edge, Env, LinkEnd, Step, World, lab};

fn main() {
    // Every proc slot of a run is as large as the largest arm of its proc
    // enum, and a run has one slot per task.
    println!(
        "a run's proc slot: {} bytes, of which an async task is {}",
        size_of::<fictionet::stdlib::Proc<fictionet::AsyncProcs>>(),
        size_of::<fictionet::Async>()
    );
    divan::main();
}

/// How many packets the longest-lived connection takes.
const ROUNDS: u64 = 20;

/// What a connection charges for each packet it holds.
const HOLDS: usize = 1024;

/// How many packets' worth a connection's node has room for.
const ROOM: usize = 3;

/// The procs of the bench's worlds.
enum Part {
    Dispatcher(Dispatcher),
    Connection(Connection),
    Sleeper { period: u64, left: u64 },
}

/// Opens `live` connections, each with its own node and link, sends one
/// packet a millisecond down every link, and opens a new connection in
/// place of each that ends, until it has opened `total`.
struct Dispatcher {
    live: usize,
    total: u64,
    opened: u64,
    ends: Vec<Option<LinkEnd>>,
    /// The limit of the one node every connection is spawned into, if
    /// they share one, and that node, once made.
    shared_limit: Option<usize>,
    shared: Option<BudgetId>,
    /// With replies: its inbox's read and post ends, once made. Each link
    /// is then paid for by its connection's node, and each connection
    /// posts a reply to the inbox for every packet it takes.
    replies: Option<Option<(LinkEnd, LinkEnd)>>,
}

/// Takes the packets sent to it, charging for each and holding the charge
/// until its timer, `period` milliseconds on, gives the oldest back. It
/// parks while its node has no room, with the packet in hand, and ends
/// after `life` packets.
struct Connection {
    end: LinkEnd,
    /// What it charges for each packet it holds.
    bytes: usize,
    period: u64,
    life: u64,
    taken: u64,
    in_hand: bool,
    held: VecDeque<Charge>,
    gives_back: Option<Instant>,
    /// The dispatcher's inbox, to post a reply to for each packet taken.
    replies: Option<LinkEnd>,
}

impl Dispatcher {
    /// Opens connection number `opened` at its own node and link.
    fn open(&mut self, env: &mut Env<'_, (), Part>) -> LinkEnd {
        let n = self.opened;
        self.opened += 1;
        let node = self
            .shared
            .unwrap_or_else(|| env.child_budget(ROOM * HOLDS));
        let post = self.replies.flatten().map(|(_, post)| post);
        let (mine, theirs) = match post {
            Some(_) => env.link_in(node, None),
            None => env.link(None),
        };
        let connection = env.spawn_in(
            node,
            Part::Connection(Connection {
                end: theirs,
                bytes: if self.shared.is_some() {
                    HOLDS * (1 + (n % ROOM as u64) as usize)
                } else {
                    HOLDS
                },
                period: 1 + n % 7,
                life: 1 + n % ROUNDS,
                taken: 0,
                in_hand: false,
                held: VecDeque::new(),
                gives_back: None,
                replies: post,
            }),
        );
        env.give(theirs, connection);
        mine
    }

    fn step(&mut self, env: &mut Env<'_, (), Part>) -> Poll<()> {
        if self.shared.is_none()
            && let Some(limit) = self.shared_limit
        {
            self.shared = Some(env.child_budget(limit));
        }
        if let Some(None) = self.replies {
            self.replies = Some(Some(env.inbox(None)));
        }
        if let Some(Some((read, _))) = self.replies {
            while let Ok(Some(_)) = env.recv(read) {}
        }
        if self.ends.is_empty() {
            for _ in 0..self.live {
                let end = self.open(env);
                self.ends.push(Some(end));
            }
        }
        for at in 0..self.ends.len() {
            let Some(end) = self.ends[at] else { continue };
            // A connection that ended closed its end: close this one, so
            // the link goes, and open another.
            if env.recv(end).is_err() {
                env.close(end);
                self.ends[at] = None;
                if self.opened < self.total {
                    let end = self.open(env);
                    self.ends[at] = Some(end);
                }
            }
            // A packet a full connection has no room for is dropped, as the
            // network drops a segment a connection cannot take, and the
            // next one goes a millisecond later.
            if let Some(end) = self.ends[at] {
                let _ = env.send(end, Packet::new([1, 2, 3, 4]));
            }
        }
        if self.ends.iter().all(Option::is_none) {
            return Poll::Ready(());
        }
        env.wake_at(env.now() + ms(1)).unwrap();
        Poll::Pending
    }
}

impl Connection {
    fn step(&mut self, env: &mut Env<'_, (), Part>) -> Poll<()> {
        loop {
            let now = env.now();
            if let Some(at) = self.gives_back
                && at <= now
            {
                let charge = self
                    .held
                    .pop_front()
                    .expect("a timer is armed while it holds");
                env.release(charge);
                self.gives_back = (!self.held.is_empty()).then(|| now + ms(self.period));
            }
            if self.in_hand {
                let Some(charge) = env.charge(self.bytes) else {
                    return self.wait(env);
                };
                self.held.push_back(charge);
                self.in_hand = false;
                self.taken += 1;
                self.gives_back.get_or_insert(now + ms(self.period));
                if let Some(post) = self.replies {
                    env.send(post, Packet::new([5, 6, 7, 8]))
                        .expect("an unlimited inbox takes every packet");
                }
            }
            if self.taken == self.life {
                for charge in self.held.drain(..) {
                    env.release(charge);
                }
                env.close(self.end);
                return Poll::Ready(());
            }
            match env.recv(self.end) {
                Ok(Some(_)) => self.in_hand = true,
                Ok(None) => return self.wait(env),
                Err(_) => return Poll::Ready(()),
            }
        }
    }

    /// Waits for whatever it has declared, and for its timer.
    fn wait(&mut self, env: &mut Env<'_, (), Part>) -> Poll<()> {
        if let Some(at) = self.gives_back {
            env.wake_at(at).expect("a timer that has come was handled");
        }
        Poll::Pending
    }
}

impl Step<(), Part> for Part {
    type Output = ();

    fn step(&mut self, env: &mut Env<'_, (), Part>) -> Poll<()> {
        match self {
            Part::Dispatcher(dispatcher) => dispatcher.step(env),
            Part::Connection(connection) => connection.step(env),
            Part::Sleeper { period, left } => {
                if *left == 0 {
                    return Poll::Ready(());
                }
                *left -= 1;
                env.wake_at(env.now() + ms(*period)).unwrap();
                Poll::Pending
            }
        }
    }
}

/// Runs `world` in the lab until every proc is done.
fn run(mut world: World<(), Part>) {
    lab(&mut world, &mut Edge::new()).expect("every proc of the bench ends");
    assert_eq!(world.live(), 0);
}

/// A world of `live` connections at once, two connections' worth opened
/// in all, with replies or without.
fn dispatched(live: usize, replies: bool, shared_limit: Option<usize>) -> World<(), Part> {
    let mut world = World::new(());
    world.spawn(
        None,
        Part::Dispatcher(Dispatcher {
            live,
            total: 2 * live as u64,
            opened: 0,
            ends: Vec::new(),
            shared_limit,
            shared: None,
            replies: replies.then_some(None),
        }),
    );
    world
}

/// `live` connections at once, each with its own node, link and timer,
/// two connections' worth opened in all.
#[divan::bench(args = [1000, 4000], sample_count = 3, sample_size = 1)]
fn connections(bencher: Bencher, live: usize) {
    bencher
        .counter(ItemsCount::new(2 * live as u64))
        .with_inputs(|| dispatched(live, false, None))
        .bench_local_values(run);
}

/// As [`connections`], with each connection's link paid for by its own
/// node and a reply posted to the dispatcher's inbox for each packet.
#[divan::bench(args = [1000, 4000], sample_count = 3, sample_size = 1)]
fn connections_with_replies(bencher: Bencher, live: usize) {
    bencher
        .counter(ItemsCount::new(2 * live as u64))
        .with_inputs(|| dispatched(live, true, None))
        .bench_local_values(run);
}

/// Connections of different charge sizes fill one shared node. Their
/// release timers keep running while other connections wait for room.
#[divan::bench(args = [1000, 4000], sample_count = 3, sample_size = 1)]
fn connections_with_shared_room(bencher: Bencher, live: usize) {
    bencher
        .counter(ItemsCount::new(2 * live as u64))
        .with_inputs(|| dispatched(live, false, Some(live * HOLDS / 2)))
        .bench_local_values(run);
}

/// Procs that only sleep and wake, at many different times.
#[divan::bench(args = [1000, 4000], sample_count = 3, sample_size = 1)]
fn timers(bencher: Bencher, procs: u64) {
    bencher
        .counter(ItemsCount::new(procs * ROUNDS))
        .with_inputs(|| {
            let mut world = World::new(());
            for n in 0..procs {
                world.spawn(
                    None,
                    Part::Sleeper {
                        period: 1 + n % 97,
                        left: ROUNDS,
                    },
                );
            }
            world
        })
        .bench_local_values(run);
}
