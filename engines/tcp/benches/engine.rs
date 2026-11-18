//! What a TCP segment costs through two engines: `engine <workload>
//! <iterations>`. It prints wall time; the instruction count comes from
//! running it under `perf stat -e instructions` at two iteration counts and
//! taking the difference, which leaves out start-up and the handshake.
//!
//! Workloads, one iteration each:
//! - `segment`: the application writes 1460 octets on A; A sends one
//!   segment; B takes it, delivers it and sends an ACK; A takes the ACK.
//! - `stream`: the application writes 14600 octets on A; A sends ten
//!   segments; B takes them as one batch, delivers them and acknowledges
//!   every second one; A takes the ACKs.
//!
//! The counts include this driver: the buffers it allocates for writes and
//! for delivered text, and the moves of items between the two engines.

use std::cell::RefCell;
use std::collections::VecDeque;
use std::rc::Rc;
use std::time::Instant;

use fictionet_core::byte_stream::octets::Octets;
use fictionet_core::{Down, SM, Source, Time, Up};
use fictionet_engine_tcp::{
    Arrival, Below, Command, Config, IpOutput, Notice, Route, Segment, Services, State, Tcp,
};

#[derive(Clone)]
struct Buf(Rc<[u8]>);

impl AsRef<[u8]> for Buf {
    fn as_ref(&self) -> &[u8] {
        &self.0
    }
}

impl AsMut<[u8]> for Buf {
    fn as_mut(&mut self) -> &mut [u8] {
        match Rc::get_mut(&mut self.0) {
            Some(bytes) => bytes,
            None => &mut [],
        }
    }
}

/// Buffers the application has finished with, by length. The engine's
/// buffers come from here, so steady state allocates nothing.
type Pool = Rc<RefCell<Vec<Rc<[u8]>>>>;

struct World {
    iss: u32,
    pool: Pool,
}

impl Services<Buf> for World {
    fn iss(&mut self, now: u64) -> u32 {
        self.iss.wrapping_add((now as u32).wrapping_mul(250))
    }
    fn buffer(&mut self, len: usize) -> Buf {
        let mut pool = self.pool.borrow_mut();
        let mut i = 0;
        while i < pool.len() {
            if pool[i].len() == len {
                return Buf(pool.swap_remove(i));
            }
            i += 1;
        }
        Buf(Rc::from(vec![0u8; len]))
    }
    fn option_octets(&self, _route: &Option<Route>) -> u32 {
        0
    }
}

type Engine = Tcp<Buf, World, 64, 256, 1040, 65536, 1024, 64, 64, 64>;

struct Feed<T>(VecDeque<T>);

impl<T> Source<T> for Feed<T> {
    fn next(&mut self) -> Option<T> {
        self.0.pop_front()
    }
}

struct Pair {
    a: Box<Engine>,
    b: Box<Engine>,
    now: u64,
    ab: Feed<Up<Below<Buf>>>,
    ba: Feed<Up<Below<Buf>>>,
    commands: Feed<Down<Command<Buf>>>,
    delivered: u64,
    pool: Pool,
}

impl Pair {
    fn new(config: Config) -> Self {
        let pool: Pool = Rc::new(RefCell::new(Vec::new()));
        let world = |iss| World {
            iss,
            pool: pool.clone(),
        };
        let a = Box::new(Engine::new(config, world(1000)).expect("valid"));
        let b = Box::new(Engine::new(config, world(2_000_000)).expect("valid"));
        let mut pair = Pair {
            a,
            b,
            now: 0,
            ab: Feed(VecDeque::new()),
            ba: Feed(VecDeque::new()),
            commands: Feed(VecDeque::new()),
            delivered: 0,
            pool,
        };
        pair.command_b(Command::PassiveOpen);
        pair.command_a(Command::ActiveOpen {
            broadcast_remote: false,
        });
        for _ in 0..4 {
            pair.exchange();
        }
        assert_eq!(pair.a.state(), State::Established);
        assert_eq!(pair.b.state(), State::Established);
        pair
    }

    fn command_a(&mut self, command: Command<Buf>) {
        self.commands.0.push_back(Down(command));
        SM::<Down<Command<Buf>>>::step(&mut *self.a, Time(self.now), &mut self.commands);
    }

    fn command_b(&mut self, command: Command<Buf>) {
        self.commands.0.push_back(Down(command));
        SM::<Down<Command<Buf>>>::step(&mut *self.b, Time(self.now), &mut self.commands);
    }

    /// Moves every segment one way: from `from`'s IP queue to `to`'s input.
    fn carry(from: &mut Engine, to: &mut Feed<Up<Below<Buf>>>) {
        while let Some(Down(output)) = Source::<Down<IpOutput<Buf>>>::next(from) {
            if let IpOutput::Send(packet) = output {
                to.0.push_back(Up(Below::Segment(arrival(packet.segment))));
            }
        }
        // Mark a batch: every arrival but the last says more follow.
        let count = to.0.len();
        for (i, item) in to.0.iter_mut().enumerate() {
            let Up(Below::Segment(a)) = item else {
                continue;
            };
            a.more = i + 1 < count;
        }
    }

    /// Reads the notices; each delivered buffer goes back to the pool once
    /// read.
    fn drain_notices(engine: &mut Engine, pool: &Pool) -> u64 {
        let mut octets = 0;
        while let Some(Up(notice)) = Source::<Up<Notice<Buf>>>::next(engine) {
            if let Notice::Data(Octets::Range(piece)) = notice {
                octets += piece.len() as u64;
                let buffer = piece.buffer().0.clone();
                drop(piece);
                pool.borrow_mut().push(buffer);
            }
        }
        octets
    }

    fn exchange(&mut self) {
        Self::carry(&mut self.a, &mut self.ab);
        SM::<Up<Below<Buf>>>::step(&mut *self.b, Time(self.now), &mut self.ab);
        self.delivered += Self::drain_notices(&mut self.b, &self.pool);
        Self::carry(&mut self.b, &mut self.ba);
        SM::<Up<Below<Buf>>>::step(&mut *self.a, Time(self.now), &mut self.ba);
        Self::drain_notices(&mut self.a, &self.pool);
        self.now += 1;
    }
}

fn arrival(segment: Segment<Buf>) -> Arrival<Buf> {
    Arrival {
        segment,
        broadcast_destination: false,
        source_valid: true,
        more: false,
        ce: false,
        return_route: None,
    }
}

fn main() {
    let mut args = std::env::args().skip(1).filter(|a| a != "--bench");
    let workload = args.next().unwrap_or_else(|| "segment".to_owned());
    let iterations: u64 = args.next().and_then(|n| n.parse().ok()).unwrap_or(10_000);
    let (config, write) = match workload.as_str() {
        "segment" => (
            Config {
                timestamps_enabled: false,
                ..Config::default()
            },
            1460,
        ),
        "stream" => (
            Config {
                ack_delay: Some(200),
                ..Config::default()
            },
            14600,
        ),
        "sizes" => {
            println!(
                "segment {} arrival {} below {} ip output {} notice {} engine {}",
                std::mem::size_of::<Segment<Buf>>(),
                std::mem::size_of::<Arrival<Buf>>(),
                std::mem::size_of::<Below<Buf>>(),
                std::mem::size_of::<IpOutput<Buf>>(),
                std::mem::size_of::<Notice<Buf>>(),
                std::mem::size_of::<Engine>(),
            );
            return;
        }
        other => panic!("unknown workload {other}"),
    };
    let block: Rc<[u8]> = Rc::from(vec![7u8; write]);
    let mut pair = Pair::new(config);
    let start = Instant::now();
    for _ in 0..iterations {
        let data = Octets::new(Buf(block.clone()));
        pair.command_a(Command::Write {
            data,
            urgent: false,
        });
        pair.exchange();
    }
    // Let delayed ACKs fire so every write is acknowledged.
    pair.now += 1000;
    pair.exchange();
    let elapsed = start.elapsed();
    assert_eq!(
        pair.delivered,
        iterations * write as u64,
        "every octet delivered"
    );
    println!(
        "{workload}: {iterations} iterations, {} octets delivered, {:?} ({:.1} ns/iteration)",
        pair.delivered,
        elapsed,
        elapsed.as_nanos() as f64 / iterations as f64
    );
}
