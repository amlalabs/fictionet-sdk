//! What the HTTP/3 engine costs per event: `engine <workload> <iterations>`.
//! It prints wall time; the instruction count comes from running it under
//! `perf stat -e instructions:u` at two iteration counts and taking the
//! difference, which leaves out start-up.
//!
//! Workloads, each iteration one operation:
//! - `data`: one chunk of unknown-stream octets on a live stream (the
//!   per-packet path this engine takes now).
//! - `stream`: the whole life of one peer unidirectional stream of unknown
//!   type: open, type, two data chunks, FIN, retirement (six events).
//! - `startup`: a new connection through control, encoder and decoder
//!   stream startup, with every command and notification taken.
//! - `allocate`: one local unidirectional stream allocated and returned:
//!   the request, the provider's answer and the abandonment (three
//!   events), with the request, the notification and the reset taken.
//!
//! A lookup scans the live rows once per event, so the `stream` and `data`
//! costs are measured with the critical rows and eight peer rows live.

use std::hint::black_box;
use std::time::Instant;

use fictionet_engine_http3::{
    Capacity, Config, Critical, Direction, Event, Http3, Lower, Role, Setup,
};

const ROWS: usize = 128;
type Engine = Http3<ROWS, 64, 128>;

/// `handle`, as whether the event was taken.
trait Take {
    fn take(&mut self, event: Event) -> bool;
}

impl Take for Engine {
    fn take(&mut self, event: Event) -> bool {
        self.handle(event).is_ok()
    }
}

fn config() -> Config {
    Config {
        role: Role::Server,
        decoder_required: true,
        settings_count: 3,
        field_max: 100,
        capacity: Capacity {
            lower: 40,
            upper: 128,
            outstanding: 0,
            mandatory: 24,
        },
        max_bidirectional: 100,
        bidirectional_credit: 100,
        max_unidirectional: 16,
        unidirectional_credit: 1024,
        push_wait: 1000,
        idle_timeout: 30_000,
        maximum_remembered_pushes: 16,
        maximum_unknown_bytes: u64::MAX / 2,
        maximum_local_streams: 8,
    }
}

const SETUP: Setup = Setup {
    early_attempted: false,
    early_accepted: false,
};

fn take_all(engine: &mut Engine) -> u64 {
    let mut taken = 0;
    while let Some(command) = engine.pop_lower() {
        black_box(command);
        taken += 1;
    }
    while let Some(note) = engine.pop_upper() {
        black_box(note);
        taken += 1;
    }
    taken
}

fn open_critical(engine: &mut Engine, kind: Critical, stream: u64) {
    let request = loop {
        match engine.pop_lower() {
            Some(Lower::RequestOpen(r)) => break r,
            Some(other) => {
                black_box(other);
            }
            None => panic!("no stream request"),
        }
    };
    assert_eq!(request.ticket, kind.ticket());
    assert!(engine.take(Event::Opened { request, stream }));
}

/// A server with its three critical streams open and `peers` peer
/// unidirectional streams of unknown type alive.
fn running(peers: u64) -> Engine {
    let mut engine = Engine::new(config(), SETUP).expect("valid configuration");
    assert!(engine.take(Event::SendOpportunity));
    open_critical(&mut engine, Critical::Control, 3);
    assert!(engine.take(Event::OpenQpack(Critical::Encoder)));
    open_critical(&mut engine, Critical::Encoder, 7);
    assert!(engine.take(Event::OpenQpack(Critical::Decoder)));
    open_critical(&mut engine, Critical::Decoder, 11);
    for k in 0..peers {
        let stream = 2 + 4 * k;
        assert!(engine.take(Event::PeerOpen(stream)));
        assert!(engine.take(Event::Prefix {
            stream,
            kind: 0x21,
            stop_unknown: false,
        }));
    }
    take_all(&mut engine);
    engine
}

fn data(iterations: u64) -> u64 {
    let mut engine = running(8);
    let mut accepted = 0;
    for k in 0..iterations {
        let stream = 2 + 4 * (k % 8);
        accepted += engine.take(black_box(Event::UnknownData {
            stream,
            length: 1200,
        })) as u64;
    }
    accepted
}

fn stream(iterations: u64) -> u64 {
    let mut engine = running(8);
    let mut accepted = 0;
    let mut next = 2 + 4 * 8;
    for _ in 0..iterations {
        let stream = next;
        next += 4;
        for event in [
            Event::PeerOpen(stream),
            Event::Prefix {
                stream,
                kind: 0x21,
                stop_unknown: false,
            },
            Event::UnknownData {
                stream,
                length: 1200,
            },
            Event::UnknownData {
                stream,
                length: 300,
            },
            Event::Finish(stream),
            Event::RetireStream(stream),
        ] {
            accepted += engine.take(black_box(event)) as u64;
        }
    }
    accepted
}

fn startup(iterations: u64) -> u64 {
    let mut taken = 0;
    for _ in 0..iterations {
        let mut engine = running(0);
        taken += take_all(black_box(&mut engine));
    }
    taken
}

fn allocate(iterations: u64) -> u64 {
    let mut engine = running(0);
    let mut accepted = 0;
    let mut next = 15;
    for _ in 0..iterations {
        let stream = next;
        next += 4;
        accepted += engine.take(black_box(Event::Allocate(Direction::Uni))) as u64;
        let request = match engine.pop_lower() {
            Some(Lower::RequestOpen(request)) => request,
            _ => panic!("no stream request"),
        };
        accepted += engine.take(black_box(Event::Opened { request, stream })) as u64;
        black_box(engine.pop_upper());
        accepted += engine.take(black_box(Event::AbandonAllocation {
            direction: Direction::Uni,
            stream,
        })) as u64;
        black_box(engine.pop_lower());
    }
    accepted
}

fn main() {
    let mut args = std::env::args().skip(1);
    let workload = args.next().unwrap_or_else(|| "data".into());
    let iterations: u64 = args
        .next()
        .map(|n| n.parse().expect("iteration count"))
        .unwrap_or(1_000_000);
    let start = Instant::now();
    let result = match workload.as_str() {
        "data" => data(iterations),
        "stream" => stream(iterations),
        "startup" => startup(iterations),
        "allocate" => allocate(iterations),
        other => panic!("unknown workload {other}"),
    };
    let elapsed = start.elapsed();
    println!(
        "{workload} {iterations}: {:?} ({:.1} ns per iteration), result {result}",
        elapsed,
        elapsed.as_nanos() as f64 / iterations as f64
    );
}
