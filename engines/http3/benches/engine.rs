//! What the HTTP/3 engine costs per event, on divan and bench-support.
//!
//! - `data`: chunks of unknown-stream octets on live peer streams (the
//!   per-packet path this engine takes now), 64 per call, with 1, 8 or 16
//!   peer rows live beside the three critical rows.
//! - `stream`: the whole life of one peer unidirectional stream of unknown
//!   type: open, type, two data chunks, FIN, retirement (six events), with
//!   eight other peer rows live.
//! - `startup`: a new connection through control, encoder and decoder
//!   stream startup, with every command and notification taken.
//! - `allocate`: one local unidirectional stream allocated and returned:
//!   the request, the provider's answer and the abandonment (three
//!   events), with the request, the notification and the reset taken.
//!
//! The counts include the driver: building each event and taking each
//! queued item. `main` prints the size of the engine and of each item.

use std::hint::black_box;
use std::mem::size_of;

use divan::Bencher;
use fictionet_bench_support::Bench;
use fictionet_engine_http3::{
    Capacity, Config, Critical, Direction, Event, Http3, Lower, PeerSettings, Role, Row, Setup,
    Upper,
};

const ROWS: usize = 128;
type Engine = Http3<ROWS, 64, 64>;

fn main() {
    println!(
        "size_of: Http3<{ROWS}, 64, 64> {} bytes, Row {}, Lower {}, Upper {}, Event {}",
        size_of::<Engine>(),
        size_of::<Row>(),
        size_of::<Lower>(),
        size_of::<Upper>(),
        size_of::<Event>()
    );
    fictionet_bench_support::main();
}

fn config() -> Config {
    Config {
        role: Role::Server,
        decoder_required: true,
        settings_count: 3,
        field_max: 16384,
        capacity: Capacity {
            lower: 40,
            upper: 16386,
            outstanding: 0,
            mandatory: 24,
            lower_items: 40,
            upper_items: 64,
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
        idempotent_empty: false,
        table_capacity_bytes: 4096,
        blocked_streams_max: 1,
    }
}

const SETUP: Setup = Setup {
    early_attempted: false,
    early_accepted: false,
    remembered: PeerSettings {
        fields: None,
        table: 0,
        blocked: 0,
    },
};

fn take(engine: &mut Engine, event: Event) -> bool {
    engine.handle(event).is_ok()
}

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

/// Takes commands up to the open request for `kind` and answers it; gives
/// how many commands it took.
fn open_critical(engine: &mut Engine, kind: Critical, stream: u64) -> u64 {
    let mut taken = 1;
    let request = loop {
        match engine.pop_lower() {
            Some(Lower::RequestOpen(r)) => break r,
            Some(other) => {
                black_box(other);
                taken += 1;
            }
            None => panic!("no stream request"),
        }
    };
    assert_eq!(request.ticket, kind.ticket());
    assert!(take(engine, Event::Opened { request, stream }));
    taken
}

/// A server with its three critical streams open and `peers` peer
/// unidirectional streams of unknown type alive. Returns the commands and
/// notifications it took.
fn start(engine: &mut Engine, peers: u64) -> u64 {
    assert!(take(engine, Event::SendOpportunity));
    let mut taken = open_critical(engine, Critical::Control, 3);
    assert!(take(engine, Event::OpenQpack(Critical::Encoder)));
    taken += open_critical(engine, Critical::Encoder, 7);
    assert!(take(engine, Event::OpenQpack(Critical::Decoder)));
    taken += open_critical(engine, Critical::Decoder, 11);
    for k in 0..peers {
        let stream = 2 + 4 * k;
        assert!(take(engine, Event::PeerOpen(stream)));
        assert!(take(
            engine,
            Event::Prefix {
                stream,
                kind: 0x21,
                stop_unknown: false,
            }
        ));
    }
    taken + take_all(engine)
}

fn running(peers: u64) -> Engine {
    let mut engine = Engine::new(config(), SETUP).expect("valid configuration");
    start(&mut engine, peers);
    engine
}

/// 64 data chunks over the live peer streams; gives how many were taken.
fn chunks(engine: &mut Engine, peers: u64, next: &mut u64) -> u64 {
    let mut accepted = 0;
    for _ in 0..64 {
        let stream = 2 + 4 * (*next % peers);
        *next += 1;
        accepted += take(
            engine,
            black_box(Event::UnknownData {
                stream,
                length: 1200,
            }),
        ) as u64;
    }
    accepted
}

#[divan::bench(args = [1, 8, 16])]
fn data(bencher: Bencher, peers: u64) {
    let mut engine = running(peers);
    let mut next = 0;
    let mut accepted = 0;
    let calls = Bench::new(bencher)
        .case(peers)
        .items(64)
        .run(|| accepted += chunks(&mut engine, peers, &mut next));
    assert_eq!(accepted, 64 * calls, "every chunk was taken");
}

/// One peer stream's life; gives how many of its six events were taken.
fn lifetime(engine: &mut Engine, next: &mut u64) -> u64 {
    let stream = *next;
    *next += 4;
    let mut accepted = 0;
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
        accepted += take(engine, black_box(event)) as u64;
    }
    accepted
}

#[divan::bench]
fn stream(bencher: Bencher) {
    let mut engine = running(8);
    let mut next = 2 + 4 * 8;
    let mut accepted = 0;
    let calls = Bench::new(bencher)
        .items(6)
        .run(|| accepted += lifetime(&mut engine, &mut next));
    assert_eq!(accepted, 6 * calls, "every event was taken");
}

#[divan::bench]
fn startup(bencher: Bencher) {
    let mut taken = 0;
    let calls = Bench::new(bencher).run(|| {
        let mut engine = Engine::new(config(), SETUP).expect("valid configuration");
        taken += start(black_box(&mut engine), 0);
    });
    // Three open requests, three stream types and SETTINGS.
    assert_eq!(taken, 7 * calls, "every startup item was taken");
}

/// One allocation, its answer and its abandonment; gives how many of the
/// three events were taken.
fn allocation(engine: &mut Engine, next: &mut u64) -> u64 {
    let stream = *next;
    *next += 4;
    let mut accepted = take(engine, black_box(Event::Allocate(Direction::Uni))) as u64;
    let request = match engine.pop_lower() {
        Some(Lower::RequestOpen(request)) => request,
        _ => panic!("no stream request"),
    };
    accepted += take(engine, black_box(Event::Opened { request, stream })) as u64;
    black_box(engine.pop_upper());
    accepted += take(
        engine,
        black_box(Event::AbandonAllocation {
            direction: Direction::Uni,
            stream,
        }),
    ) as u64;
    black_box(engine.pop_lower());
    accepted
}

#[divan::bench]
fn allocate(bencher: Bencher) {
    let mut engine = running(0);
    let mut next = 15;
    let mut accepted = 0;
    let calls = Bench::new(bencher)
        .items(3)
        .run(|| accepted += allocation(&mut engine, &mut next));
    assert_eq!(accepted, 3 * calls, "every event was taken");
}
