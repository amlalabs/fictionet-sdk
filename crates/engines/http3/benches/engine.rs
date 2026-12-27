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
//! - `too_large`: field-section admission and the 431 path on a populated
//!   stream table: a request stream opens beside 1, 50 or 99 live request
//!   rows, its section prefix arrives, the reader reports a section past
//!   the limit, the application sends the owed Stream Cancellation, the
//!   response, stops and cancellation are taken and the row retires (six
//!   events).
//!
//! The counts include the driver: building each event and taking each
//! queued item. `main` prints the size of the engine and of each item.

use std::hint::black_box;
use std::mem::size_of;

use divan::Bencher;
use fictionet_bench_support::Bench;
use fictionet_engine_http3::{
    Capacity, Config, Critical, DecoderInstruction, Direction, Error, Event, Http3, Lower,
    PeerSettings, Role, Row, Setup, Status, Upper,
};
use fictionet_proto_qpack::qpack::Prefix;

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

/// A server with its critical streams open and `requests` peer request
/// streams live, each still receiving.
fn requests_running(requests: u64) -> Engine {
    let mut engine = running(0);
    for k in 0..requests {
        assert!(take(&mut engine, Event::PeerOpen(4 * k)));
    }
    engine
}

/// One oversized field section on a fresh request stream among `live`
/// others: the stream opens, its section prefix arrives (Required Insert
/// Count 0, Delta Base 0), the reader reports a minimum past the limit, the
/// 431 response, FIN and STOP_SENDING are queued, the application sends the
/// Stream Cancellation the decoder owes (RFC 9204 section 4.4.2), the
/// commands are taken, and the row retires. Gives the events taken and the
/// commands drained.
fn too_large_once(engine: &mut Engine, next: &mut u64) -> (u64, u64) {
    let stream = *next;
    *next += 4;
    let mut accepted = 0;
    for (k, event) in [
        Event::PeerOpen(stream),
        Event::SectionRequired {
            stream,
            push: None,
            encoded: 0,
        },
        Event::SectionPrefix {
            stream,
            push: None,
            prefix: Prefix {
                insert_count: 0,
                sign: false,
                delta_base: 0,
            },
        },
        Event::SectionTooLarge {
            stream,
            minimum: 16385,
        },
        Event::Feedback(DecoderInstruction::StreamCancel(stream)),
    ]
    .into_iter()
    .enumerate()
    {
        let taken = take(engine, black_box(event));
        assert!(taken, "event {k} on stream {stream} was refused");
        accepted += taken as u64;
    }
    let drained = take_all(engine);
    let retired = take(engine, black_box(Event::RetireStream(stream)));
    assert!(retired, "stream {stream} did not retire");
    accepted += retired as u64;
    (accepted, drained)
}

/// Once, outside timing, the transaction `too_large_once` measures: after
/// the application's Stream Cancellation the lower queue holds the 431
/// response, FIN, STOP_SENDING with H3_NO_ERROR (RFC 9114 section 4.1.1)
/// and the Stream Cancellation on decoder stream 11, in that order, and the
/// upper queue nothing.
fn check_too_large(live: u64) {
    let mut engine = requests_running(live);
    let stream = 4 * live;
    for event in [
        Event::PeerOpen(stream),
        Event::SectionRequired {
            stream,
            push: None,
            encoded: 0,
        },
        Event::SectionPrefix {
            stream,
            push: None,
            prefix: Prefix {
                insert_count: 0,
                sign: false,
                delta_base: 0,
            },
        },
        Event::SectionTooLarge {
            stream,
            minimum: 16385,
        },
        Event::Feedback(DecoderInstruction::StreamCancel(stream)),
    ] {
        assert!(take(&mut engine, event));
    }
    assert!(matches!(
        engine.pop_lower(),
        Some(Lower::Status { stream: s, status: Status::FieldsTooLarge }) if s == stream
    ));
    assert!(matches!(engine.pop_lower(), Some(Lower::Finish(s)) if s == stream));
    assert!(matches!(
        engine.pop_lower(),
        Some(Lower::Stop { stream: s, error: Error::NoError }) if s == stream
    ));
    assert!(matches!(
        engine.pop_lower(),
        Some(Lower::StreamCancel { decoder: 11, stream: s }) if s == stream
    ));
    assert!(engine.pop_lower().is_none());
    assert!(engine.pop_upper().is_none());
}

/// Field-section admission and 431 handling (RFC 9114 sections 4.2.2 and
/// 10.5.1) on a stream table holding 1, 50 or 99 other request rows.
#[divan::bench(args = [1, 50, 99])]
fn too_large(bencher: Bencher, live: u64) {
    check_too_large(live);
    let mut engine = requests_running(live);
    let mut next = 4 * live;
    let mut accepted = 0;
    let mut drained = 0;
    let calls = Bench::new(bencher).case(live).items(6).run(|| {
        let (a, d) = too_large_once(&mut engine, &mut next);
        accepted += a;
        drained += d;
    });
    assert_eq!(accepted, 6 * calls, "every event was taken");
    assert_eq!(
        drained,
        4 * calls,
        "the 431, FIN, STOP_SENDING and Stream Cancellation left"
    );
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
