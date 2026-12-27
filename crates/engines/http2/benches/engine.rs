//! What one engine operation costs, with divan and the instruction counts
//! of `fictionet-bench-support`. One call is:
//!
//! * `ping`: one PING of ours queued and its frame drained (two steps).
//! * `tick`: one clock tick on a connection with empty queues and no
//!   stored streams (the step and its sweep).
//! * `hpack_indexed`: one request field block of eight fields decoded,
//!   seven of them references to the static and dynamic tables and one
//!   literal not indexed, as a client's later requests look. Counted per
//!   field.
//! * `hpack_literal`: one field block of four literal fields with
//!   incremental indexing decoded, each inserted and older entries evicted
//!   from a 4,096-octet table. Counted per field.
//!
//! The engine does not yet open streams from received HEADERS, so there
//! are no cases with stored streams, DATA or WINDOW_UPDATE yet.

use divan::Bencher;
use fictionet_bench_support::Bench;
use fictionet_codec::emit::Emit;
use fictionet_codec::parse::Span;
use fictionet_engine_http2::hpack::{Fields, Table};
use fictionet_engine_http2::{Config, Http2, Input, Role, Settings, Stream, Transmission};
use fictionet_proto_hpack::hpack::{Indexing, Literal, Name, Representation};
use std::hint::black_box;

fn main() {
    println!("engine bytes: {}", size_of::<Http2<()>>());
    println!("stream record bytes: {}", size_of::<Stream>());
    println!("transmission bytes: {}", size_of::<Transmission<()>>());
    println!("hpack table bytes: {}", size_of::<Table>());
    fictionet_bench_support::main();
}

fn config(role: Role) -> Config<()> {
    Config {
        role,
        ours: Settings::initial(),
        authorities: Vec::new(),
        rtt_milliseconds: 100,
        settings_processing_milliseconds: 5000,
        reserved_stream_limit: 100,
        queued_output_limit: 256,
        outstanding_settings_limit: 4,
        field_block_limit: 1 << 24,
        stored_stream_limit: 256,
        receive_buffer_limit: 1 << 24,
        queued_output_byte_limit: 1 << 24,
    }
}

/// A server whose preface SETTINGS has gone out.
fn server() -> Http2<()> {
    let Some(mut engine) = Http2::new(config(Role::Server)) else {
        panic!("valid configuration")
    };
    assert!(engine.step(Input::DrainWire));
    engine
}

/// One PING of ours queued and its frame written.
#[divan::bench]
fn ping(bencher: Bencher) {
    let mut engine = server();
    let mut round = 0u64;
    let calls = Bench::new(bencher).run(|| {
        let queued = engine.step(black_box(Input::Ping(round.to_be_bytes())));
        let written = engine.step(black_box(Input::DrainWire));
        round += 1;
        queued & written
    });
    assert_eq!(round, calls, "every PING was queued and written");
}

/// One clock tick on an idle connection.
#[divan::bench]
fn tick(bencher: Bencher) {
    let mut engine = server();
    Bench::new(bencher).run(|| engine.step(black_box(Input::Tick(0))));
    assert!(engine.failure().is_none());
}

/// Field block octets for `representations`, string literals in `text`.
fn block(representations: &[Representation], text: &[u8]) -> Vec<u8> {
    let mut out = Vec::new();
    for representation in representations {
        let Ok(mut put) = representation.emitter(text) else {
            panic!("emittable")
        };
        let mut room = [0u8; 1024];
        let (written, done) = put.emit(&mut room);
        assert!(done);
        out.extend_from_slice(&room[..written]);
    }
    out
}

/// A literal field whose name and value are appended to `text`.
fn literal(text: &mut Vec<u8>, name: &[u8], value: &[u8], indexing: Indexing) -> Representation {
    let name_start = text.len();
    text.extend_from_slice(name);
    let value_start = text.len();
    text.extend_from_slice(value);
    Representation::Literal {
        name: Name::Literal(Literal {
            value: Span {
                start: name_start,
                end: value_start,
            },
            huffman: false,
        }),
        value: Literal {
            value: Span {
                start: value_start,
                end: text.len(),
            },
            huffman: false,
        },
        indexing,
    }
}

/// A decoding context after a first request put its authority, user agent
/// and accept fields in the dynamic table.
fn warm_table(out: &mut Fields) -> Table {
    let Some(mut table) = Table::new(4096, 4096) else {
        panic!("valid table")
    };
    let mut text = Vec::new();
    let first = [
        Representation::Indexed(2),
        Representation::Indexed(7),
        Representation::Indexed(5),
        literal(
            &mut text,
            b":authority",
            b"www.example.com",
            Indexing::Incremental,
        ),
        literal(
            &mut text,
            b"user-agent",
            b"fictionet-bench/1.0 (x86_64)",
            Indexing::Incremental,
        ),
        literal(
            &mut text,
            b"accept",
            b"text/html,application/xhtml+xml",
            Indexing::Incremental,
        ),
    ];
    assert_eq!(table.decode(&block(&first, &text), out), Ok(()));
    table
}

/// A later request: seven references and one literal not indexed.
#[divan::bench]
fn hpack_indexed(bencher: Bencher) {
    let mut out = Fields::with_budget(16384);
    let mut table = warm_table(&mut out);
    let mut text = Vec::new();
    let representations = [
        Representation::Indexed(2),
        Representation::Indexed(7),
        Representation::Indexed(5),
        Representation::Indexed(64),
        Representation::Indexed(63),
        Representation::Indexed(62),
        Representation::Indexed(16),
        literal(
            &mut text,
            b"cookie",
            b"session=0123456789abcdef",
            Indexing::Never,
        ),
    ];
    let wire = block(&representations, &text);
    Bench::new(bencher).items(representations.len()).run(|| {
        let decoded = table.decode(black_box(&wire), &mut out);
        (decoded, out.len())
    });
    assert_eq!(out.len(), representations.len());
}

/// Four literals with incremental indexing, each inserted and older
/// entries evicted.
#[divan::bench]
fn hpack_literal(bencher: Bencher) {
    let mut out = Fields::with_budget(16384);
    let mut table = warm_table(&mut out);
    let mut text = Vec::new();
    let representations = [
        literal(
            &mut text,
            b"x-request-id",
            b"7f3a9c2e-51b0-4d8e-9f21-0a6c3b7d1e44",
            Indexing::Incremental,
        ),
        literal(
            &mut text,
            b"x-forwarded-for",
            b"198.51.100.17, 203.0.113.5",
            Indexing::Incremental,
        ),
        literal(
            &mut text,
            b"traceparent",
            b"00-4bf92f3577b34da6a3ce929d0e0e4736-00f067aa0ba902b7-01",
            Indexing::Incremental,
        ),
        literal(
            &mut text,
            b"referer",
            b"https://www.example.com/catalog/items?page=3",
            Indexing::Incremental,
        ),
    ];
    let wire = block(&representations, &text);
    Bench::new(bencher).items(representations.len()).run(|| {
        let decoded = table.decode(black_box(&wire), &mut out);
        (decoded, out.len())
    });
    assert_eq!(out.len(), representations.len());
}
