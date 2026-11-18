//! What one engine operation costs: `engine <workload> <iterations>`. It
//! prints wall time; the instruction count comes from running it under
//! `perf stat` at two iteration counts and taking the difference, which
//! leaves out start-up (`measure.sh` beside this file does that).
//!
//! Workloads, one iteration each:
//! * `ping`: one PING of ours queued and its frame drained (two steps).
//! * `tick`: one clock tick on a connection with empty queues and no
//!   stored streams (the step and its sweep).
//! * `hpack-indexed`: one request field block of eight fields decoded,
//!   seven of them references to the static and dynamic tables and one
//!   literal not indexed, as a client's later requests look.
//! * `hpack-literal`: one field block of four literal fields with
//!   incremental indexing decoded, each inserted and older entries evicted
//!   from a 4,096-octet table.

use std::hint::black_box;
use std::time::Instant;

use fictionet_codec::Emit;
use fictionet_codec::parse::Span;
use fictionet_engine_http2::hpack::{Fields, Table};
use fictionet_engine_http2::{Config, Http2, Input, Role, Settings};
use fictionet_proto_hpack::hpack::{Indexing, Literal, Name, Representation};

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

fn engine_workload(workload: &str, iterations: u64) {
    let Some(mut engine) = Http2::new(config(Role::Server)) else {
        panic!("valid configuration")
    };
    // The SETTINGS frame goes out first.
    assert!(engine.step(Input::DrainWire));
    match workload {
        "ping" => {
            for round in 0..iterations {
                assert!(engine.step(black_box(Input::Ping(round.to_be_bytes()))));
                assert!(engine.step(black_box(Input::DrainWire)));
            }
        }
        "tick" => {
            for _ in 0..iterations {
                assert!(engine.step(black_box(Input::Tick(0))));
            }
        }
        other => panic!("unknown workload {other}"),
    }
    black_box(&engine);
}

fn hpack_workload(workload: &str, iterations: u64) {
    let Some(mut table) = Table::new(4096, 4096) else {
        panic!("valid table")
    };
    let mut out = Fields::with_budget(16384);
    let mut text = Vec::new();
    // The first request puts its authority, user agent and accept fields
    // in the dynamic table.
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
    let first = block(&first, &text);
    assert_eq!(table.decode(&first, &mut out), Ok(()));
    let mut text = Vec::new();
    let wire = match workload {
        "hpack-indexed" => {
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
            block(&representations, &text)
        }
        "hpack-literal" => {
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
            block(&representations, &text)
        }
        other => panic!("unknown workload {other}"),
    };
    for _ in 0..iterations {
        assert_eq!(table.decode(black_box(&wire), &mut out), Ok(()));
        black_box(out.len());
    }
}

fn main() {
    let mut args = std::env::args().skip(1);
    let workload = args.next().unwrap_or_else(|| "ping".into());
    let iterations: u64 = args
        .next()
        .and_then(|n| n.parse().ok())
        .unwrap_or(1_000_000);
    let start = Instant::now();
    if workload.starts_with("hpack") {
        hpack_workload(&workload, iterations);
    } else {
        engine_workload(&workload, iterations);
    }
    let elapsed = start.elapsed();
    println!(
        "{workload}: {iterations} iterations, {:.1} ns each",
        elapsed.as_nanos() as f64 / iterations as f64
    );
}
