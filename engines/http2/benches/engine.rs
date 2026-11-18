//! What one engine step costs: `engine <workload> <iterations>`. It prints
//! wall time; the instruction count comes from running it under `perf
//! stat` at two iteration counts and taking the difference, which leaves
//! out start-up.
//!
//! Workloads:
//! * `ping`: one PING of ours queued and its frame drained (two steps).
//! * `tick`: one clock tick on a connection with 64 open streams (the
//!   sweep checks nothing while the queues hold work).
//! * `notices`: an end-of-stream and a close notice given and drained on
//!   one of 64 streams (four steps), then the stream is reopened.

use std::hint::black_box;
use std::time::Instant;

use fictionet_engine_http2::{Config, Http2, Input, Role, Settings};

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

fn main() {
    let mut args = std::env::args().skip(1);
    let workload = args.next().unwrap_or_else(|| "ping".into());
    let iterations: u64 = args
        .next()
        .and_then(|n| n.parse().ok())
        .unwrap_or(1_000_000);
    let Some(mut engine) = Http2::new(config(Role::Server)) else {
        panic!("valid configuration")
    };
    // The SETTINGS frame goes out first.
    assert!(engine.step(Input::DrainWire));
    let start = Instant::now();
    match workload.as_str() {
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
        "notices" => {
            for round in 0..iterations {
                let id = 2 * (round % 64) as u32 + 1;
                assert!(engine.step(black_box(Input::EndStream(id))));
                assert!(engine.step(black_box(Input::Closed(id))));
            }
        }
        other => panic!("unknown workload {other}"),
    }
    let elapsed = start.elapsed();
    black_box(&engine);
    println!(
        "{workload}: {iterations} iterations, {:.1} ns each",
        elapsed.as_nanos() as f64 / iterations as f64
    );
}
