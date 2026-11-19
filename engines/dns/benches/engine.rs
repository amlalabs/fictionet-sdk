//! What one engine operation costs: `engine <workload> <iterations>`. It
//! prints wall time; the instruction count comes from running it under
//! `perf stat` at two iteration counts and taking the difference, which
//! leaves out start-up.
//!
//! Workloads, each one operation per iteration:
//! * `reject`: a lookup that fails validation (no server) is admitted,
//!   answered `badRequest` into the output queue, and drained: two calls.
//! * `busy`: a lookup arrives with every credit reserved and is answered
//!   busy at once: one call, the room test and the handle search.
//! * `churn`: a server connection is confirmed and then lost: two calls,
//!   the open table, the connection table, the output queue filter and the
//!   scan of every outstanding lookup's transmissions.
//!
//! The engine is built once; no call allocates.

use std::hint::black_box;
use std::time::Instant;

use fictionet_engine_dns::{
    Address, Config, Connection, Dns, EdnsMode, Endpoint, Input, Lookup, Name, Output, Question,
    message::Octets,
};

const SERVERS: usize = 4;

/// The octets of a received message. No workload here receives one.
struct Received(Vec<u8>);

impl Octets for Received {
    fn octets(&self) -> &[u8] {
        &self.0
    }
}

type Engine = Dns<Received, 64, SERVERS, 8, 64, 64, 1, 1>;

fn endpoint(last: u8, port: u16) -> Endpoint {
    let mut addr = [0; 16];
    addr[0] = 192;
    addr[2] = 2;
    addr[3] = last;
    Endpoint {
        addr,
        wide: false,
        port,
    }
}

fn name() -> Name {
    let wire = b"\x03www\x07example\x03com\x00";
    match Name::from_wire(wire) {
        Some(name) => name,
        None => Name::ROOT,
    }
}

fn lookup(handle: u64, servers: usize) -> Lookup<SERVERS> {
    Lookup {
        handle,
        question: Question {
            name: name(),
            qtype: 1,
            qclass: 1,
        },
        servers: [
            endpoint(53, 53),
            endpoint(54, 53),
            endpoint(55, 53),
            endpoint(56, 53),
        ],
        server_count: servers,
        deadline: u64::MAX,
        tcp_first: false,
        edns: EdnsMode::Optional,
    }
}

fn engine(work_limit: u32) -> Box<Engine> {
    let config = Config {
        work_limit,
        max_retained: 64,
        max_lookups: 64,
        udp_receive: 1232,
        udp_minimum: 2000,
        no_history: 5000,
        retry_limit: 4,
        tcp_wait: 10000,
        server_idle: 5000,
        sources: [endpoint(1, 0)],
        source_count: 1,
        excluded: [0],
        excluded_count: 0,
        listeners: [Endpoint::ZERO],
        listener_count: 0,
        unicast: [Address::ZERO],
        unicast_count: 0,
        server_hold_ms: 5000,
        held_max: 1024,
    };
    match Engine::new(config) {
        Some(engine) => Box::new(engine),
        None => panic!("the bench configuration fits the tables"),
    }
}

fn reject(iterations: u64) -> u64 {
    let mut engine = engine(4);
    let mut drained = 0;
    for handle in 0..iterations {
        black_box(engine.step(Input::Lookup(black_box(lookup(handle, 0)))));
        if let Some(Output::Failed { .. }) = engine.step(Input::Drain) {
            drained += 1;
        }
    }
    drained
}

fn busy(iterations: u64) -> u64 {
    // Seven lookups of 9 credits each leave 1 of 64: every further lookup
    // is refused.
    let mut engine = engine(4);
    for handle in 0..7 {
        engine.step(Input::Lookup(lookup(handle, SERVERS)));
    }
    let mut refused = 0;
    for handle in 7..7 + iterations {
        if let Some(Output::Failed { .. }) =
            engine.step(Input::Lookup(black_box(lookup(handle, SERVERS))))
        {
            refused += 1;
        }
    }
    refused
}

fn churn(iterations: u64) -> u64 {
    // Seven outstanding lookups are scanned on every loss.
    let mut engine = engine(4);
    for handle in 0..7 {
        engine.step(Input::Lookup(lookup(handle, SERVERS)));
    }
    let local = endpoint(1, 53);
    for key in 0..iterations {
        let connection = Connection {
            key,
            local,
            remote: endpoint(200, 40000),
            client: false,
            activity: 0,
        };
        black_box(engine.step(Input::Established(black_box(connection))));
        black_box(engine.step(Input::Closed { key }));
    }
    engine.connections() as u64
}

fn main() {
    let mut args = std::env::args().skip(1);
    let workload = args.next().unwrap_or_else(|| "reject".to_owned());
    let iterations: u64 = args
        .next()
        .and_then(|n| n.parse().ok())
        .unwrap_or(1_000_000);
    let start = Instant::now();
    let result = match workload.as_str() {
        "reject" => reject(iterations),
        "busy" => busy(iterations),
        "churn" => churn(iterations),
        other => panic!("unknown workload {other}"),
    };
    let elapsed = start.elapsed();
    println!(
        "{workload}: {iterations} operations, result {result}, {:.1} ns/operation",
        elapsed.as_nanos() as f64 / iterations as f64
    );
}
