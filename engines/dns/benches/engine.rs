//! Endpoint workloads with persistent state, allocation profiling and instruction counts.

use std::hint::black_box;

use divan::Bencher;
use fictionet_bench_support::Bench;
use rand::{RngExt, SeedableRng, rngs::StdRng};

use fictionet_engine_dns::{
    Address, Config, Connection, Dns, EdnsMode, Endpoint, Failure, Input, Lookup, Name, Output,
    Question, message::Octets,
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
        sources: [endpoint(1, 53000)],
        source_count: 1,
        excluded: [0],
        excluded_count: 0,
        listeners: [Endpoint::ZERO],
        listener_count: 0,
        unicast: [Address {
            addr: endpoint(1, 53).addr,
            wide: false,
        }],
        unicast_count: 1,
        server_hold_ms: 5000,
        held_max: 1024,
    };
    match Engine::new(config) {
        Some(engine) => Box::new(engine),
        None => panic!("the bench configuration fits the tables"),
    }
}

#[divan::bench]
fn reject(bencher: Bencher) {
    let mut engine = engine(4);
    let mut drained = 0;
    let calls = Bench::new(bencher).run(|| {
        black_box(engine.step(Input::Lookup(black_box(lookup(0, 0)))));
        if let Some(Output::Failed { .. }) = engine.step(Input::Drain) {
            drained += 1;
        }
        drained
    });
    assert_eq!(drained, calls);
}

#[divan::bench]
fn busy(bencher: Bencher) {
    // Seven lookups of 9 credits each leave 1 of 64: every further lookup
    // is refused.
    let mut engine = engine(4);
    for handle in 0..7 {
        engine.step(Input::Lookup(lookup(handle, SERVERS)));
    }
    let mut refused = 0;
    let calls = Bench::new(bencher).run(|| {
        if let Some(Output::Failed { .. }) =
            engine.step(Input::Lookup(black_box(lookup(7, SERVERS))))
        {
            refused += 1;
        }
        refused
    });
    assert_eq!(refused, calls);
}

#[divan::bench]
fn churn(bencher: Bencher) {
    // Seven outstanding lookups are scanned on every loss.
    let mut engine = engine(4);
    for handle in 0..7 {
        engine.step(Input::Lookup(lookup(handle, SERVERS)));
    }
    let local = endpoint(1, 53);
    Bench::new(bencher).run(|| {
        let connection = Connection {
            key: 0,
            local,
            remote: endpoint(200, 40000),
            client: false,
            activity: 0,
        };
        black_box(engine.step(Input::Established(black_box(connection))));
        black_box(engine.step(Input::Closed { key: 0 }));
        engine.connections()
    });
    assert_eq!(engine.connections(), 0);
}

fn cycle(engine: &mut Engine, handle: u64, id: u16) -> bool {
    let mut request = lookup(handle, 1);
    request.deadline = engine.now() + 100;
    black_box(engine.step(Input::Lookup(black_box(request))));
    black_box(engine.step(Input::Entropy { id, port: 41000 }));
    black_box(engine.step(Input::Tick { elapsed_ms: 0 }));
    let sent = matches!(
        black_box(engine.step(Input::Drain)),
        Some(Output::Query { .. })
    );
    black_box(engine.step(Input::Tick { elapsed_ms: 100 }));
    let finished = matches!(
        black_box(engine.step(Input::Drain)),
        Some(Output::Failed {
            why: Failure::Timeout,
            ..
        })
    );
    sent && finished
}

#[divan::bench]
fn query_cycle(bencher: Bencher) {
    let mut engine = engine(4);
    assert!(cycle(&mut engine, 0, 42));
    let mut rng = StdRng::seed_from_u64(12345);
    let ids: [u16; 1024] = std::array::from_fn(|_| rng.random());
    let mut completed = 0;
    let mut handle = 1;
    let calls = Bench::new(bencher).run(|| {
        let id = ids[handle as usize % ids.len()];
        completed += u64::from(cycle(&mut engine, handle, id));
        handle += 1;
        completed
    });
    assert_eq!(completed, calls);
    assert_eq!(engine.lookups(), 0);
    assert_eq!(engine.retained(), 0);
    assert_eq!(engine.queued(), 0);
}

/// A lookup that never sent (no entropy draw, so no transmission) times
/// out behind `queued` failures waiting in the output queue: its
/// `clearQueries` has nothing to drop, so the queue is not walked. Each
/// call adds one failure and drains one, so the queue stays at `queued`.
#[divan::bench(args = [0, 1, 48])]
fn expire_unsent(bencher: Bencher, queued: usize) {
    let mut engine = engine(4);
    for handle in 0..queued {
        engine.step(Input::Lookup(lookup(handle as u64, 0)));
    }
    assert_eq!(engine.queued(), queued);
    let mut handle = queued as u64;
    let mut timed_out = 0;
    let calls = Bench::new(bencher).run(|| {
        let mut request = lookup(handle, 1);
        request.deadline = engine.now() + 1;
        handle += 1;
        black_box(engine.step(Input::Lookup(black_box(request))));
        black_box(engine.step(Input::Tick { elapsed_ms: 1 }));
        if let Some(Output::Failed { .. }) = engine.step(Input::Drain) {
            timed_out += 1;
        }
        timed_out
    });
    assert_eq!(timed_out, calls);
    assert_eq!(engine.lookups(), 0);
    assert_eq!(engine.queued(), queued);
}

fn main() {
    fictionet_bench_support::main();
}
