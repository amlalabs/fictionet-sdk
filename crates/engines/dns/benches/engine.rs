//! Endpoint workloads with persistent state, allocation profiling and instruction counts.

use std::hint::black_box;

use divan::Bencher;
use fictionet_bench_support::Bench;
use rand::{RngExt, SeedableRng, rngs::StdRng};

use fictionet_core::{Address, Endpoint, Time};
use fictionet_engine_dns::{
    Answer, Application, Draw, EdnsMode, Failure, Limits, Lookup, Name, Output, Owned, Question,
    Resolver, Server,
};

const HERE: Address = Address::V4([192, 0, 2, 1]);
const SERVERS: [Server; 1] = [Server {
    remote: Endpoint {
        address: Address::V4([192, 0, 2, 53]),
        port: 53,
    },
    local: None,
}];

fn lookup(handle: u64, servers: &[Server], deadline: u64) -> Application<'_> {
    let name = Name::from_text("www.example.com.").expect("a name");
    Application::Lookup(Lookup {
        handle,
        question: Question {
            name,
            qtype: 1,
            qclass: 1,
        },
        servers,
        deadline: Time::from_millis(deadline),
        tcp_first: false,
        edns: EdnsMode::Optional,
    })
}

fn resolver() -> Resolver<Owned> {
    let limits = Limits {
        lookups: 7,
        servers: 4,
        work: 4,
        connections: 7,
    };
    Resolver::builder(limits, &[HERE])
        .build(Time::ZERO)
        .expect("a resolver")
}

/// `resolver` with a lookup in each place.
fn full() -> Resolver<Owned> {
    let mut resolver = resolver();
    for handle in 0..7 {
        let answer = resolver.take_above(lookup(handle, &SERVERS, u64::MAX));
        assert_eq!(answer, Answer::Consumed);
    }
    resolver
}

#[divan::bench]
fn reject(bencher: Bencher) {
    let mut resolver = resolver();
    let mut refused = 0;
    let calls = Bench::new(bencher).run(|| {
        let answer = resolver.take_above(black_box(lookup(0, &[], 1)));
        refused += u64::from(answer == Answer::Refused);
        refused
    });
    assert_eq!(refused, calls);
}

#[divan::bench]
fn busy(bencher: Bencher) {
    let mut resolver = full();
    let mut busy = 0;
    let calls = Bench::new(bencher).run(|| {
        let answer = resolver.take_above(black_box(lookup(7, &SERVERS, 1)));
        busy += u64::from(answer == Answer::Busy);
        busy
    });
    assert_eq!(busy, calls);
}

fn cycle(resolver: &mut Resolver<Owned>, handle: u64, id: u16) -> bool {
    let end = resolver.now().as_millis() + 100;
    black_box(resolver.take_above(black_box(lookup(handle, &SERVERS, end))));
    black_box(resolver.take_above(Application::Entropy(Draw {
        id,
        port: 41000,
        case: [0; 32],
    })));
    let sent = matches!(black_box(resolver.give()), Some(Output::Query { .. }));
    black_box(resolver.step(Time::from_millis(end)));
    let finished = matches!(
        black_box(resolver.give()),
        Some(Output::Failed {
            why: Failure::Timeout,
            ..
        })
    );
    sent && finished
}

#[divan::bench]
fn query_cycle(bencher: Bencher) {
    let mut resolver = resolver();
    assert!(cycle(&mut resolver, 0, 42));
    let mut rng = StdRng::seed_from_u64(12345);
    let ids: [u16; 1024] = std::array::from_fn(|_| rng.random());
    let mut completed = 0;
    let mut handle = 1;
    let calls = Bench::new(bencher).run(|| {
        let id = ids[handle as usize % ids.len()];
        completed += u64::from(cycle(&mut resolver, handle, id));
        handle += 1;
        completed
    });
    assert_eq!(completed, calls);
    assert!(resolver.give().is_none());
}

fn main() {
    fictionet_bench_support::main();
}
