//! Instructions per TCP event of a 64-octet exchange between two hosts of
//! one connection each: SEND, segment out, data in, RECEIVE, ACK out, ACK
//! in. Counted with the thread's instruction counter read between events,
//! the counter's own cost taken off.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use std::hint::black_box;

use fictionet_bench_support::Counter;
use fictionet_layer_tcp::{
    Arenas, Config, Conn, Ends, Memory, NO_RESET, Owed, RESETS, Run, Syns, Tcp, runs_for,
};
use fictionet_proto_tcp::segment::Network;

/// A host's arenas in vectors, sized once when it is made.
struct Heap;

impl Memory for Heap {
    type Buffer = Vec<u8>;
    type Runs = Vec<Run>;
    type Listeners = [fictionet_layer_tcp::Listener; fictionet_layer_tcp::LISTENERS];
    type Rows = Vec<Conn<Vec<u8>, Vec<Run>>>;
    type Owed = Vec<Owed>;
}

type Host = Tcp<Heap>;

const EVENTS: [&str; 6] = [
    "SEND (write)",
    "segment out (pull)",
    "data in (arrive)",
    "RECEIVE (consume)",
    "ACK out (pull)",
    "ACK in (arrive)",
];

/// The ISN key of a host seeded with `seed`.
fn key_of(seed: u32) -> [u8; 32] {
    let mut key = [0; 32];
    key[..4].copy_from_slice(&seed.to_le_bytes());
    key
}

fn host(seed: u32) -> Host {
    let config = Config {
        connections: 1,
        receive_bytes: 65536,
        send_bytes: 65536,
        runs: runs_for(65536),
        early_runs: fictionet_layer_tcp::EARLY_RUNS,
        resets: RESETS,
    };
    let arenas = Arenas {
        rows: vec![Conn::closed(
            vec![0; 65536],
            vec![0; 65536],
            vec![Run::EMPTY; fictionet_layer_tcp::EARLY_RUNS],
            vec![Run::EMPTY; runs_for(65536)],
        )],
        owed: vec![NO_RESET; RESETS],
    };
    Tcp::new(&config, arenas, key_of(seed)).expect("the arenas fit")
}

fn main() {
    let len: usize = std::env::var("LEN")
        .ok()
        .and_then(|v| v.parse().ok())
        .unwrap_or(64);
    let calls: u64 = 20_000;
    let counter = Counter::open().expect("perf counter");
    counter.enable();
    let read = || counter.read().instructions;
    let mut overhead = u64::MAX;
    for _ in 0..1000 {
        let a = read();
        let b = read();
        overhead = overhead.min(b - a);
    }
    let up = Network::V4 {
        source: 0x0a00_0001,
        destination: 0x0a00_0002,
    };
    let down = Network::V4 {
        source: 0x0a00_0002,
        destination: 0x0a00_0001,
    };
    let mut a = host(1000);
    let mut b = host(5000);
    b.rows[0]
        .open_passive(80, fictionet_layer_tcp::Bound::Any)
        .unwrap();
    a.connect(
        0,
        Ends {
            network: up,
            local_port: 10000,
            remote_port: 80,
        },
        1,
    )
    .unwrap();
    let mut wire = vec![0u8; 1600];
    for _ in 0..3 {
        while let Some(w) = a.pull(&mut wire, 1) {
            b.take(&up, &wire[..w.0], Syns::Taken, 1);
        }
        while let Some(w) = b.pull(&mut wire, 1) {
            a.take(&down, &wire[..w.0], Syns::Taken, 1);
        }
    }
    let data = vec![7u8; 1460];
    if std::env::var("PROFILE").is_ok() {
        let mut now = 2;
        for _ in 0..2_000_000u64 {
            now += 1;
            a.rows[0].send(black_box(&data[..len])).unwrap();
            let w = a.pull(&mut wire, now).unwrap();
            b.take(&up, black_box(&wire[..w.0]), Syns::Taken, now);
            let (x, y) = b.rows[0].readable();
            let k = x.len() + y.len();
            b.rows[0].consume(k);
            let w2 = b.pull(&mut wire, now).unwrap();
            a.take(&down, black_box(&wire[..w2.0]), Syns::Taken, now);
        }
        return;
    }
    let mut sums = [0u64; 6];
    let mut now = 2;
    for round in 0..(calls + 1000) {
        now += 1;
        let t0 = read();
        let n = a.rows[0].send(black_box(&data[..len])).unwrap();
        let t1 = read();
        let w = a.pull(&mut wire, now).unwrap();
        let t2 = read();
        b.take(&up, black_box(&wire[..w.0]), Syns::Taken, now);
        let t3 = read();
        let (x, y) = b.rows[0].readable();
        let k = x.len() + y.len();
        b.rows[0].consume(k);
        let t4 = read();
        let w2 = b.pull(&mut wire, now).unwrap();
        let t5 = read();
        a.take(&down, black_box(&wire[..w2.0]), Syns::Taken, now);
        let t6 = read();
        assert_eq!(n, len);
        assert_eq!(k, len);
        assert!(a.pull(&mut wire, now).is_none());
        assert!(b.pull(&mut wire, now).is_none());
        if round >= 1000 {
            let t = [t0, t1, t2, t3, t4, t5, t6];
            for i in 0..6 {
                sums[i] += t[i + 1] - t[i] - overhead;
            }
        }
    }
    println!(
        "== layer events, {len}-octet text, {calls} calls, counter overhead {overhead} removed"
    );
    let mut total = 0.0;
    for i in 0..6 {
        let v = sums[i] as f64 / calls as f64;
        total += v;
        println!("  {:<24}{:>8.1}", EVENTS[i], v);
    }
    println!("  {:<24}{:>8.1}", "total", total);
}
