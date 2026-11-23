//! Diagnostic: instructions per call of the segment codec on the segments
//! a 64-octet exchange carries.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use std::hint::black_box;

use fictionet_bench_support::Counter;
use fictionet_proto_tcp::segment::{self, Network, Outgoing, Summary, Timestamps};

fn main() {
    let counter = Counter::open().expect("perf counter");
    counter.enable();
    let read = || counter.read().instructions;
    let mut overhead = u64::MAX;
    for _ in 0..1000 {
        let a = read();
        let b = read();
        overhead = overhead.min(b - a);
    }
    let net = Network::V4 {
        source: 0x0a00_0001,
        destination: 0x0a00_0002,
    };
    let mut options = Summary::absent();
    options.timestamps = Some(Timestamps {
        value: 1234,
        echo: 5678,
    });
    let out = Outgoing {
        source_port: 10000,
        destination_port: 80,
        sequence: 1,
        acknowledgment: 2,
        flags: 0x18,
        window: 65535,
        urgent: 0,
        options,
    };
    let mut seg = vec![7u8; 96];
    let calls = 20000u64;
    let mut sums = [0u64; 4];
    for round in 0..(calls + 1000) {
        let t0 = read();
        let h = segment::header_len(&net, black_box(&out), 0, 64).unwrap();
        let t1 = read();
        let mut sum = segment::begin(&net, black_box(&out), &[], &mut seg[..h], 64).unwrap();
        let _ = sum.copy(black_box(&[7u8; 64]), &mut [0u8; 64]);
        segment::seal(&mut seg[..h], &sum);
        let t2 = read();
        let d = segment::decode(&net, black_box(&seg));
        let t3 = read();
        let d2 = segment::decode(&net, black_box(&seg[..32]));
        let t4 = read();
        black_box((d.is_ok(), d2.is_ok()));
        if round >= 1000 {
            sums[0] += t1 - t0 - overhead;
            sums[1] += t2 - t1 - overhead;
            sums[2] += t3 - t2 - overhead;
            sums[3] += t4 - t3 - overhead;
        }
    }
    for (name, s) in [
        "header_len",
        "begin+copy64+seal",
        "decode 96",
        "decode 32 (bad sum)",
    ]
    .iter()
    .zip(sums)
    {
        println!("{name:<22}{:>8.1}", s as f64 / calls as f64);
    }
}
