//! Diagnostic: instructions and cycles per call of the segment codec, each
//! operation alone in a loop (the least of five loops), on the segments a
//! 64-octet exchange carries, and of the Internet checksum by length.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use std::hint::black_box;

use fictionet_bench_support::Counter;
use fictionet_codec::checksum::internet;
use fictionet_proto_tcp::segment::{self, Network, Outgoing, Summary, Timestamps};

fn main() {
    let counter = Counter::open().expect("perf counter");
    counter.enable();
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
    looped_rows(&counter, &net, &out);
}

#[inline(never)]
fn looped_rows(counter: &Counter, net: &Network, out: &Outgoing) {
    let net = *net;
    let out = *out;
    let mut seg = vec![7u8; 96];
    let looped = |f: &mut dyn FnMut()| {
        let mut best = (f64::MAX, f64::MAX);
        let n = 20000u64;
        for _ in 0..5 {
            let a = counter.read();
            for _ in 0..n {
                f();
            }
            let b = counter.read();
            let i = (b.instructions - a.instructions) as f64 / n as f64;
            let c = match (a.cycles, b.cycles) {
                (Some(x), Some(y)) => (y - x) as f64 / n as f64,
                _ => f64::NAN,
            };
            best = (best.0.min(i), best.1.min(c));
        }
        best
    };
    let h = segment::header_len(&net, &out, 0, 64).unwrap();
    let mut rows: Vec<(String, (f64, f64))> = Vec::new();
    rows.push((
        "header_len".into(),
        looped(&mut || {
            black_box(segment::header_len(&net, black_box(&out), 0, 64));
        }),
    ));
    rows.push((
        "begin+copy64+seal".into(),
        looped(&mut || {
            let mut sum = segment::begin(&net, black_box(&out), &[], &mut seg[..h], 64).unwrap();
            let _ = sum.copy(black_box(&[7u8; 64]), &mut [0u8; 64]);
            segment::seal(&mut seg[..h], &sum);
            black_box(&seg);
        }),
    ));
    let seg2 = seg.clone();
    let mut sum = segment::begin(&net, &out, &[], &mut seg[..h], 64).unwrap();
    let _ = sum.copy(&[7u8; 64], &mut [0u8; 64]);
    segment::seal(&mut seg[..h], &sum);
    rows.push((
        "decode 96".into(),
        looped(&mut || {
            black_box(segment::decode(&net, black_box(&seg2[..])).is_ok());
        }),
    ));
    rows.push((
        "decode 32 (bad sum)".into(),
        looped(&mut || {
            black_box(segment::decode(&net, black_box(&seg2[..32])).is_ok());
        }),
    ));
    let data: Vec<u8> = (0..1500u32).map(|i| (i * 7 + 3) as u8).collect();
    for len in [
        12usize, 20, 32, 40, 64, 71, 72, 96, 120, 127, 128, 200, 256, 576, 1500,
    ] {
        rows.push((
            format!("internet {len}"),
            looped(&mut || {
                black_box(internet(black_box(&data[..len])));
            }),
        ));
    }
    let mut to = vec![0u8; 1500];
    for len in [64usize, 100, 536, 1460] {
        rows.push((
            format!("copy {len}"),
            looped(&mut || {
                let mut sum = fictionet_codec::checksum::Internet::new();
                black_box(sum.copy(black_box(&data[..len]), &mut to[..len]));
                black_box(sum.value());
            }),
        ));
    }
    println!("{:<22}{:>8}{:>8}", "looped", "instr", "cycles");
    for (name, (i, c)) in rows {
        println!("{name:<22}{i:>8.1}{c:>8.1}");
    }
}
