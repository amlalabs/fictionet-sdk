use fictionet_core::Source;
use fictionet_engine_quic_shape::stream::{Input, Names, Openings, PeerAdmission};
use std::{env, hint::black_box, mem::size_of, time::Instant};

fn main() {
    let mut args = env::args().skip(1);
    let mode = args.next().unwrap_or_else(|| String::from("existing"));
    let iterations = args
        .next()
        .map_or(2_000_000, |value| value.parse().unwrap());
    assert!(iterations > 0);
    assert!(iterations < 1_000_000_000);

    let mut names = Names::new(1 << 40).unwrap();
    let PeerAdmission::New(populated) = names.prepare(false, 4 * 127 + 1, false) else {
        panic!("expected initial names");
    };
    assert!(names.commit(&populated));
    let names = black_box(names);

    let start = Instant::now();
    match mode.as_str() {
        "driver" => driver(iterations),
        "existing" => existing(&names, iterations),
        "open-eight" => open_eight(names, iterations),
        _ => panic!("expected driver, existing, or open-eight"),
    }
    let nanos = start.elapsed().as_secs_f64() * 1e9 / iterations as f64;
    println!("{mode} {iterations} operations, {nanos:.2} ns/op");
    println!(
        "sizes (bytes) Names {} Openings {} PeerAdmission {} Input<Arc<[u8]>> {}",
        size_of::<Names>(),
        size_of::<Openings>(),
        size_of::<PeerAdmission>(),
        size_of::<Input<std::sync::Arc<[u8]>>>(),
    );
}

fn driver(iterations: u64) {
    for i in 0..iterations {
        black_box(4 * (i % 128) + 1);
    }
}

fn existing(names: &Names, iterations: u64) {
    for i in 0..iterations {
        let id = black_box(4 * (i % 128) + 1);
        black_box(names.prepare(false, id, false));
    }
}

fn open_eight(mut names: Names, iterations: u64) {
    for i in 0..iterations {
        let last = black_box(4 * (135 + i * 8) + 1);
        let PeerAdmission::New(mut batch) = names.prepare(false, last, false) else {
            panic!("expected a batch of eight");
        };
        assert!(names.commit(&batch));
        while let Some(id) = batch.next() {
            black_box(id);
        }
    }
    black_box(names);
}
