use fictionet_core::Stream;
use std::hint::black_box;

/// Per-connection draws: an engine forks one stream per connection and
/// draws an ISN-sized word, a 64-bit word, a 32-byte random and a port.
fn normal(rounds: u32) {
    let mut engine = Stream::new([7; 32]);
    let mut random = [0; 32];
    for _ in 0..rounds {
        let mut connection = engine.fork();
        black_box(connection.random_u64());
        connection.fill(&mut random);
        black_box(&random);
        black_box(connection.random_below(black_box(64512)));
    }
}

/// The costly inputs: a bound just above 2^63 rejects almost half of all
/// words, and each fork is taken from the previous child, so fork paths
/// grow without end.
fn hostile(rounds: u32) {
    let mut stream = Stream::new([9; 32]);
    for _ in 0..rounds {
        black_box(stream.random_below(black_box((1 << 63) + 1)));
        stream = stream.fork();
    }
}

/// Bulk bytes, 4096 at a time.
fn bulk(rounds: u32) {
    let mut stream = Stream::new([5; 32]);
    let mut out = [0; 4096];
    for _ in 0..rounds {
        stream.fill(&mut out);
        black_box(&out);
    }
}

fn main() {
    let mode = std::env::args().nth(1).unwrap_or_default();
    match mode.as_str() {
        "" | "--bench" | "normal" => normal(1_000_000),
        "hostile" => hostile(1_000_000),
        "bulk" => bulk(100_000),
        _ => panic!("choose normal, hostile, or bulk"),
    }
}
