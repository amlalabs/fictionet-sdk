//! Deterministic randomness: the draws an engine makes per connection, the
//! costliest draws, and bulk bytes.

use divan::Bencher;
use fictionet_bench_support::Bench;
use fictionet_core::Stream;
use std::hint::black_box;

fn main() {
    fictionet_bench_support::main();
}

/// One call is one connection: an engine forks one stream per connection
/// and draws a 64-bit word, a 32-byte random and a port.
#[divan::bench]
fn normal(bencher: Bencher<'_, '_>) {
    let mut engine = Stream::new([7; 32]);
    let mut random = [0; 32];
    let mut ports = 0u64;
    let mut changed = 0u64;
    let mut last = [0u8; 32];
    let calls = Bench::new(bencher).steady_state().run(|| {
        let mut connection = engine.fork();
        black_box(connection.random_u64());
        connection.fill(&mut random);
        if black_box(&random) != &last {
            changed += 1;
        }
        last = random;
        let port = black_box(connection.random_below(black_box(64512)));
        if port < 64512 {
            ports += 1;
        }
    });
    assert_eq!(ports, calls, "every port is below the bound");
    assert_eq!(changed, calls, "every connection draws new bytes");
}

/// The costly inputs. One call: a draw with a bound just above 2^63, which
/// rejects almost half of all words, then a fork taken from the previous
/// child, so fork paths grow without end.
#[divan::bench]
fn hostile(bencher: Bencher<'_, '_>) {
    let mut stream = Stream::new([9; 32]);
    let bound = (1 << 63) + 1;
    let mut below = 0u64;
    let calls = Bench::new(bencher).steady_state().run(|| {
        if black_box(stream.random_below(black_box(bound))) < bound {
            below += 1;
        }
        stream = stream.fork();
    });
    assert_eq!(below, calls, "every draw is below the bound");
}

/// Bulk bytes, 4096 a call.
#[divan::bench]
fn bulk(bencher: Bencher<'_, '_>) {
    let mut stream = Stream::new([5; 32]);
    let mut out = [0; 4096];
    let mut last = [0u8; 8];
    let mut changed = 0u64;
    let calls = Bench::new(bencher).steady_state().bytes(out.len()).run(|| {
        stream.fill(&mut out);
        let head: [u8; 8] = black_box(&out)[..8].try_into().unwrap();
        if head != last {
            changed += 1;
        }
        last = head;
    });
    assert_eq!(changed, calls, "every call draws new bytes");
}
