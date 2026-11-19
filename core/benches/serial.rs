//! Serial-number arithmetic (TCP, DNS, QUIC packet numbers) on ordinary
//! and extreme values. One call is one set of eleven operations.

use divan::Bencher;
use fictionet_bench_support::Bench;
use fictionet_core::serial;
use std::hint::black_box;

fn main() {
    fictionet_bench_support::main();
}

type Case = (u64, u64, Option<u64>, u64, u64);

const NORMAL: [Case; 4] = [
    (1234, 100, Some(0xa82f_30ea), 2, 0x9b32),
    (4567, 500, Some(1000), 1, 240),
    (7890, 1400, Some(64000), 2, 65000),
    (8192, 10, None, 1, 0),
];

const HOSTILE: [Case; 4] = [
    (u64::MAX, u64::MAX, Some(u64::MAX), 4, u64::MAX),
    (1 << 63, 0, Some((1 << 62) - 1), 1, 0),
    (
        u32::MAX as u64,
        1 << 31,
        Some((1 << 62) - 2),
        4,
        u32::MAX as u64,
    ),
    (1 << 32, 0, None, u64::MAX, 0),
];

#[divan::bench(args = ["normal", "hostile"])]
fn run(bencher: Bencher<'_, '_>, values: &str) {
    let cases = if values == "hostile" { HOSTILE } else { NORMAL };
    // A few answers known from the RFCs, so the work is the real work.
    assert_eq!(serial::wrap_add::<32>(1234, 100), Some(1334));
    assert_eq!(
        serial::quic_decode(Some(0xa82f_30ea), 2, 0x9b32),
        Some(0xa82f_9b32),
        "RFC 9000 appendix A.3"
    );
    assert_eq!(serial::wrap_add::<32>(u64::MAX, u64::MAX), None);
    let mut i = 0usize;
    let calls = Bench::new(bencher).steady_state().case(values).run(|| {
        let (a, b, largest, octets, truncated) = black_box(cases[i & 3]);
        black_box(serial::wrap_add::<32>(a, b));
        black_box(serial::add::<32>(a, b));
        black_box(serial::distance::<32>(a, b));
        black_box(serial::compare::<32>(a, b));
        black_box(serial::signed_distance::<32>(a, b));
        black_box(serial::in_window::<32>(a, b, b));
        black_box(serial::wrap_add::<64>(a, b));
        black_box(serial::distance::<64>(a, b));
        black_box(serial::signed_distance::<64>(a, b));
        black_box(serial::quic_truncate(a, octets));
        black_box(serial::quic_decode(largest, octets, truncated));
        i += 1;
    });
    assert_eq!(calls, i as u64);
}
