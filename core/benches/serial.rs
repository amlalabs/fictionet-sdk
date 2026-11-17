use fictionet_core::serial;
use std::hint::black_box;

fn run(hostile: bool) {
    let cases = if hostile {
        [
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
        ]
    } else {
        [
            (1234, 100, Some(0xa82f30ea), 2, 0x9b32),
            (4567, 500, Some(1000), 1, 240),
            (7890, 1400, Some(64000), 2, 65000),
            (8192, 10, None, 1, 0),
        ]
    };
    for i in 0..20_000_000 {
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
    }
}

fn main() {
    match std::env::args().nth(1).as_deref() {
        Some("normal") => run(false),
        Some("hostile") => run(true),
        _ => {
            run(false);
            run(true);
        }
    }
}
