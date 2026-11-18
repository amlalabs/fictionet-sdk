use std::hint::black_box;
use std::time::Instant;

use fictionet_engine_mptcp::dss::{checksum, resolve};
use fictionet_proto_mptcp::mptcp::Sequence;

fn measure(name: &str, iterations: u32, mut operation: impl FnMut(u32)) {
    let start = Instant::now();
    for index in 0..iterations {
        operation(index);
    }
    let nanos = start.elapsed().as_nanos() as f64 / f64::from(iterations);
    println!("{name}: {nanos:.2} ns/op");
}

fn main() {
    let mut args = std::env::args().skip(1).filter(|arg| arg != "--bench");
    let workload = args.next().unwrap_or_else(|| "all".to_owned());
    let iterations = args.next().map_or(1_000_000, |n| n.parse().unwrap());
    assert!(matches!(
        workload.as_str(),
        "all" | "driver" | "resolve" | "checksum"
    ));
    assert!(iterations > 0);
    let mut payload = [0; 1460];
    for (index, byte) in payload.iter_mut().enumerate() {
        *byte = index as u8;
    }
    let idsn = 0x9876_5432_ffff_fff0;
    if matches!(workload.as_str(), "all" | "driver") {
        measure("driver", iterations, |index| {
            black_box((idsn, u64::from(index), &payload));
        });
    }
    if matches!(workload.as_str(), "all" | "resolve") {
        measure("DSS short DSN lift", iterations, |index| {
            let (idsn, reference) = black_box((idsn, u64::from(index)));
            black_box(resolve(
                idsn,
                reference,
                Sequence::Short((idsn as u32).wrapping_add(index)),
            ));
        });
    }
    if matches!(workload.as_str(), "all" | "checksum") {
        measure("DSS checksum over 1460 octets", iterations, |index| {
            let (dsn, ssn, payload) = black_box((idsn, index, &payload));
            black_box(checksum(dsn, ssn, 1460, payload));
        });
    }
    println!("wire sequence: {} bytes", size_of::<Sequence>());
}
