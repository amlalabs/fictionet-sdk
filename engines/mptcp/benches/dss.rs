use std::hint::black_box;
use std::time::Instant;

use fictionet_codec::parse::Span;
use fictionet_engine_mptcp::dss::{Declaration, check_mapping, checksum, resolve};
use fictionet_engine_mptcp::ingress::ignore_segment;
use fictionet_proto_mptcp::mptcp::{Mapping, Sequence};
use fictionet_proto_tcp::tcp::TcpOption;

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
        "all"
            | "driver"
            | "resolve"
            | "checksum"
            | "mapping"
            | "infinite"
            | "compatible"
            | "ingress-ack"
            | "ingress-syn"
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
    if matches!(workload.as_str(), "all" | "mapping") {
        let mapping = Mapping {
            data_sequence_number: Sequence::Short(3),
            subflow_sequence_number: 1,
            data_level_length: 1461,
            checksum: Some(checksum(idsn + 19, 1, 1461, &payload)),
        };
        measure("DSS mapped DATA_FIN over 1460 octets", iterations, |_| {
            let (idsn, reference, mapping, payload) = black_box((idsn, 15, &mapping, &payload));
            black_box(check_mapping(idsn, reference, mapping, payload, true));
        });
    }
    if matches!(workload.as_str(), "all" | "infinite") {
        let mapping = Mapping {
            data_sequence_number: Sequence::Long(idsn + 1),
            subflow_sequence_number: 1,
            data_level_length: 0,
            checksum: Some(0),
        };
        measure(
            "DSS infinite mapping with negotiated checksum",
            iterations,
            |_| {
                let (idsn, reference, mapping) = black_box((idsn, 15, &mapping));
                black_box(check_mapping(idsn, reference, mapping, &[], true));
            },
        );
    }
    if matches!(workload.as_str(), "all" | "compatible") {
        let declared: [Declaration; 32] = std::array::from_fn(|index| {
            let ssn = 1 + 1460 * index as u128;
            Declaration {
                dsn: 8192 + ssn,
                ssn,
                path: 0,
                data_level_length: 1460,
                checksum: None,
                data_fin: false,
                wide: true,
            }
        });
        let arrivals: [Declaration; 32] = std::array::from_fn(|index| {
            let base = declared[index];
            Declaration {
                ssn: base.ssn + 730,
                dsn: base.dsn + 730 + (index % 16 == 15) as u128,
                ..base
            }
        });
        measure(
            "DSS compare overlapping declarations",
            iterations,
            |index| {
                let row = (index as usize) % declared.len();
                let (left, right) = black_box((&declared[row], &arrivals[row]));
                black_box(left.compatible(right));
            },
        );
    }
    let options = [
        TcpOption::MaximumSegmentSize(1460),
        TcpOption::Nop,
        TcpOption::Nop,
        TcpOption::Other {
            kind: 30,
            data: Span { start: 8, end: 10 },
        },
        TcpOption::Other {
            kind: 30,
            data: Span { start: 12, end: 14 },
        },
        TcpOption::End,
    ];
    let mut wire = [[2, 4, 5, 180, 1, 1, 30, 4, 1, 1, 30, 4, 1, 0x41, 0, 0]; 2];
    wire[0][12] = 0;
    if matches!(workload.as_str(), "all" | "ingress-ack") {
        measure("TCP ingress prefilter, ACK", iterations, |index| {
            let (syn, options, body) = black_box((false, &options[..], &wire[index as usize % 2]));
            black_box(ignore_segment(syn, options, body));
        });
    }
    if matches!(workload.as_str(), "all" | "ingress-syn") {
        measure("TCP ingress prefilter, mixed SYN", iterations, |index| {
            let (syn, options, body) = black_box((true, &options[..], &wire[index as usize % 2]));
            black_box(ignore_segment(syn, options, body));
        });
    }
    println!("wire sequence: {} bytes", size_of::<Sequence>());
    println!("wire mapping: {} bytes", size_of::<Mapping>());
    println!("DSS declaration: {} bytes", size_of::<Declaration>());
    println!("TCP option descriptor: {} bytes", size_of::<TcpOption>());
}
