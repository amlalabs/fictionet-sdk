use std::hint::black_box;
use std::time::Instant;

use fictionet_codec::parse::Span;
use fictionet_engine_mptcp::capability::{KeyIdentity, Scalar, key_identity};
use fictionet_engine_mptcp::dss::{
    ChecksumMode, Declaration, SegmentRange, check_mapping, checksum, resolve_checked,
    standalone_fin,
};
use fictionet_engine_mptcp::ingress::ignore_segment;
use fictionet_engine_mptcp::subflow::{Coordinates, Counters, Frame, Progress, progress, project};
use fictionet_proto_mptcp::mptcp::{Dss, Mapping, Sequence};
use fictionet_proto_tcp::segment::Fields;
use fictionet_proto_tcp::tcp::{TcpOption, flags};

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
            | "standalone-fin"
            | "mapping-fit"
            | "ingress-ack"
            | "ingress-syn"
            | "subflow-project"
            | "subflow-progress"
            | "key-identity"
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
            black_box(resolve_checked(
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
    if matches!(workload.as_str(), "all" | "standalone-fin") {
        measure("DSS standalone DATA_FIN", iterations, |index| {
            let (dsn, ack, mode) = black_box((
                idsn.wrapping_add(u64::from(index)),
                Some(Sequence::Long(u64::from(index))),
                ChecksumMode::Negotiated,
            ));
            black_box(standalone_fin(dsn, ack, mode));
        });
    }
    if matches!(workload.as_str(), "all" | "mapping-fit") {
        measure_mapping_fit(iterations);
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
    if matches!(workload.as_str(), "all" | "subflow-project") {
        measure_projection(iterations);
    }
    if matches!(workload.as_str(), "all" | "subflow-progress") {
        measure_progress(iterations);
    }
    if matches!(workload.as_str(), "all" | "key-identity") {
        measure("MP_CAPABLE token and IDSN", iterations, |index| {
            let key = u64::from(index).wrapping_mul(0x9e37_79b9_7f4a_7c15);
            black_box(key_identity::<Scalar>(black_box(key)));
        });
    }
    println!(
        "MP_CAPABLE key identity: {} bytes",
        size_of::<KeyIdentity>()
    );
    println!("wire sequence: {} bytes", size_of::<Sequence>());
    println!("wire mapping: {} bytes", size_of::<Mapping>());
    println!("wire DSS value: {} bytes", size_of::<Dss>());
    println!("DSS declaration: {} bytes", size_of::<Declaration>());
    println!("TCP payload range: {} bytes", size_of::<SegmentRange>());
    println!("TCP option descriptor: {} bytes", size_of::<TcpOption>());
    println!("TCP decoded header: {} bytes", size_of::<Fields>());
    println!("MPTCP arrival frame: {} bytes", size_of::<Frame>());
    println!(
        "MPTCP arrival coordinates: {} bytes",
        size_of::<Coordinates>()
    );
    println!("TCP progress counters: {} bytes", size_of::<Counters>());
    println!("MPTCP progress report: {} bytes", size_of::<Progress>());
}

fn measure_mapping_fit(iterations: u32) {
    let rows: [(Declaration, SegmentRange, u32); 32] = std::array::from_fn(|row| {
        let ssn = 1 + 1460 * row as u128;
        let declaration = Declaration {
            dsn: 8192 + ssn,
            ssn,
            path: 0,
            data_level_length: 1460,
            checksum: None,
            data_fin: false,
            wide: true,
        };
        let segment = SegmentRange {
            first_ssn: if row % 2 == 0 { ssn - 1 } else { ssn + 730 },
            len_bytes: if row % 16 == 15 { 0 } else { 1460 },
        };
        (declaration, segment, ssn as u32)
    });
    measure("DSS mapping fit", iterations, |index| {
        let (declaration, segment, wire_ssn) = &rows[index as usize % rows.len()];
        let (declaration, segment, wire_ssn) = black_box((declaration, *segment, *wire_ssn));
        black_box(declaration.fits_segment(segment, wire_ssn));
    });
}

fn measure_projection(iterations: u32) {
    let frame = Frame {
        irs: 0x1_ffff_f000,
        iss: 0xffff_f000,
        receive_next: 0x2_0000_0400,
        send_next: 0x1_0000_0800,
        send_scale: 7,
    };
    let arrivals: [Fields; 32] = std::array::from_fn(|row| Fields {
        source_port: 443,
        destination_port: 49152,
        sequence: 0xffff_f000u32.wrapping_add(row as u32 * 145),
        acknowledgment: 0xffff_f100u32.wrapping_add(row as u32 * 146),
        flags: if row % 16 == 15 {
            flags::ACK | flags::URG
        } else {
            flags::ACK
        },
        data_offset: 5,
        reserved: 0,
        window: 8192 + row as u16,
        checksum: 0,
        urgent: 64,
    });
    measure("TCP arrival coordinate projection", iterations, |index| {
        let (frame, header) = black_box((&frame, &arrivals[index as usize % arrivals.len()]));
        let coordinates = project(frame, header);
        black_box((
            coordinates.seq,
            coordinates.sub_ack,
            coordinates.window,
            coordinates.urgent,
        ));
    });
}

fn measure_progress(iterations: u32) {
    let counters: [Counters; 32] = std::array::from_fn(|row| Counters {
        iss: 0xffff_f000,
        send_una: 0xffff_f000 + row as u64 * 1460,
        receive_next: 0x1_ffff_f000 + row as u64 * 1440,
        send_window: 8192 + row as u64 * 128,
    });
    measure("TCP progress projection", iterations, |index| {
        let (irs, counters) =
            black_box((0x1_ffff_f000, &counters[index as usize % counters.len()]));
        let progress = progress(irs, counters);
        black_box((
            progress.acknowledged,
            progress.receive_next,
            progress.send_window,
        ));
    });
}
