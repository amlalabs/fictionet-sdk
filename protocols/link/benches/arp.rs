use fictionet_codec::Emit;
use fictionet_proto_link::{arp, ethernet, ndp};
use std::hint::black_box;

struct BenchReceiver {
    target: u128,
}

impl ndp::ReceiverView for BenchReceiver {
    fn role(&self) -> ndp::Role {
        ndp::Role::Host
    }
    fn valid(&self, target: u128) -> bool {
        target == self.target
    }
    fn proxied(&self, _: u128) -> bool {
        false
    }
    fn tentative(&self, _: u128) -> bool {
        false
    }
    fn first_hop(&self, _: u128) -> Option<u128> {
        None
    }
    fn configured_mtu(&self) -> Option<u32> {
        None
    }
}

fn main() {
    let case = std::env::args().nth(1);
    let case = match case.as_deref() {
        None | Some("--bench") => {
            for case in [
                "normal",
                "maximum",
                "padded",
                "encode-normal",
                "encode-maximum",
                "encode-invalid",
                "eth-typed",
                "eth-tagged",
                "eth-oversized",
                "eth-encode",
                "eth-encode-maximum",
                "eth-encode-invalid",
                "nd-decode-normal",
                "nd-decode-maximum",
                "nd-decode-zero",
                "nd-decode-truncated",
                "nd-encode-normal",
                "nd-encode-maximum",
                "nd-encode-zero",
                "nd-encode-truncated",
            ] {
                let status = std::process::Command::new(
                    std::env::current_exe().expect("benchmark executable"),
                )
                .arg(case)
                .status()
                .expect("CPU timer");
                assert!(status.success());
            }
            return;
        }
        Some(case) => case,
    };
    let before = cpu_ticks();
    run_case(case);
    let after = cpu_ticks();
    println!(
        "CPU ticks: user {} system {}",
        after.0 - before.0,
        after.1 - before.1
    );
}

fn cpu_ticks() -> (u64, u64) {
    let stat = std::fs::read_to_string("/proc/self/stat").expect("process CPU accounting");
    let fields: Vec<_> = stat
        .rsplit_once(')')
        .expect("process name")
        .1
        .split_whitespace()
        .collect();
    (
        fields[11].parse().expect("user ticks"),
        fields[12].parse().expect("system ticks"),
    )
}

fn run_case(case: &str) {
    if case.starts_with("nd-") {
        neighbor_discovery(case);
        return;
    }
    if case.starts_with("eth-") {
        ethernet(&case);
        return;
    }
    if case.starts_with("encode-") {
        encode(&case);
        return;
    }
    let mut bytes = vec![0; 60];
    bytes[..8].copy_from_slice(&[0, 1, 8, 0, 6, 4, 0, 1]);
    match case {
        "normal" => {}
        "empty" => bytes.clear(),
        "short" => bytes.truncate(7),
        "truncated" => {
            bytes[4] = 255;
            bytes[5] = 255;
        }
        "maximum" => {
            bytes.resize(1028, 0);
            bytes[4] = 255;
            bytes[5] = 255;
        }
        "padded" => bytes.resize(16 * 1024 * 1024, 255),
        _ => panic!("unknown input"),
    }
    let iterations = 10_000_000;
    for _ in 0..iterations {
        let _ = black_box(arp::decode(black_box(&bytes)));
    }
    println!("{case}: {iterations} decodes, {} input bytes", bytes.len());
}

fn neighbor_discovery(case: &str) {
    use fictionet_codec::Parse;
    use fictionet_codec::parse::Borrowed;
    use fictionet_core::{Piece, SM, Source, Time};

    let envelope = ndp::Envelope {
        source: 0xfe80_0000_0000_0000_0000_0000_0000_0001,
        destination: ndp::ALL_NODES,
        hop_limit: ndp::HOP_LIMIT,
        extension_length: 0,
        security_overhead: 0,
        checksum_destination: None,
    };
    let header = ndp::Header::NeighborSolicitation {
        target: envelope.source,
    };
    let long = case.ends_with("maximum") || case.ends_with("truncated");
    let mut options = vec![1, 1, 2, 1, 2, 3, 4, 5];
    if long {
        options.clear();
        for _ in 0..32 {
            options.extend([255, 255]);
            options.resize(options.len() + 2038, 0);
        }
    }
    let mut bytes = vec![0; 24 + options.len()];
    let mut emitter = ndp::PutMessage::new(envelope, header, &options).expect("valid message");
    assert_eq!(emitter.emit(&mut bytes), (bytes.len(), true));
    if case.ends_with("zero") {
        options[1] = 0;
        bytes[25] = 0;
    }
    if case.ends_with("truncated") {
        options.pop();
        bytes.pop();
    }
    let iterations = if long { 10_000 } else { 1_000_000 };
    for _ in 0..iterations {
        if case.starts_with("nd-encode") {
            if let Ok(mut emitter) = ndp::PutMessage::new(envelope, header, black_box(&options)) {
                black_box(emitter.emit(black_box(&mut bytes)));
            }
        } else {
            let mut parser = ndp::Message::receiving(
                envelope,
                BenchReceiver {
                    target: envelope.source,
                },
            )
            .expect("hop limit");
            let mut piece = Piece::new(Borrowed(black_box(&bytes)));
            loop {
                parser.step(Time(0), &mut piece);
                if let Some(out) = parser.next() {
                    if black_box(out).is_err() {
                        break;
                    }
                }
                if piece.is_empty() {
                    let _ = black_box(parser.end());
                    break;
                }
            }
        }
    }
    println!(
        "{case}: {iterations} operations, {} ICMPv6 bytes",
        bytes.len()
    );
}

fn ethernet(case: &str) {
    let mut bytes = vec![0; 60];
    bytes[6] = 1;
    bytes[12..14].copy_from_slice(&0x800u16.to_be_bytes());
    match case {
        "eth-typed" => {}
        "eth-llc" => bytes[12..14].copy_from_slice(&28u16.to_be_bytes()),
        "eth-tagged" => bytes[12..18].copy_from_slice(&[0x81, 0, 0xff, 0xfe, 8, 0]),
        "eth-empty" => bytes.clear(),
        "eth-undefined" => bytes[12..14].copy_from_slice(&1501u16.to_be_bytes()),
        "eth-mismatch" => bytes[12..14].copy_from_slice(&1500u16.to_be_bytes()),
        "eth-reserved" => bytes[12..18].copy_from_slice(&[0x81, 0, 0xff, 0xff, 8, 0]),
        "eth-maximum" => bytes.resize(1996, 17),
        "eth-oversized" => bytes.resize(16 * 1024 * 1024, 17),
        "eth-encode" | "eth-encode-tagged" | "eth-encode-maximum" | "eth-encode-invalid" => {
            let data = [17; 1982];
            let mut request = ethernet::Request {
                destination: [255; 6],
                source: [2; 6],
                tag: None,
                body: ethernet::Client::Typed(0x800),
                data: &data[..28],
            };
            if case == "eth-encode-tagged" {
                request.tag = Some(0xfffe);
            }
            if case == "eth-encode-maximum" {
                request.data = &data;
            }
            if case == "eth-encode-invalid" {
                request.source[0] = 1;
            }
            let mut out = [0; 1996];
            for _ in 0..10_000_000 {
                if let Some(mut emitter) = ethernet::encode(black_box(&request)) {
                    black_box(emitter.emit(black_box(&mut out)));
                }
            }
            println!(
                "{case}: 10000000 encodes, {} client bytes",
                request.data.len()
            );
            return;
        }
        _ => panic!("unknown input"),
    }
    for _ in 0..10_000_000 {
        let _ = black_box(ethernet::decode(black_box(&bytes)));
    }
    println!("{case}: 10000000 decodes, {} input bytes", bytes.len());
}

fn encode(case: &str) {
    let hardware = [17; 255];
    let protocol = [23; 256];
    let (hardware_len, protocol_len) = match case {
        "encode-normal" => (6, 4),
        "encode-maximum" => (255, 255),
        "encode-invalid" => (255, 256),
        _ => panic!("unknown input"),
    };
    let request = arp::Request {
        hardware: 1,
        protocol: 0x0800,
        operation: 3,
        sender_hardware: &hardware[..hardware_len],
        sender_protocol: &protocol[..protocol_len],
        target_hardware: &hardware[..hardware_len],
        target_protocol: &protocol[..protocol_len],
    };
    let mut bytes = [0; 1028];
    let iterations = 10_000_000;
    for _ in 0..iterations {
        if let Some(mut emitter) = arp::encode(black_box(&request)) {
            black_box(emitter.emit(black_box(&mut bytes)));
        }
    }
    println!(
        "{case}: {iterations} encodes, {} client bytes",
        8 + 2 * hardware_len + 2 * protocol_len
    );
}
