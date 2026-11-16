use fictionet_codec::Emit;
use fictionet_proto_link::{arp, ethernet};
use std::hint::black_box;

fn main() {
    let case = std::env::args().nth(1).unwrap_or_else(|| "normal".into());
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
    match case.as_str() {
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
