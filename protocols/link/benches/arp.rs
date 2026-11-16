use fictionet_codec::Emit;
use fictionet_proto_link::arp;
use std::hint::black_box;

fn main() {
    let case = std::env::args().nth(1).unwrap_or_else(|| "normal".into());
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
