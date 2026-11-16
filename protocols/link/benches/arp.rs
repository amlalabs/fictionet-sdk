use fictionet_proto_link::arp;
use std::hint::black_box;

fn main() {
    let case = std::env::args().nth(1).unwrap_or_else(|| "normal".into());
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
