//! Codec throughput and allocation measurements.

use divan::{Bencher, black_box};
use fictionet_bench_support::Bench;
use fictionet_proto_json::{Limits, base64, decode, decode_canonical};

const LIMITS: Limits = Limits {
    input_bytes_max: 4096,
    depth_max: 8,
    object_members_max: 16,
    string_bytes_max: 256,
};
const CANONICAL: &[u8] =
    br#"{"active":true,"aud":["proxy","approver"],"exp":1.789e9,"sub":"guest"}"#;
const ALTERNATE: &[u8] =
    br#"{ "sub":"gu\u0065st", "exp":1789000000, "aud":["proxy","approver"],"active":true }"#;

fn main() {
    fictionet_bench_support::main();
}

#[divan::bench]
fn json_decode(bencher: Bencher<'_, '_>) {
    assert_eq!(decode::<16>(ALTERNATE, LIMITS).unwrap().value_count(), 7);
    Bench::new(bencher).bytes(ALTERNATE.len()).run(|| {
        decode::<16>(black_box(ALTERNATE), LIMITS)
            .unwrap()
            .value_count()
    });
}

#[divan::bench]
fn json_decode_canonical(bencher: Bencher<'_, '_>) {
    assert_eq!(
        decode_canonical::<16>(CANONICAL, LIMITS)
            .unwrap()
            .value_count(),
        7
    );
    Bench::new(bencher).bytes(CANONICAL.len()).run(|| {
        decode_canonical::<16>(black_box(CANONICAL), LIMITS)
            .unwrap()
            .value_count()
    });
}

#[divan::bench]
fn json_encode(bencher: Bencher<'_, '_>) {
    let document = decode::<16>(ALTERNATE, LIMITS).unwrap();
    let mut output = [0; 256];
    let length = document.encode(&mut output).unwrap();
    assert_eq!(&output[..length], CANONICAL);
    Bench::new(bencher)
        .bytes(CANONICAL.len())
        .run(|| document.encode(black_box(&mut output)).unwrap());
}

#[divan::bench(args = [32, 1024])]
fn base64_encode(bencher: Bencher<'_, '_>, size: usize) {
    let input = [0xf9; 1024];
    let mut output = [0; 1366];
    let length = base64::encode(&input[..size], &mut output).unwrap();
    assert_eq!(length, (size * 4).div_ceil(3));
    Bench::new(bencher)
        .case(size)
        .bytes(size)
        .run(|| base64::encode(black_box(&input[..size]), black_box(&mut output)).unwrap());
}

#[divan::bench(args = [32, 1024])]
fn base64_decode(bencher: Bencher<'_, '_>, size: usize) {
    let input = [0xf9; 1024];
    let mut encoded = [0; 1366];
    let mut output = [0; 1024];
    let length = base64::encode(&input[..size], &mut encoded).unwrap();
    let decoded = base64::decode(&encoded[..length], &mut output).unwrap();
    assert_eq!(&output[..decoded], &input[..size]);
    Bench::new(bencher)
        .case(size)
        .bytes(length)
        .run(|| base64::decode(black_box(&encoded[..length]), black_box(&mut output)).unwrap());
}
