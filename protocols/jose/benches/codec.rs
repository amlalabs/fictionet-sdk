//! Compact JWS throughput with fixed caller-owned buffers.

use divan::{Bencher, black_box};
use fictionet_bench_support::Bench;
use fictionet_proto_jose::{JsonBase64, decode_jws, encode_jws};

const HEADER: &[u8] = br#"{"alg":"Ed25519","typ":"aa-agent+jwt"}"#;
const CLAIMS: &[u8] = br#"{"iss":"issuer","aud":"proxy","exp":1800000000,"sub":"guest"}"#;

fn main() {
    fictionet_bench_support::main();
}

#[divan::bench]
fn compact_decode(bencher: Bencher<'_, '_>) {
    let mut wire = [0; 512];
    let n = encode_jws::<JsonBase64>(HEADER, CLAIMS, &[7; 64], &mut wire).unwrap();
    let wire = &wire[..n];
    let mut header = [0; 128];
    let mut claims = [0; 256];
    let result = decode_jws::<JsonBase64>(wire, &mut header, &mut claims).unwrap();
    assert_eq!(&header[..result.header_bytes], HEADER);
    assert_eq!(&claims[..result.payload_bytes], CLAIMS);
    Bench::new(bencher)
        .bytes(wire.len())
        .run(|| decode_jws::<JsonBase64>(black_box(wire), &mut header, &mut claims).unwrap());
}

#[divan::bench]
fn compact_encode(bencher: Bencher<'_, '_>) {
    let mut wire = [0; 512];
    let n = encode_jws::<JsonBase64>(HEADER, CLAIMS, &[7; 64], &mut wire).unwrap();
    assert_eq!(wire[n - 87], b'.');
    Bench::new(bencher).bytes(n).run(|| {
        encode_jws::<JsonBase64>(black_box(HEADER), black_box(CLAIMS), &[7; 64], &mut wire).unwrap()
    });
}
