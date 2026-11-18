//! Codec throughput and allocation measurements.

use std::borrow::Cow;

use ::base64::{Engine, engine::general_purpose::URL_SAFE_NO_PAD};
use divan::{Bencher, black_box};
use fictionet_bench_support::Bench;
use fictionet_proto_json::{Document, Error, Limits, base64, decode, decode_canonical};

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

fn json_fixture(size: usize) -> Cow<'static, [u8]> {
    match size {
        70 => Cow::Borrowed(CANONICAL),
        82 => Cow::Borrowed(ALTERNATE),
        1024 => {
            let mut bytes = Vec::with_capacity(size);
            bytes.push(b'[');
            for _ in 0..14 {
                bytes.extend_from_slice(CANONICAL);
                bytes.push(b',');
            }
            bytes.extend_from_slice(br#""approval metadata follows."]"#);
            assert_eq!(bytes.len(), size);
            Cow::Owned(bytes)
        }
        _ => unreachable!(),
    }
}

fn main() {
    fictionet_bench_support::main();
}

fn bench_json_decode<const CAPACITY: usize>(
    bencher: Bencher<'_, '_>,
    bytes: &[u8],
    decoder: impl Fn(&[u8], Limits) -> Result<Document<'_, CAPACITY>, Error>,
) {
    let count = if bytes.len() == 1024 { 100 } else { 7 };
    assert_eq!(decoder(bytes, LIMITS).unwrap().value_count(), count);
    Bench::new(bencher)
        .case(bytes.len())
        .bytes(bytes.len())
        .run(|| {
            let document = decoder(black_box(bytes), LIMITS).unwrap();
            black_box(&document);
            document.value_count()
        });
}

#[divan::bench(args = [70, 82, 1024])]
fn json_decode(bencher: Bencher<'_, '_>, size: usize) {
    let bytes = json_fixture(size);
    if size == 1024 {
        bench_json_decode(bencher, &bytes, decode::<100>);
    } else {
        bench_json_decode(bencher, &bytes, decode::<16>);
    }
}

#[divan::bench(args = [70, 1024])]
fn json_decode_canonical(bencher: Bencher<'_, '_>, size: usize) {
    let bytes = json_fixture(size);
    if size == 1024 {
        bench_json_decode(bencher, &bytes, decode_canonical::<100>);
    } else {
        bench_json_decode(bencher, &bytes, decode_canonical::<16>);
    }
}

#[divan::bench(args = [70, 82, 1024])]
fn serde_json_decode(bencher: Bencher<'_, '_>, size: usize) {
    let bytes = json_fixture(size);
    let value = serde_json::from_slice::<serde_json::Value>(&bytes).unwrap();
    if size == 1024 {
        assert_eq!(value.as_array().unwrap().len(), 15);
    } else {
        assert_eq!(value["sub"], "guest");
    }
    Bench::new(bencher)
        .case(size)
        .bytes(size)
        .run(|| serde_json::from_slice::<serde_json::Value>(black_box(bytes.as_ref())).unwrap());
}

#[divan::bench(args = [70, 82, 1024])]
fn simd_json_decode(bencher: Bencher<'_, '_>, size: usize) {
    use simd_json::prelude::*;

    let bytes = json_fixture(size);
    let mut buffers = simd_json::Buffers::new(size);
    let mut initial = bytes.to_vec();
    let value = simd_json::to_borrowed_value_with_buffers(&mut initial, &mut buffers).unwrap();
    if size == 1024 {
        assert_eq!(value.as_array().unwrap().len(), 15);
    } else {
        assert_eq!(value.get("sub").unwrap().as_str(), Some("guest"));
    }
    // Parsing may rewrite escapes in place. Give it fresh input each time.
    Bench::new(bencher).case(size).bytes(size).run_with(
        || bytes.to_vec(),
        |mut input| {
            let value =
                simd_json::to_borrowed_value_with_buffers(&mut input, &mut buffers).unwrap();
            drop(black_box(value));
        },
    );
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

fn base64_fixture(size: usize) -> Cow<'static, [u8]> {
    if size == 32 {
        Cow::Borrowed(&[0xf9; 32])
    } else {
        json_fixture(size)
    }
}

fn bench_base64_encode(
    bencher: Bencher<'_, '_>,
    size: usize,
    encode: impl Fn(&[u8], &mut [u8]) -> usize,
) {
    let input = base64_fixture(size);
    let expected = URL_SAFE_NO_PAD.encode(&input);
    let mut output = [0; 1366];
    let length = encode(&input, &mut output);
    assert_eq!(&output[..length], expected.as_bytes());
    Bench::new(bencher)
        .case(size)
        .bytes(size)
        .run(|| encode(black_box(&input), black_box(&mut output)));
}

fn bench_base64_decode(
    bencher: Bencher<'_, '_>,
    size: usize,
    decode: impl Fn(&[u8], &mut [u8]) -> usize,
) {
    let input = base64_fixture(size);
    let encoded = URL_SAFE_NO_PAD.encode(&input);
    let mut output = [0; 1024];
    let decoded = decode(encoded.as_bytes(), &mut output[..size]);
    assert_eq!(&output[..decoded], input.as_ref());
    Bench::new(bencher).case(size).bytes(encoded.len()).run(|| {
        decode(
            black_box(encoded.as_bytes()),
            black_box(&mut output[..size]),
        )
    });
}

#[divan::bench(args = [32, 70, 82, 1024])]
fn base64_encode(bencher: Bencher<'_, '_>, size: usize) {
    bench_base64_encode(bencher, size, |input, output| {
        base64::encode(input, output).unwrap()
    });
}

#[divan::bench(args = [32, 70, 82, 1024])]
fn base64_encode_reference(bencher: Bencher<'_, '_>, size: usize) {
    bench_base64_encode(bencher, size, |input, output| {
        URL_SAFE_NO_PAD.encode_slice(input, output).unwrap()
    });
}

#[divan::bench(args = [32, 70, 82, 1024])]
fn base64_decode(bencher: Bencher<'_, '_>, size: usize) {
    bench_base64_decode(bencher, size, |input, output| {
        base64::decode(input, output).unwrap()
    });
}

#[divan::bench(args = [32, 70, 82, 1024])]
fn base64_decode_reference(bencher: Bencher<'_, '_>, size: usize) {
    bench_base64_decode(bencher, size, |input, output| {
        URL_SAFE_NO_PAD.decode_slice(input, output).unwrap()
    });
}
