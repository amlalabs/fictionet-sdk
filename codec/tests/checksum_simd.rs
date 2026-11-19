//! Compares the shared-vector checksum with the bytewise checksum.

use fictionet_codec::{
    checksum::{Internet, internet_simd},
    parse::Bytewise,
};

fn bytewise(input: &[u8]) -> u16 {
    let mut state = Internet::new();
    for &byte in input {
        state.byte(byte);
    }
    state.value()
}

#[test]
fn vector_and_batch_boundaries() {
    let batch = 65_536;
    let mut data = vec![u8::MAX; batch * 2 + 18];
    for fill in [0, u8::MAX, 151] {
        for (i, byte) in data.iter_mut().enumerate() {
            *byte = if fill == 151 {
                (i.wrapping_mul(151) ^ (i >> 8)).to_le_bytes()[0]
            } else {
                fill
            };
        }
        for start in [0, 1] {
            let input = &data[start..];
            for size in (0..=65)
                .chain(batch - 17..=batch + 17)
                .chain([batch * 2 + 1])
            {
                assert_eq!(internet_simd(&input[..size]), bytewise(&input[..size]));
            }
        }
    }
}

#[test]
fn rfc_1071_example() {
    let input = [0, 1, 0xf2, 3, 0xf4, 0xf5, 0xf6, 0xf7];
    assert_eq!(internet_simd(&input), 0x220d);
    let twice = [input, input].concat();
    assert_eq!(internet_simd(&twice), 0x441a);
}
