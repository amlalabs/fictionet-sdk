//! The IPv4 header parser's slice read reaches the state its byte path
//! does.

use fictionet_codec::Parse;
use fictionet_codec::checksum::internet;
use fictionet_codec::{SM, Source};
use fictionet_core::{Piece, Time};
use fictionet_proto_ip::ip::ReadIpv4;

/// Bytes one at a time, with no run ever visible.
struct OneByOne<'a>(&'a [u8], usize);

impl Source<u8> for OneByOne<'_> {
    fn next(&mut self) -> Option<u8> {
        let byte = self.0.get(self.1).copied();
        self.1 += 1;
        byte
    }
}

fn outcome<I: Source<u8>>(inputs: &mut I) -> String {
    let mut parser = ReadIpv4::new();
    let _ = parser.step(Time(0), inputs);
    let out = parser.next();
    let ended = parser.end();
    format!("{out:?} {ended:?} {:?}", parser.next())
}

#[test]
#[allow(
    clippy::cast_possible_truncation,
    reason = "random bytes and lengths are taken from the low bits"
)]
fn slice_read_matches_bytes() {
    let mut seed = 0x2545_f491_4f6c_dd1du64;
    let mut random = move || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };
    let mut valid = 0;
    for _ in 0..200_000 {
        let len = (random() % 84) as usize;
        let mut bytes: Vec<u8> = (0..len).map(|_| random() as u8).collect();
        // Mostly plausible headers: version 4, a header length of five to
        // fifteen words, NOP options, the reserved flag mostly clear and a
        // correct checksum mostly.
        if bytes.len() >= 20 && random() % 4 != 0 {
            let words = if random() % 2 == 0 {
                5
            } else {
                5 + (random() % 11) as u8
            };
            bytes[0] = 0x40 | words;
            if random() % 4 != 0 {
                bytes[6] &= 0x7f;
            }
            let header = usize::from(words) * 4;
            let total = u16::try_from(bytes.len()).unwrap();
            bytes[2..4].copy_from_slice(&total.to_be_bytes());
            for b in bytes.iter_mut().take(header).skip(20) {
                *b = 1;
            }
            if header <= bytes.len() && random() % 4 != 0 {
                bytes[10] = 0;
                bytes[11] = 0;
                let sum = internet(&bytes[..header]);
                bytes[10..12].copy_from_slice(&sum.to_be_bytes());
            }
        }
        let whole = outcome(&mut Piece::new(&bytes[..]));
        let single = outcome(&mut OneByOne(&bytes, 0));
        assert_eq!(whole, single, "bytes {bytes:?}");
        if whole.starts_with("Some(Ok") {
            valid += 1;
        }
    }
    assert!(valid > 10_000, "valid headers: {valid}");
}
