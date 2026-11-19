//! The header parser's slice read reaches the state its byte path does.

use fictionet_codec::Parse;
use fictionet_core::{Piece, SM, Source, Time};
use fictionet_proto_tcp::tcp::{Header, HeaderParser};

/// Bytes one at a time, with no run ever visible.
struct OneByOne<'a>(&'a [u8], usize);

impl Source<u8> for OneByOne<'_> {
    fn next(&mut self) -> Option<u8> {
        let byte = self.0.get(self.1).copied();
        self.1 += 1;
        byte
    }
}

fn outcome<I: Source<u8>>(inputs: &mut I) -> (String, String) {
    let mut parser: HeaderParser = Header::parser();
    let _ = parser.step(Time(0), inputs);
    let out = format!("{:?}", parser.next());
    let ended = format!("{:?}", parser.end());
    (format!("{parser:?}"), format!("{out} {ended}"))
}

#[test]
#[allow(
    clippy::cast_possible_truncation,
    reason = "random bytes and lengths are taken from the low bits"
)]
fn slice_read_matches_bytes() {
    let mut seed = 0x9e37_79b9_7f4a_7c15u64;
    let mut random = move || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };
    let mut valid = 0;
    for _ in 0..200_000 {
        let len = (random() % 72) as usize;
        let mut bytes: Vec<u8> = (0..len).map(|_| random() as u8).collect();
        // Mostly plausible headers: a Data Offset of five to fifteen words
        // and options of NOPs, an MSS, or random bytes.
        if bytes.len() > 12 && random() % 4 != 0 {
            let words = 5 + (random() % 11) as u8;
            bytes[12] = (words << 4) | (bytes[12] & 15);
            let end = (usize::from(words) * 4).min(bytes.len());
            if random() % 2 == 0 {
                for b in bytes.iter_mut().take(end).skip(20) {
                    *b = 1;
                }
                if end >= 24 {
                    bytes[20..24].copy_from_slice(&[2, 4, 5, 0xb4]);
                }
            }
        }
        let whole = outcome(&mut Piece::new(&bytes[..]));
        let single = outcome(&mut OneByOne(&bytes, 0));
        assert_eq!(whole, single, "bytes {bytes:?}");
        if whole.1.starts_with("Some(Ok") {
            valid += 1;
        }
    }
    // The comparison covers headers the parser accepts, whose fixed part
    // the slice read takes, and not only refusals.
    assert!(valid > 10_000, "valid headers: {valid}");
}
