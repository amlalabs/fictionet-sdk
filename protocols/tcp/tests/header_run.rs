//! The header parser's and the option list's slice reads reach the state
//! their byte paths do.

use fictionet_codec::Parse;
use fictionet_codec::{SM, Source};
use fictionet_core::{Piece, Time};
use fictionet_proto_tcp::tcp::{Header, HeaderParser, Options};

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

/// A random option list of the forms senders use, some of them broken: End
/// and its padding, NOPs, MSS, Window Scale, Timestamps, SACK-Permitted,
/// SACK blocks, unknown kinds, and lengths cut, wrong or past the end.
#[allow(
    clippy::cast_possible_truncation,
    reason = "random bytes and lengths are taken from the low bits"
)]
fn option_list(random: &mut impl FnMut() -> u64, room: usize) -> Vec<u8> {
    let mut area = Vec::new();
    while area.len() < room {
        let pick = random() % 12;
        let mut option: Vec<u8> = match pick {
            0 => vec![0],
            1 | 2 => vec![1],
            3 => vec![2, 4, random() as u8, random() as u8],
            4 => vec![3, 3, random() as u8],
            5 | 6 => {
                let mut ts = vec![8, 10];
                ts.extend((0..8).map(|_| random() as u8));
                ts
            }
            7 => vec![4, 2],
            8 => {
                let blocks = 1 + (random() % 4) as usize;
                let mut sack = vec![5, (2 + 8 * blocks) as u8];
                sack.extend((0..8 * blocks).map(|_| random() as u8));
                sack
            }
            9 => {
                let length = (random() % 14) as usize;
                let mut other = vec![30 + (random() % 200) as u8, length as u8];
                other.extend((0..length.saturating_sub(2)).map(|_| random() as u8));
                other
            }
            10 => vec![[2, 3, 8][(random() % 3) as usize], (random() % 42) as u8],
            _ => (0..=random() % 4).map(|_| random() as u8).collect(),
        };
        if random().is_multiple_of(16) {
            option.truncate((random() as usize) % (option.len() + 1));
        }
        area.extend(option);
        if pick == 0 && random().is_multiple_of(2) {
            // End, then zero padding to the end, or a stray byte.
            while area.len() < room {
                area.push(if random().is_multiple_of(8) {
                    random() as u8
                } else {
                    0
                });
            }
        }
    }
    area.truncate(room);
    area
}

/// What the option list gives for `inputs`: every event, its state, and
/// how `end` ends it.
fn list_outcome<I: Source<u8>>(inputs: &mut I) -> String {
    let mut list = Options::new();
    let mut events = Vec::new();
    for _ in 0..64 {
        let _ = list.step(Time(0), inputs);
        match list.next() {
            Some(event) => events.push(format!("{event:?}")),
            None => break,
        }
    }
    let ended = list.end();
    while let Some(event) = list.next() {
        events.push(format!("{event:?}"));
    }
    format!("{events:?} {list:?} {ended:?}")
}

#[test]
#[allow(
    clippy::cast_possible_truncation,
    reason = "random bytes and lengths are taken from the low bits"
)]
fn whole_options_match_bytes() {
    let mut seed = 0x2545_f491_4f6c_dd1du64;
    let mut random = move || {
        seed ^= seed << 13;
        seed ^= seed >> 7;
        seed ^= seed << 17;
        seed
    };
    let mut valid = 0;
    for _ in 0..100_000 {
        let words = 5 + (random() % 11) as u8;
        let length = usize::from(words) * 4;
        let mut bytes: Vec<u8> = (0..20).map(|_| random() as u8).collect();
        bytes[12] = (words << 4) | (bytes[12] & 15);
        let room = (length - 20) + (random() % 4) as usize;
        bytes.extend(option_list(&mut random, room));
        bytes.extend((0..random() % 8).map(|_| random() as u8));
        if random().is_multiple_of(8) {
            bytes.truncate((random() as usize) % (bytes.len() + 1));
        }
        let whole = outcome(&mut Piece::new(&bytes[..]));
        let single = outcome(&mut OneByOne(&bytes, 0));
        assert_eq!(whole, single, "header {bytes:?}");
        if whole.1.starts_with("Some(Ok") {
            valid += 1;
        }
        let area = bytes.get(20..).unwrap_or_default();
        assert_eq!(
            list_outcome(&mut Piece::new(area)),
            list_outcome(&mut OneByOne(area, 0)),
            "list {area:?}"
        );
    }
    // Headers the parser accepts, with options, and not only refusals.
    assert!(valid > 10_000, "valid headers: {valid}");
}
