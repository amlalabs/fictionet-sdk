//! Huffman decoding, encoding and length against the hpack and httlib-huffman
//! crates, on short fields, long strings, the longest codes, every octet and
//! rejected input. One call decodes, encodes or measures one string.

use divan::Bencher;
use fictionet_bench_support::Bench;
use fictionet_codec::Emit;
use fictionet_codec::parse::Bytewise;
use fictionet_codec::{SM, Source};
use fictionet_core::{Piece, Time};
use fictionet_proto_huffman::huffman;
use std::hint::black_box;

fn main() {
    fictionet_bench_support::main();
}

/// `chunk` octets per input piece through the state machine, symbols taken
/// with `next`.
fn decode_steps(bytes: &[u8], chunk: usize, out: &mut [u8]) -> Result<usize, huffman::Error> {
    let mut decoder = huffman::Decode::new();
    let mut used = 0;
    for part in bytes.chunks(chunk.max(1)) {
        let mut input = Piece::new(part);
        while !input.as_ref().is_empty() {
            decoder.step(Time(0), &mut input);
            while let Some(symbol) = decoder.next() {
                out[used] = symbol?;
                used += 1;
            }
        }
    }
    decoder.end()?;
    Ok(used)
}

/// One octet at a time through `byte`.
fn decode_bytes(bytes: &[u8], out: &mut [u8]) -> Result<usize, huffman::Error> {
    let mut decoder = huffman::Decode::new();
    let mut used = 0;
    for &byte in bytes {
        decoder.byte(byte);
        while let Some(symbol) = decoder.next() {
            out[used] = symbol?;
            used += 1;
        }
    }
    decoder.end()?;
    Ok(used)
}

/// `Encode::new(plain)` emitted with `chunk` octets of room per call.
fn encode(plain: &[u8], chunk: usize, out: &mut [u8]) -> usize {
    let mut encoder = huffman::Encode::new(plain);
    let mut used = 0;
    loop {
        let end = (used + chunk).min(out.len());
        let (n, done) = encoder.emit(&mut out[used..end]);
        used += n;
        if done {
            return used;
        }
        assert!(n != 0, "encoder stalled with room");
    }
}

const VALID: [&str; 7] = [
    "empty",
    "tiny",
    "RFC authority",
    "browser field",
    "long cookie",
    "long codes",
    "all octets",
];

const INVALID: [&str; 3] = ["EOS", "excess padding", "zero padding"];

/// A valid string and its code, checked against both reference crates and
/// every way this crate decodes and encodes it.
struct Valid {
    plain: Vec<u8>,
    wire: Vec<u8>,
    decoded: Vec<u8>,
    encoded: Vec<u8>,
}

impl Valid {
    fn new(name: &str) -> Self {
        let plain = match name {
            "empty" => b"".to_vec(),
            "tiny" => b"GET".to_vec(),
            "RFC authority" => b"www.example.com".to_vec(),
            "browser field" => {
                b"text/html,application/xhtml+xml,application/xml;q=0.9,image/avif,*/*;q=0.8"
                    .to_vec()
            }
            "long cookie" => vec![b'a'; 65_536],
            "long codes" => vec![10; 16_384],
            "all octets" => (0..=255).cycle().take(4096).collect(),
            _ => panic!("no string {name}"),
        };
        let mut wire = Vec::new();
        httlib_huffman::encode(&plain, &mut wire).expect("reference encoding");
        let mut hpack = hpack::huffman::HuffmanDecoder::new();
        assert_eq!(hpack.decode(&wire).expect("hpack decoding"), plain);
        let mut decoded = vec![0; plain.len() + 2];
        let mut encoded = vec![0; wire.len() + 4];
        assert_eq!(huffman::encoded_len(&plain), wire.len());
        let n = decode_bytes(&wire, &mut decoded).expect("decoding");
        assert_eq!(&decoded[..n], plain);
        for chunk in [1, wire.len().max(1)] {
            let n = decode_steps(&wire, chunk, &mut decoded).expect("decoding");
            assert_eq!(&decoded[..n], plain);
            let n = encode(&plain, chunk, &mut encoded);
            assert_eq!(&encoded[..n], wire);
        }
        Valid {
            plain,
            wire,
            decoded,
            encoded,
        }
    }
}

/// Runs `call` and checks every answer is `expected`. A macro, so that the
/// closure, which names the row in the instruction table, is the benchmark
/// function's own.
macro_rules! checked {
    ($bench:expr, $expected:expr, $call:expr) => {{
        let expected = $expected;
        let mut wrong = 0u64;
        $bench.run(|| {
            if $call != expected {
                wrong += 1;
            }
        });
        assert_eq!(wrong, 0, "every call gave the same answer");
    }};
}

/// The state machine with the whole code in one piece.
#[divan::bench(args = VALID)]
fn decode_step_whole(bencher: Bencher, name: &str) {
    let Valid {
        plain,
        wire,
        mut decoded,
        ..
    } = Valid::new(name);
    let bench = Bench::new(bencher)
        .steady_state()
        .case(name)
        .bytes(wire.len());
    checked!(bench, Ok(plain.len()), {
        decode_steps(black_box(&wire), wire.len().max(1), black_box(&mut decoded))
    });
}

/// The state machine with the code one octet a piece.
#[divan::bench(args = VALID)]
fn decode_step_octets(bencher: Bencher, name: &str) {
    let Valid {
        plain,
        wire,
        mut decoded,
        ..
    } = Valid::new(name);
    let bench = Bench::new(bencher)
        .steady_state()
        .case(name)
        .bytes(wire.len());
    checked!(bench, Ok(plain.len()), {
        decode_steps(black_box(&wire), 1, black_box(&mut decoded))
    });
}

/// `byte`, one octet at a time.
#[divan::bench(args = VALID)]
fn decode_byte(bencher: Bencher, name: &str) {
    let Valid {
        plain,
        wire,
        mut decoded,
        ..
    } = Valid::new(name);
    let bench = Bench::new(bencher)
        .steady_state()
        .case(name)
        .bytes(wire.len());
    checked!(bench, Ok(plain.len()), {
        decode_bytes(black_box(&wire), black_box(&mut decoded))
    });
}

#[divan::bench(args = VALID)]
fn hpack_decode(bencher: Bencher, name: &str) {
    let Valid { plain, wire, .. } = Valid::new(name);
    let mut hpack = hpack::huffman::HuffmanDecoder::new();
    let bench = Bench::new(bencher).case(name).bytes(wire.len());
    checked!(bench, true, {
        hpack
            .decode(black_box(&wire))
            .is_ok_and(|out| out.len() == plain.len())
    });
}

#[divan::bench(args = VALID)]
fn httlib_decode(bencher: Bencher, name: &str) {
    let Valid { plain, wire, .. } = Valid::new(name);
    let mut reference = Vec::with_capacity(plain.len().max(wire.len()) + 1);
    let bench = Bench::new(bencher).case(name).bytes(wire.len());
    checked!(bench, true, {
        reference.clear();
        let result = httlib_huffman::decode(
            black_box(&wire),
            &mut reference,
            httlib_huffman::DecoderSpeed::FiveBits,
        );
        result.is_ok() && black_box(&reference).len() == plain.len()
    });
}

/// Emitted into room for the whole code.
#[divan::bench(args = VALID)]
fn encode_whole(bencher: Bencher, name: &str) {
    let Valid {
        plain,
        wire,
        mut encoded,
        ..
    } = Valid::new(name);
    let room = encoded.len();
    let bench = Bench::new(bencher)
        .steady_state()
        .case(name)
        .bytes(plain.len());
    checked!(bench, wire.len(), {
        encode(black_box(&plain), room, black_box(&mut encoded))
    });
}

/// Emitted into one octet of room at a time.
#[divan::bench(args = VALID)]
fn encode_octets(bencher: Bencher, name: &str) {
    let Valid {
        plain,
        wire,
        mut encoded,
        ..
    } = Valid::new(name);
    let bench = Bench::new(bencher)
        .steady_state()
        .case(name)
        .bytes(plain.len());
    checked!(bench, wire.len(), {
        encode(black_box(&plain), 1, black_box(&mut encoded))
    });
}

#[divan::bench(args = VALID)]
fn httlib_encode(bencher: Bencher, name: &str) {
    let Valid { plain, wire, .. } = Valid::new(name);
    let mut reference = Vec::with_capacity(plain.len().max(wire.len()) + 1);
    let bench = Bench::new(bencher).case(name).bytes(plain.len());
    checked!(bench, true, {
        reference.clear();
        let result = httlib_huffman::encode(black_box(&plain), &mut reference);
        result.is_ok() && black_box(&reference).len() == wire.len()
    });
}

#[divan::bench(args = VALID)]
fn encoded_length(bencher: Bencher, name: &str) {
    let Valid { plain, wire, .. } = Valid::new(name);
    let bench = Bench::new(bencher)
        .steady_state()
        .case(name)
        .bytes(plain.len());
    checked!(bench, wire.len(), huffman::encoded_len(black_box(&plain)));
}

/// An invalid code, which both decoders refuse.
fn invalid(name: &str) -> Vec<u8> {
    let wire = match name {
        "EOS" => vec![255; 4],
        "excess padding" => vec![255],
        _ => vec![0],
    };
    let mut hpack = hpack::huffman::HuffmanDecoder::new();
    let mut room = vec![0; wire.len() * 2 + 2];
    assert!(decode_bytes(&wire, &mut room).is_err());
    assert!(hpack.decode(&wire).is_err());
    wire
}

#[divan::bench(args = INVALID)]
fn reject_byte(bencher: Bencher, name: &str) {
    let wire = invalid(name);
    let mut room = vec![0; wire.len() * 2 + 2];
    let bench = Bench::new(bencher)
        .steady_state()
        .case(name)
        .bytes(wire.len());
    checked!(bench, true, {
        decode_bytes(black_box(&wire), black_box(&mut room)).is_err()
    });
}

#[divan::bench(args = INVALID)]
fn hpack_reject(bencher: Bencher, name: &str) {
    let wire = invalid(name);
    let mut hpack = hpack::huffman::HuffmanDecoder::new();
    let bench = Bench::new(bencher).case(name).bytes(wire.len());
    checked!(bench, true, hpack.decode(black_box(&wire)).is_err());
}
