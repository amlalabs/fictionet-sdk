//! Huffman decoding, encoding and length against the hpack and httlib-huffman
//! crates, on short fields, long strings, the longest codes, every octet and
//! rejected input. Run with fat LTO and one codegen unit:
//! `CARGO_PROFILE_BENCH_LTO=fat CARGO_PROFILE_BENCH_CODEGEN_UNITS=1 cargo bench -p fictionet-proto-huffman`.
//! Times are thread CPU nanoseconds per call, the median of three samples.

use fictionet_codec::Emit;
use fictionet_codec::parse::Bytewise;
use fictionet_core::{Piece, SM, Source, Time};
use fictionet_proto_huffman::huffman;
use std::hint::black_box;

fn cpu_ns() -> u64 {
    let time = rustix::time::clock_gettime(rustix::time::ClockId::ThreadCPUTime);
    time.tv_sec as u64 * 1_000_000_000 + time.tv_nsec as u64
}

fn measure<T>(label: &str, bytes: usize, mut call: impl FnMut() -> T) {
    let iterations = (3_000_000 / (bytes + 1)).clamp(128, 100_000);
    for _ in 0..32 {
        black_box(call());
    }
    let mut samples = [0; 3];
    for sample in &mut samples {
        let start = cpu_ns();
        for _ in 0..iterations {
            black_box(call());
        }
        *sample = cpu_ns() - start;
    }
    samples.sort_unstable();
    println!(
        "{label}: {bytes} bytes, {iterations} calls/sample, {:.2} CPU ns/call",
        samples[1] as f64 / iterations as f64,
    );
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

fn valid(name: &str, plain: &[u8]) {
    let mut wire = Vec::new();
    httlib_huffman::encode(plain, &mut wire).expect("reference encoding");
    let mut hpack = hpack::huffman::HuffmanDecoder::new();
    assert_eq!(hpack.decode(&wire).expect("hpack decoding"), plain);
    let mut decoded = vec![0; plain.len() + 2];
    let mut encoded = vec![0; wire.len() + 4];
    assert_eq!(huffman::encoded_len(plain), wire.len());
    let n = decode_bytes(&wire, &mut decoded).expect("decoding");
    assert_eq!(&decoded[..n], plain);
    for chunk in [1, wire.len().max(1)] {
        let n = decode_steps(&wire, chunk, &mut decoded).expect("decoding");
        assert_eq!(&decoded[..n], plain);
        let n = encode(plain, chunk, &mut encoded);
        assert_eq!(&encoded[..n], wire);
    }
    measure(&format!("{name} decode step, whole"), wire.len(), || {
        decode_steps(black_box(&wire), wire.len().max(1), black_box(&mut decoded))
    });
    measure(
        &format!("{name} decode step, octet pieces"),
        wire.len(),
        || decode_steps(black_box(&wire), 1, black_box(&mut decoded)),
    );
    measure(&format!("{name} decode byte"), wire.len(), || {
        decode_bytes(black_box(&wire), black_box(&mut decoded))
    });
    measure(&format!("{name} hpack decode"), wire.len(), || {
        hpack.decode(black_box(&wire))
    });
    let mut reference = Vec::with_capacity(plain.len().max(wire.len()) + 1);
    measure(&format!("{name} httlib decode"), wire.len(), || {
        reference.clear();
        let result = httlib_huffman::decode(
            black_box(&wire),
            &mut reference,
            httlib_huffman::DecoderSpeed::FiveBits,
        );
        black_box(&reference);
        result
    });
    measure(&format!("{name} encode, whole"), plain.len(), || {
        encode(black_box(plain), encoded.len(), black_box(&mut encoded))
    });
    measure(&format!("{name} encode, octet room"), plain.len(), || {
        encode(black_box(plain), 1, black_box(&mut encoded))
    });
    measure(&format!("{name} httlib encode"), plain.len(), || {
        reference.clear();
        let result = httlib_huffman::encode(black_box(plain), &mut reference);
        black_box(&reference);
        result
    });
    measure(&format!("{name} encoded length"), plain.len(), || {
        huffman::encoded_len(black_box(plain))
    });
}

fn invalid(name: &str, wire: &[u8]) {
    let mut hpack = hpack::huffman::HuffmanDecoder::new();
    let mut room = vec![0; wire.len() * 2 + 2];
    assert!(decode_bytes(wire, &mut room).is_err());
    assert!(hpack.decode(wire).is_err());
    measure(&format!("{name} reject byte"), wire.len(), || {
        decode_bytes(black_box(wire), black_box(&mut room))
    });
    measure(&format!("{name} hpack reject"), wire.len(), || {
        hpack.decode(black_box(wire))
    });
}

fn main() {
    valid("empty", b"");
    valid("tiny", b"GET");
    valid("RFC authority", b"www.example.com");
    valid(
        "browser field",
        b"text/html,application/xhtml+xml,application/xml;q=0.9,image/avif,*/*;q=0.8",
    );
    valid("long cookie", &vec![b'a'; 65_536]);
    valid("long codes", &vec![10; 16_384]);
    valid(
        "all octets",
        &(0..=255).cycle().take(4096).collect::<Vec<u8>>(),
    );
    invalid("EOS", &[255; 4]);
    invalid("excess padding", &[255]);
    invalid("zero padding", &[0]);
}
