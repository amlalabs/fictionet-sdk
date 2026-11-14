//! `zlib@openssh.com` (OpenSSH's PROTOCOL section 1.4): once user
//! authentication succeeds, each direction's payloads are one zlib stream
//! (RFC 1950, RFC 1951), deflated at level 6 with a partial flush after
//! each packet and inflated with a sync flush, as OpenSSH's
//! `compress_buffer` and `uncompress_buffer` do. Each new key begins a
//! new stream.
//!
//! An inflated payload is held to the transport's payload limit
//! ([`super::Limits`]), so a small packet cannot become a larger
//! allocation than that.

use miniz_oxide::deflate::core::{CompressorOxide, create_comp_flags_from_zip_params};
use miniz_oxide::deflate::stream::deflate;
use miniz_oxide::inflate::stream::{InflateState, inflate};
use miniz_oxide::{DataFormat, MZError, MZFlush, MZStatus};

use super::super::{Error, MAX_PAYLOAD};
use super::TransportError;

/// OpenSSH's compression level.
const LEVEL: i32 = 6;
/// zlib's window, the largest: 2^15 bytes, with the zlib header.
const WINDOW_BITS: i32 = 15;
/// The most bytes deflating a payload of at most [`MAX_PAYLOAD`] bytes
/// adds: zlib's `deflateBound` for it (stored blocks' headers and the
/// stream's header), and a partial flush's empty block.
pub(super) const MAX_GROWTH: usize = 64;

/// The most bytes deflating a payload of `len` bytes adds. A longer
/// payload than [`MAX_PAYLOAD`] is deflated a [`MAX_PAYLOAD`] at a time,
/// each ended by a partial flush ([`Deflater::compress`]), so each piece
/// adds at most [`MAX_GROWTH`].
pub(super) fn growth(len: usize) -> usize {
    MAX_GROWTH * len.div_ceil(MAX_PAYLOAD).max(1)
}
/// Bytes inflated or deflated at a time, as OpenSSH's 4096-byte buffer.
const CHUNK: usize = 4096;
/// What a deflater holds besides itself, at most: `miniz_oxide`'s
/// buffers (the 64 KiB code buffer, the dictionary with its two 64 KiB
/// hash chains, the output buffer and the Huffman tables), and the
/// payload being compressed. The measured total
/// (tests/it/heap_measure.rs) is under this.
pub(super) const DEFLATER_HEAP: usize = 336 * 1024 + MAX_PAYLOAD;
/// What an inflater holds: its state, boxed.
pub(super) const INFLATER_HEAP: usize = std::mem::size_of::<InflateState>();

/// One direction's outgoing stream.
pub(super) struct Deflater {
    compressor: Box<CompressorOxide>,
    /// The payload, before it is compressed into the packet.
    pub(super) payload: Vec<u8>,
}

impl Deflater {
    pub(super) fn new() -> Self {
        let flags = create_comp_flags_from_zip_params(LEVEL, WINDOW_BITS, 0);
        Self {
            compressor: Box::new(CompressorOxide::new(flags)),
            payload: Vec::with_capacity(MAX_PAYLOAD),
        }
    }

    /// Deflates the payload onto the end of `out`, which has room for it
    /// and [`growth`] more, a [`MAX_PAYLOAD`] at a time, each piece ending
    /// with a partial flush. A partial flush only ends a block, so the
    /// peer inflates the packet as one. Running out of that room fails.
    pub(super) fn compress(&mut self, out: &mut Vec<u8>) -> Result<(), TransportError> {
        for piece in self.payload.chunks(MAX_PAYLOAD) {
            compress_piece(&mut self.compressor, piece, out)?;
        }
        Ok(())
    }
}

/// Deflates `input` onto the end of `out` within the room already there,
/// ending with a partial flush.
fn compress_piece(
    compressor: &mut CompressorOxide,
    mut input: &[u8],
    out: &mut Vec<u8>,
) -> Result<(), TransportError> {
    loop {
        // Within the room already there: `out` is never reallocated.
        let at = out.len();
        let room = (out.capacity() - at).min(CHUNK);
        if room == 0 {
            return Err(Error::Unwritable.into());
        }
        out.resize(at + room, 0);
        let result = deflate(compressor, input, &mut out[at..], MZFlush::Partial);
        out.truncate(at + result.bytes_written);
        input = &input[result.bytes_consumed..];
        match result.status {
            Ok(_) if result.bytes_written < room && input.is_empty() => return Ok(()),
            Ok(_) => {}
            Err(MZError::Buf) if input.is_empty() => return Ok(()),
            Err(_) => return Err(Error::Unwritable.into()),
        }
    }
}

/// One direction's incoming stream.
pub(super) struct Inflater {
    state: Box<InflateState>,
}

impl Inflater {
    pub(super) fn new() -> Self {
        Self {
            state: InflateState::new_boxed(DataFormat::Zlib),
        }
    }

    /// The payload `compressed` inflates to, refusing one past `most`
    /// bytes or a stream that is not zlib.
    pub(super) fn decompress(
        &mut self,
        compressed: &[u8],
        most: usize,
    ) -> Result<Vec<u8>, TransportError> {
        let mut out = Vec::new();
        let mut input = compressed;
        let mut chunk = [0u8; CHUNK];
        loop {
            let result = inflate(&mut self.state, input, &mut chunk, MZFlush::Sync);
            input = &input[result.bytes_consumed..];
            if out.len() + result.bytes_written > most {
                return Err(Error::PayloadTooLong(
                    (out.len() + result.bytes_written).min(u32::MAX as usize) as u32,
                )
                .into());
            }
            out.extend_from_slice(&chunk[..result.bytes_written]);
            match result.status {
                Ok(MZStatus::Ok) if input.is_empty() && result.bytes_written < CHUNK => {
                    return Ok(out);
                }
                Ok(MZStatus::Ok) => {}
                // The stream's end, or no progress with nothing left: the
                // packet's data is all inflated.
                Ok(MZStatus::StreamEnd) | Err(MZError::Buf) if input.is_empty() => return Ok(out),
                _ => return Err(TransportError::Crypto),
            }
        }
    }
}

/// Whether a direction compresses, and its stream once it does.
pub(super) enum Zlib {
    /// No compression was negotiated.
    Off,
    /// `zlib@openssh.com` was negotiated; it starts once user
    /// authentication succeeds.
    Delayed,
    /// Authentication succeeded; the stream begins with the next packet.
    Due,
    /// Outgoing payloads are deflated.
    Deflating(Box<Deflater>),
    /// Incoming payloads are inflated.
    Inflating(Box<Inflater>),
}

impl Zlib {
    /// What the stream holds on the heap.
    pub(super) fn held(&self) -> usize {
        match self {
            Zlib::Off | Zlib::Delayed | Zlib::Due => 0,
            Zlib::Deflating(_) => std::mem::size_of::<Deflater>() + DEFLATER_HEAP,
            Zlib::Inflating(_) => std::mem::size_of::<Inflater>() + INFLATER_HEAP,
        }
    }

    /// What the streams of both directions hold at most.
    pub(super) fn most_held() -> usize {
        std::mem::size_of::<Deflater>()
            + DEFLATER_HEAP
            + std::mem::size_of::<Inflater>()
            + INFLATER_HEAP
    }

    /// Whether the stream compresses, or will.
    pub(super) fn is_on(&self) -> bool {
        !matches!(self, Zlib::Off | Zlib::Delayed)
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Payloads deflated one after another inflate back in order, the
    /// stream carried across them; the growth bound holds for random
    /// bytes, which do not compress.
    #[test]
    fn payloads_deflate_and_inflate_in_one_stream() {
        let mut deflater = Deflater::new();
        let mut inflater = Inflater::new();
        let mut state = 0x2545f491u32;
        for round in 0..64 {
            let len = [1, 7, 100, 4096, 20000, MAX_PAYLOAD][round % 6];
            let payload: Vec<u8> = (0..len)
                .map(|i| {
                    state = state.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
                    if round % 2 == 0 {
                        (state >> 24) as u8
                    } else {
                        (i % 7) as u8
                    }
                })
                .collect();
            deflater.payload.clear();
            deflater.payload.extend_from_slice(&payload);
            let mut out = Vec::with_capacity(len + MAX_GROWTH);
            deflater.compress(&mut out).unwrap();
            assert!(
                out.len() <= len + MAX_GROWTH,
                "{len} bytes grew to {}",
                out.len()
            );
            assert_eq!(inflater.decompress(&out, MAX_PAYLOAD).unwrap(), payload);
        }
    }

    /// What `compressed` inflates to in `state`'s stream, however long.
    fn inflated(state: &mut InflateState, mut compressed: &[u8]) -> Vec<u8> {
        let mut out = Vec::new();
        let mut chunk = [0u8; CHUNK];
        loop {
            let result = inflate(state, compressed, &mut chunk, MZFlush::Sync);
            compressed = &compressed[result.bytes_consumed..];
            out.extend_from_slice(&chunk[..result.bytes_written]);
            if compressed.is_empty() && result.bytes_written < CHUNK {
                return out;
            }
            assert!(result.status.is_ok(), "{:?}", result.status);
        }
    }

    /// A payload longer than [`MAX_PAYLOAD`], as a host key proof can be,
    /// deflates within [`growth`] of its length, random or repeating, and
    /// the stream inflates back to each payload in turn, a short one after
    /// them too.
    #[test]
    fn long_payloads_deflate_within_their_bound() {
        let mut deflater = Deflater::new();
        let mut stream = InflateState::new_boxed(DataFormat::Zlib);
        let mut state = 0x9e37_79b9u32;
        for (round, len) in [MAX_PAYLOAD + 1, 2 * MAX_PAYLOAD + 7, 8 * MAX_PAYLOAD, 5]
            .into_iter()
            .enumerate()
        {
            for random in [true, false] {
                let payload: Vec<u8> = (0..len)
                    .map(|i| {
                        state = state.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
                        if random {
                            (state >> 24) as u8
                        } else {
                            (i % 7) as u8
                        }
                    })
                    .collect();
                deflater.payload.clear();
                deflater.payload.extend_from_slice(&payload);
                let mut out = Vec::with_capacity(len + growth(len));
                deflater.compress(&mut out).unwrap();
                assert!(
                    out.len() <= len + growth(len),
                    "round {round}: {len} bytes grew to {}",
                    out.len()
                );
                assert_eq!(inflated(&mut stream, &out), payload, "round {round}");
            }
        }
    }

    /// A payload that inflates past the limit is refused, however small
    /// it was compressed; bytes that are not zlib are refused.
    #[test]
    fn oversized_or_corrupt_streams_are_refused() {
        let mut deflater = Deflater::new();
        deflater.payload = vec![0; MAX_PAYLOAD];
        let mut first = Vec::with_capacity(MAX_PAYLOAD + MAX_GROWTH);
        deflater.compress(&mut first).unwrap();
        let mut second = Vec::with_capacity(1 + MAX_GROWTH);
        deflater.payload = vec![0; 1];
        deflater.compress(&mut second).unwrap();
        let mut inflater = Inflater::new();
        let mut both = first.clone();
        both.extend_from_slice(&second);
        assert!(inflater.decompress(&both, MAX_PAYLOAD).is_err());
        let mut inflater = Inflater::new();
        assert!(
            inflater
                .decompress(&[0x12, 0x34, 0x56], MAX_PAYLOAD)
                .is_err()
        );
    }
}
