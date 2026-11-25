//! The canonical Huffman code of RFC 7541 Appendix B.
//!
//! The decoder walks the code tree four bits at a time. Each of its 256 states
//! is an internal node of the tree: the bits of an incomplete code. A row of
//! `DECODE` says, for one state and one nibble, the state reached and the
//! symbol completed, or that the bits completed EOS. A nibble completes at most
//! one symbol, since every code has at least five bits, and leaves at most
//! three bits after it. So a nibble completed a symbol exactly when the state
//! it reaches has at most three bits: states 0 to 14. The runs of zero to seven
//! one bits, the incomplete codes that are valid padding (Section 5.2), are
//! states 0 to 3 and 15 to 18.

use core::fmt;

use fictionet_codec::Emit;
use fictionet_codec::emit::PutBytes;
use fictionet_codec::{SM, Source};
use fictionet_core::Time;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// The data holds the EOS symbol.
    Code,
    /// The padding is longer than seven bits.
    PaddingTooLong,
    /// The padding is at most seven bits but not the most significant bits
    /// of the EOS code (not all ones).
    PaddingNotEos,
}

/// What stops [`decode_into`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// The octets are not a Huffman-coded string.
    Coding(Error),
    /// A symbol came when the room given for the string was full.
    Room,
}

/// The row of a nibble that completed EOS.
const FAIL: u16 = 0xffff;

/// The row for `state` and the nibble `nibble` (below 16): the next state in
/// bits 0 to 7 and the completed symbol, if any, in bits 8 to 15; or `FAIL`.
#[cfg_attr(not(feature = "small"), inline(always))]
fn row(state: u8, nibble: u8) -> u16 {
    let word = DECODE[(state as usize) << 2 | (nibble >> 2) as usize];
    (word >> ((nibble & 3) << 4)) as u16
}

/// 1 when a row (not `FAIL`) completed a symbol: its state is below 15.
#[cfg_attr(not(feature = "small"), inline(always))]
fn emits(row: u16) -> usize {
    1 - (((row & 255) as usize + 241) >> 8)
}

/// Whether a state's bits are valid padding: zero to seven one bits.
fn padded(state: u8) -> bool {
    if state < 4 {
        return true;
    }
    if state < 15 {
        return false;
    }
    state < 19
}

/// The padding a state's bits make at the end of the data (RFC 7541 section
/// 5.2): valid, longer than seven bits (the states from 75 on), or at most
/// seven bits that are not all ones.
fn padding(state: u8) -> Result<(), Error> {
    if padded(state) {
        return Ok(());
    }
    if state < 75 {
        return Err(Error::PaddingNotEos);
    }
    Err(Error::PaddingTooLong)
}

#[cfg_attr(not(feature = "small"), inline(always))]
fn short_len(plain: &[u8]) -> usize {
    let mut bits = 0usize;
    let mut i = 0usize;
    while i < plain.len() {
        bits += LENGTHS[plain[i] as usize] as usize;
        i += 1;
    }
    (bits + 7) >> 3
}

fn long_len(plain: &[u8]) -> usize {
    let mut bits = 0u128;
    let mut i = 0usize;
    while i < plain.len() {
        bits += LENGTHS[plain[i] as usize] as u128;
        i += 1;
    }
    let octets = (bits + 7) >> 3;
    if octets > usize::MAX as u128 {
        usize::MAX
    } else {
        octets as usize
    }
}

/// The encoded octet count, saturated only when that count exceeds `usize`.
#[cfg_attr(not(feature = "small"), inline(always))]
pub fn encoded_len(plain: &[u8]) -> usize {
    if plain.is_empty() {
        return 0;
    }
    // At most thirty bits per symbol, with room for rounding to octets.
    if plain.len() <= usize::MAX / 32 {
        return short_len(plain);
    }
    long_len(plain)
}

/// Transforms coded octets into symbols, holding those of one octet until
/// they are taken.
#[derive(Clone, Copy, Debug)]
pub struct Decode {
    state: u8,
    first: u8,
    second: u8,
    count: u8,
    error: bool,
    failed: bool,
    ended: bool,
}

impl Decode {
    pub const fn new() -> Self {
        Self {
            state: 0,
            first: 0,
            second: 0,
            count: 0,
            error: false,
            failed: false,
            ended: false,
        }
    }

    /// Ends the coded string: `Code` after EOS, `PaddingTooLong` or
    /// `PaddingNotEos` for padding that is not at most seven one bits.
    /// Symbols not yet taken stay for [`Source::next`].
    pub fn end(&mut self) -> Result<(), Error> {
        if self.failed {
            return Err(Error::Code);
        }
        match padding(self.state) {
            Ok(()) => {}
            Err(error) => return Err(error),
        }
        self.ended = true;
        Ok(())
    }

    pub fn reset(&mut self) {
        *self = Self::new();
    }
}

impl Default for Decode {
    fn default() -> Self {
        Self::new()
    }
}

impl fictionet_codec::parse::Bytewise for Decode {
    fn full(&self) -> bool {
        if self.count != 0 {
            return true;
        }
        if self.error {
            return true;
        }
        self.failed | self.ended
    }

    fn byte(&mut self, byte: u8) {
        if self.full() {
            return;
        }
        let high = row(self.state, byte >> 4);
        if high == FAIL {
            self.error = true;
            self.failed = true;
            return;
        }
        let first = emits(high) as u8;
        self.first = (high >> 8) as u8;
        let low = row(high as u8, byte & 15);
        if low == FAIL {
            self.count = first;
            self.error = true;
            self.failed = true;
            return;
        }
        if first == 0 {
            self.first = (low >> 8) as u8;
        } else {
            self.second = (low >> 8) as u8;
        }
        self.count = first + emits(low) as u8;
        self.state = low as u8;
    }
}

impl SM<u8> for Decode {
    fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        fictionet_codec::parse::pull(self, now, inputs)
    }
}

impl Source<Result<u8, Error>> for Decode {
    fn next(&mut self) -> Option<Result<u8, Error>> {
        if self.count != 0 {
            let symbol = self.first;
            self.first = self.second;
            self.count -= 1;
            return Some(Ok(symbol));
        }
        if self.error {
            self.error = false;
            return Some(Err(Error::Code));
        }
        None
    }
}

/// Decodes the Huffman-coded octets `coded` into the front of `to` and gives
/// the count of symbols written: what [`Decode`] gives on the octets one at a
/// time, then its end, without holding symbols between octets. The machine's
/// errors are `Coding` (EOS in the octets, or padding of more than seven bits
/// or of bits that are not ones: RFC 7541 section 5.2); `Room` when a symbol
/// comes and `to` is full. A string of `n` octets decodes to at most
/// `n * 8 / 5` symbols, since every code has at least five bits.
pub fn decode_into(coded: &[u8], to: &mut [u8]) -> Result<usize, Refusal> {
    let mut state = 0u8;
    let mut put = 0usize;
    let mut at = 0usize;
    while at < coded.len() {
        let octet = coded[at];
        let middle = match put_nibble(state, octet >> 4, to, &mut put) {
            Ok(reached) => reached,
            Err(refusal) => return Err(refusal),
        };
        state = match put_nibble(middle, octet & 15, to, &mut put) {
            Ok(reached) => reached,
            Err(refusal) => return Err(refusal),
        };
        at += 1;
    }
    match padding(state) {
        Ok(()) => Ok(put),
        Err(error) => Err(Refusal::Coding(error)),
    }
}

/// The count of symbols the Huffman-coded octets `coded` decode to, with the
/// table steps of [`decode_into`] and nothing written: what [`Decode`] counts
/// on the octets, then its end. `Code` when the octets hold EOS,
/// `PaddingTooLong` when they end in more than seven bits, `PaddingNotEos`
/// when they end in bits that are not ones (RFC 7541 section 5.2).
pub fn decoded_len(coded: &[u8]) -> Result<usize, Error> {
    let mut state = 0u8;
    let mut count = 0usize;
    let mut at = 0usize;
    while at < coded.len() {
        let octet = coded[at];
        let high = row(state, octet >> 4);
        if high == FAIL {
            return Err(Error::Code);
        }
        let low = row(high as u8, octet & 15);
        if low == FAIL {
            return Err(Error::Code);
        }
        count += emits(high) + emits(low);
        state = low as u8;
        at += 1;
    }
    match padding(state) {
        Ok(()) => Ok(count),
        Err(error) => Err(error),
    }
}

/// One nibble of [`decode_into`] from `state`, with `put` symbols written:
/// the state reached, `put` counting the symbol it completed, if any.
#[cfg_attr(not(feature = "small"), inline(always))]
fn put_nibble(state: u8, nibble: u8, to: &mut [u8], put: &mut usize) -> Result<u8, Refusal> {
    let reached = row(state, nibble);
    if reached == FAIL {
        return Err(Refusal::Coding(Error::Code));
    }
    if emits(reached) != 0 {
        if *put >= to.len() {
            return Err(Refusal::Room);
        }
        to[*put] = (reached >> 8) as u8;
        *put += 1;
    }
    Ok(reached as u8)
}

#[derive(Clone, Copy, Debug)]
pub struct Encode<'a> {
    rest: &'a [u8],
    pending: u64,
    bits: u32,
}

impl<'a> Encode<'a> {
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub const fn new(plain: &'a [u8]) -> Self {
        Self {
            rest: plain,
            pending: 0,
            bits: 0,
        }
    }
}

impl Encode<'_> {
    /// Emits complete words, keeping fewer than thirty-two bits pending.
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn words(&mut self, out: &mut [u8]) -> usize {
        if out.len() < 4 {
            return 0;
        }
        if self.rest.len() < 8 {
            return 0;
        }
        let mut written = 0;
        let mut rest = self.rest;
        let mut pending = self.pending;
        let mut bits = self.bits;
        while !rest.is_empty() {
            if out.len() - written < 4 {
                break;
            }
            let byte = rest[0] as usize;
            let length = LENGTHS[byte] as u32;
            pending = pending << length | CODES[byte] as u64;
            bits += length;
            rest = &rest[1..];
            if bits >= 32 {
                bits -= 32;
                let word = (pending >> bits) as u32;
                out[written] = (word >> 24) as u8;
                out[written + 1] = (word >> 16) as u8;
                out[written + 2] = (word >> 8) as u8;
                out[written + 3] = word as u8;
                written += 4;
            }
        }
        self.rest = rest;
        self.pending = pending;
        self.bits = bits;
        written
    }

    #[cfg_attr(not(feature = "small"), inline(always))]
    fn fill(&mut self) {
        while self.bits < 8 {
            if self.rest.is_empty() {
                break;
            }
            let byte = self.rest[0] as usize;
            let length = LENGTHS[byte] as u32;
            self.pending = self.pending << length | CODES[byte] as u64;
            self.bits += length;
            self.rest = &self.rest[1..];
        }
    }

    #[cfg_attr(not(feature = "small"), inline(always))]
    fn octets(&mut self, out: &mut [u8], start: usize) -> (usize, bool) {
        let mut written = start;
        while written < out.len() {
            self.fill();
            if self.bits == 0 {
                break;
            }
            if self.bits >= 8 {
                self.bits -= 8;
                out[written] = (self.pending >> self.bits) as u8;
            } else {
                out[written] = (self.pending << (8 - self.bits)) as u8 | (255u8 >> self.bits);
                self.bits = 0;
            }
            written += 1;
        }
        (written, self.rest.is_empty() & (self.bits == 0))
    }
}
impl Emit for Encode<'_> {
    #[cfg_attr(not(feature = "small"), inline(always))]
    fn emit(&mut self, out: &mut [u8]) -> (usize, bool) {
        if self.rest.is_empty() & (self.bits == 0) {
            return (0, true);
        }
        let written = self.words(out);
        self.octets(out, written)
    }
}

#[derive(Clone, Copy)]
pub enum Body<'a> {
    Plain(PutBytes<'a>),
    Huffman(Encode<'a>),
}

impl fmt::Debug for Body<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fn debug_body(body: Body<'_>, f: &mut fmt::Formatter<'_>) -> fmt::Result {
            match body {
                Body::Plain(part) => {
                    f.write_str("Plain(")?;
                    fmt::Debug::fmt(&part, f)?;
                    f.write_str(")")
                }
                Body::Huffman(part) => {
                    f.write_str("Huffman(")?;
                    fmt::Debug::fmt(&part, f)?;
                    f.write_str(")")
                }
            }
        }

        debug_body(*self, f)
    }
}

impl Emit for Body<'_> {
    fn emit(&mut self, out: &mut [u8]) -> (usize, bool) {
        match self {
            Self::Plain(p) => p.emit(out),
            Self::Huffman(p) => p.emit(out),
        }
    }
}

const LENGTHS: [u8; 257] = [
    13, 23, 28, 28, 28, 28, 28, 28, 28, 24, 30, 28, 28, 30, 28, 28, 28, 28, 28, 28, 28, 28, 30, 28,
    28, 28, 28, 28, 28, 28, 28, 28, 6, 10, 10, 12, 13, 6, 8, 11, 10, 10, 8, 11, 8, 6, 6, 6, 5, 5,
    5, 6, 6, 6, 6, 6, 6, 6, 7, 8, 15, 6, 12, 10, 13, 6, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7, 7,
    7, 7, 7, 7, 7, 7, 7, 7, 8, 7, 8, 13, 19, 13, 14, 6, 15, 5, 6, 5, 6, 5, 6, 6, 6, 5, 7, 7, 6, 6,
    6, 5, 6, 7, 6, 5, 5, 6, 7, 7, 7, 7, 7, 15, 11, 14, 13, 28, 20, 22, 20, 20, 22, 22, 22, 23, 22,
    23, 23, 23, 23, 23, 24, 23, 24, 24, 22, 23, 24, 23, 23, 23, 23, 21, 22, 23, 22, 23, 23, 24, 22,
    21, 20, 22, 22, 23, 23, 21, 23, 22, 22, 24, 21, 22, 23, 23, 21, 21, 22, 21, 23, 22, 23, 23, 20,
    22, 22, 22, 23, 22, 22, 23, 26, 26, 20, 19, 22, 23, 22, 25, 26, 26, 26, 27, 27, 26, 24, 25, 19,
    21, 26, 27, 27, 26, 27, 24, 21, 21, 26, 26, 28, 27, 27, 27, 20, 24, 20, 21, 22, 21, 21, 23, 22,
    22, 25, 25, 24, 24, 26, 23, 26, 27, 26, 26, 27, 27, 27, 27, 27, 28, 27, 27, 27, 27, 27, 26, 30,
];

/// Appendix B codewords, indexed by octet.
const CODES: [u32; 256] = [
    0x00001ff8, 0x007fffd8, 0x0fffffe2, 0x0fffffe3, 0x0fffffe4, 0x0fffffe5, 0x0fffffe6, 0x0fffffe7,
    0x0fffffe8, 0x00ffffea, 0x3ffffffc, 0x0fffffe9, 0x0fffffea, 0x3ffffffd, 0x0fffffeb, 0x0fffffec,
    0x0fffffed, 0x0fffffee, 0x0fffffef, 0x0ffffff0, 0x0ffffff1, 0x0ffffff2, 0x3ffffffe, 0x0ffffff3,
    0x0ffffff4, 0x0ffffff5, 0x0ffffff6, 0x0ffffff7, 0x0ffffff8, 0x0ffffff9, 0x0ffffffa, 0x0ffffffb,
    0x00000014, 0x000003f8, 0x000003f9, 0x00000ffa, 0x00001ff9, 0x00000015, 0x000000f8, 0x000007fa,
    0x000003fa, 0x000003fb, 0x000000f9, 0x000007fb, 0x000000fa, 0x00000016, 0x00000017, 0x00000018,
    0x00000000, 0x00000001, 0x00000002, 0x00000019, 0x0000001a, 0x0000001b, 0x0000001c, 0x0000001d,
    0x0000001e, 0x0000001f, 0x0000005c, 0x000000fb, 0x00007ffc, 0x00000020, 0x00000ffb, 0x000003fc,
    0x00001ffa, 0x00000021, 0x0000005d, 0x0000005e, 0x0000005f, 0x00000060, 0x00000061, 0x00000062,
    0x00000063, 0x00000064, 0x00000065, 0x00000066, 0x00000067, 0x00000068, 0x00000069, 0x0000006a,
    0x0000006b, 0x0000006c, 0x0000006d, 0x0000006e, 0x0000006f, 0x00000070, 0x00000071, 0x00000072,
    0x000000fc, 0x00000073, 0x000000fd, 0x00001ffb, 0x0007fff0, 0x00001ffc, 0x00003ffc, 0x00000022,
    0x00007ffd, 0x00000003, 0x00000023, 0x00000004, 0x00000024, 0x00000005, 0x00000025, 0x00000026,
    0x00000027, 0x00000006, 0x00000074, 0x00000075, 0x00000028, 0x00000029, 0x0000002a, 0x00000007,
    0x0000002b, 0x00000076, 0x0000002c, 0x00000008, 0x00000009, 0x0000002d, 0x00000077, 0x00000078,
    0x00000079, 0x0000007a, 0x0000007b, 0x00007ffe, 0x000007fc, 0x00003ffd, 0x00001ffd, 0x0ffffffc,
    0x000fffe6, 0x003fffd2, 0x000fffe7, 0x000fffe8, 0x003fffd3, 0x003fffd4, 0x003fffd5, 0x007fffd9,
    0x003fffd6, 0x007fffda, 0x007fffdb, 0x007fffdc, 0x007fffdd, 0x007fffde, 0x00ffffeb, 0x007fffdf,
    0x00ffffec, 0x00ffffed, 0x003fffd7, 0x007fffe0, 0x00ffffee, 0x007fffe1, 0x007fffe2, 0x007fffe3,
    0x007fffe4, 0x001fffdc, 0x003fffd8, 0x007fffe5, 0x003fffd9, 0x007fffe6, 0x007fffe7, 0x00ffffef,
    0x003fffda, 0x001fffdd, 0x000fffe9, 0x003fffdb, 0x003fffdc, 0x007fffe8, 0x007fffe9, 0x001fffde,
    0x007fffea, 0x003fffdd, 0x003fffde, 0x00fffff0, 0x001fffdf, 0x003fffdf, 0x007fffeb, 0x007fffec,
    0x001fffe0, 0x001fffe1, 0x003fffe0, 0x001fffe2, 0x007fffed, 0x003fffe1, 0x007fffee, 0x007fffef,
    0x000fffea, 0x003fffe2, 0x003fffe3, 0x003fffe4, 0x007ffff0, 0x003fffe5, 0x003fffe6, 0x007ffff1,
    0x03ffffe0, 0x03ffffe1, 0x000fffeb, 0x0007fff1, 0x003fffe7, 0x007ffff2, 0x003fffe8, 0x01ffffec,
    0x03ffffe2, 0x03ffffe3, 0x03ffffe4, 0x07ffffde, 0x07ffffdf, 0x03ffffe5, 0x00fffff1, 0x01ffffed,
    0x0007fff2, 0x001fffe3, 0x03ffffe6, 0x07ffffe0, 0x07ffffe1, 0x03ffffe7, 0x07ffffe2, 0x00fffff2,
    0x001fffe4, 0x001fffe5, 0x03ffffe8, 0x03ffffe9, 0x0ffffffd, 0x07ffffe3, 0x07ffffe4, 0x07ffffe5,
    0x000fffec, 0x00fffff3, 0x000fffed, 0x001fffe6, 0x003fffe9, 0x001fffe7, 0x001fffe8, 0x007ffff3,
    0x003fffea, 0x003fffeb, 0x01ffffee, 0x01ffffef, 0x00fffff4, 0x00fffff5, 0x03ffffea, 0x007ffff4,
    0x03ffffeb, 0x07ffffe6, 0x03ffffec, 0x03ffffed, 0x07ffffe7, 0x07ffffe8, 0x07ffffe9, 0x07ffffea,
    0x07ffffeb, 0x0ffffffe, 0x07ffffec, 0x07ffffed, 0x07ffffee, 0x07ffffef, 0x07fffff0, 0x03ffffee,
];

/// The decoder's transitions: the rows of state `s` are in
/// `DECODE[4 * s .. 4 * s + 4]`, four 16-bit rows to a word, nibble 0 in the
/// low bits. Generated from Appendix B and checked against it in the Lean
/// proofs.
#[rustfmt::skip]
const DECODE: [u64; 1024] = [
    0x0016001500140013, 0x001a001900180017, 0x001e001d001c001b, 0x000f00210020001f,
    0x002b002a00290028, 0x002f002e002d002c, 0x0033003200310030, 0x0010003600350034,
    0x003c003b003a0039, 0x0040003f003e003d, 0x0044004300420041, 0x0011004700460045,
    0x5900570056005500, 0x760071006b006a00, 0x7a00790078007700, 0x0012004a00490048,
    0x6100320031003000, 0x6f00690065006300, 0x0023002274007300, 0x0027002600250024,
    0x3101310430013004, 0x6101610432013204, 0x6501650463016304, 0x6f016f0469016904,
    0x7401740473017304, 0x2e002d0025002000, 0x3500340033002f00, 0x3900380037003600,
    0x62005f0041003d00, 0x6800670066006400, 0x70006e006d006c00, 0x0038003775007200,
    0x3002300730063005, 0x3102310731063105, 0x3202320732063205, 0x6102610761066105,
    0x6302630763066305, 0x6502650765066505, 0x6902690769066905, 0x6f026f076f066f05,
    0x7302730773067305, 0x7402740774067405, 0x2501250420012004, 0x2e012e042d012d04,
    0x330133042f012f04, 0x3501350434013404, 0x3701370436013604, 0x3901390438013804,
    0x410141043d013d04, 0x620162045f015f04, 0x6601660464016404, 0x6801680467016704,
    0x6d016d046c016c04, 0x700170046e016e04, 0x7501750472017204, 0x4400430042003a00,
    0x4800470046004500, 0x4c004b004a004900, 0x50004f004e004d00, 0x5400530052005100,
    0x7801780477017704, 0x7a017a0479017904, 0x3b002c002a002600, 0x004c004b5a005800,
    0x2a012a0426012604, 0x3b013b042c012c04, 0x5a015a0458015804, 0x0050004f004e004d,
    0x5802580758065805, 0x5a025a075a065a05, 0x2900280022002100, 0x0053005200513f00,
    0x2201220421012104, 0x2901290428012804, 0x2b0027003f013f04, 0x0056005500547c00,
    0x300b300a30093008, 0x3003300e300d300c, 0x310b310a31093108, 0x3103310e310d310c,
    0x320b320a32093208, 0x3203320e320d320c, 0x610b610a61096108, 0x6103610e610d610c,
    0x630b630a63096308, 0x6303630e630d630c, 0x650b650a65096508, 0x6503650e650d650c,
    0x690b690a69096908, 0x6903690e690d690c, 0x6f0b6f0a6f096f08, 0x6f036f0e6f0d6f0c,
    0x730b730a73097308, 0x7303730e730d730c, 0x740b740a74097408, 0x7403740e740d740c,
    0x2002200720062005, 0x2502250725062505, 0x2d022d072d062d05, 0x2e022e072e062e05,
    0x2f022f072f062f05, 0x3302330733063305, 0x3402340734063405, 0x3502350735063505,
    0x3602360736063605, 0x3702370737063705, 0x3802380738063805, 0x3902390739063905,
    0x3d023d073d063d05, 0x4102410741064105, 0x5f025f075f065f05, 0x6202620762066205,
    0x6402640764066405, 0x6602660766066605, 0x6702670767066705, 0x6802680768066805,
    0x6c026c076c066c05, 0x6d026d076d066d05, 0x6e026e076e066e05, 0x7002700770067005,
    0x7202720772067205, 0x7502750775067505, 0x420142043a013a04, 0x4401440443014304,
    0x4601460445014504, 0x4801480447014704, 0x4a014a0449014904, 0x4c014c044b014b04,
    0x4e014e044d014d04, 0x500150044f014f04, 0x5201520451015104, 0x5401540453015304,
    0x5601560455015504, 0x5901590457015704, 0x6b016b046a016a04, 0x7601760471017104,
    0x200b200a20092008, 0x2003200e200d200c, 0x250b250a25092508, 0x2503250e250d250c,
    0x2d0b2d0a2d092d08, 0x2d032d0e2d0d2d0c, 0x2e0b2e0a2e092e08, 0x2e032e0e2e0d2e0c,
    0x2f0b2f0a2f092f08, 0x2f032f0e2f0d2f0c, 0x330b330a33093308, 0x3303330e330d330c,
    0x340b340a34093408, 0x3403340e340d340c, 0x350b350a35093508, 0x3503350e350d350c,
    0x360b360a36093608, 0x3603360e360d360c, 0x370b370a37093708, 0x3703370e370d370c,
    0x380b380a38093808, 0x3803380e380d380c, 0x390b390a39093908, 0x3903390e390d390c,
    0x3d0b3d0a3d093d08, 0x3d033d0e3d0d3d0c, 0x410b410a41094108, 0x4103410e410d410c,
    0x5f0b5f0a5f095f08, 0x5f035f0e5f0d5f0c, 0x620b620a62096208, 0x6203620e620d620c,
    0x640b640a64096408, 0x6403640e640d640c, 0x660b660a66096608, 0x6603660e660d660c,
    0x670b670a67096708, 0x6703670e670d670c, 0x680b680a68096808, 0x6803680e680d680c,
    0x6c0b6c0a6c096c08, 0x6c036c0e6c0d6c0c, 0x6d0b6d0a6d096d08, 0x6d036d0e6d0d6d0c,
    0x6e0b6e0a6e096e08, 0x6e036e0e6e0d6e0c, 0x700b700a70097008, 0x7003700e700d700c,
    0x720b720a72097208, 0x7203720e720d720c, 0x750b750a75097508, 0x7503750e750d750c,
    0x3a023a073a063a05, 0x4202420742064205, 0x4302430743064305, 0x4402440744064405,
    0x4502450745064505, 0x4602460746064605, 0x4702470747064705, 0x4802480748064805,
    0x4902490749064905, 0x4a024a074a064a05, 0x4b024b074b064b05, 0x4c024c074c064c05,
    0x4d024d074d064d05, 0x4e024e074e064e05, 0x4f024f074f064f05, 0x5002500750065005,
    0x5102510751065105, 0x5202520752065205, 0x5302530753065305, 0x5402540754065405,
    0x5502550755065505, 0x5602560756065605, 0x5702570757065705, 0x5902590759065905,
    0x6a026a076a066a05, 0x6b026b076b066b05, 0x7102710771067105, 0x7602760776067605,
    0x7702770777067705, 0x7802780778067805, 0x7902790779067905, 0x7a027a077a067a05,
    0x3a0b3a0a3a093a08, 0x3a033a0e3a0d3a0c, 0x420b420a42094208, 0x4203420e420d420c,
    0x430b430a43094308, 0x4303430e430d430c, 0x440b440a44094408, 0x4403440e440d440c,
    0x450b450a45094508, 0x4503450e450d450c, 0x460b460a46094608, 0x4603460e460d460c,
    0x470b470a47094708, 0x4703470e470d470c, 0x480b480a48094808, 0x4803480e480d480c,
    0x490b490a49094908, 0x4903490e490d490c, 0x4a0b4a0a4a094a08, 0x4a034a0e4a0d4a0c,
    0x4b0b4b0a4b094b08, 0x4b034b0e4b0d4b0c, 0x4c0b4c0a4c094c08, 0x4c034c0e4c0d4c0c,
    0x4d0b4d0a4d094d08, 0x4d034d0e4d0d4d0c, 0x4e0b4e0a4e094e08, 0x4e034e0e4e0d4e0c,
    0x4f0b4f0a4f094f08, 0x4f034f0e4f0d4f0c, 0x500b500a50095008, 0x5003500e500d500c,
    0x510b510a51095108, 0x5103510e510d510c, 0x520b520a52095208, 0x5203520e520d520c,
    0x530b530a53095308, 0x5303530e530d530c, 0x540b540a54095408, 0x5403540e540d540c,
    0x550b550a55095508, 0x5503550e550d550c, 0x560b560a56095608, 0x5603560e560d560c,
    0x570b570a57095708, 0x5703570e570d570c, 0x590b590a59095908, 0x5903590e590d590c,
    0x6a0b6a0a6a096a08, 0x6a036a0e6a0d6a0c, 0x6b0b6b0a6b096b08, 0x6b036b0e6b0d6b0c,
    0x710b710a71097108, 0x7103710e710d710c, 0x760b760a76097608, 0x7603760e760d760c,
    0x770b770a77097708, 0x7703770e770d770c, 0x780b780a78097808, 0x7803780e780d780c,
    0x790b790a79097908, 0x7903790e790d790c, 0x7a0b7a0a7a097a08, 0x7a037a0e7a0d7a0c,
    0x2602260726062605, 0x2a022a072a062a05, 0x2c022c072c062c05, 0x3b023b073b063b05,
    0x260b260a26092608, 0x2603260e260d260c, 0x2a0b2a0a2a092a08, 0x2a032a0e2a0d2a0c,
    0x2c0b2c0a2c092c08, 0x2c032c0e2c0d2c0c, 0x3b0b3b0a3b093b08, 0x3b033b0e3b0d3b0c,
    0x580b580a58095808, 0x5803580e580d580c, 0x5a0b5a0a5a095a08, 0x5a035a0e5a0d5a0c,
    0x2102210721062105, 0x2202220722062205, 0x2802280728062805, 0x2902290729062905,
    0x3f023f073f063f05, 0x2b012b0427012704, 0x3e0023007c017c04, 0x005a005900580057,
    0x210b210a21092108, 0x2103210e210d210c, 0x220b220a22092208, 0x2203220e220d220c,
    0x280b280a28092808, 0x2803280e280d280c, 0x290b290a29092908, 0x2903290e290d290c,
    0x3f0b3f0a3f093f08, 0x3f033f0e3f0d3f0c, 0x2702270727062705, 0x2b022b072b062b05,
    0x7c027c077c067c05, 0x3e013e0423012304, 0x5b00400024000000, 0x005c005b7e005d00,
    0x270b270a27092708, 0x2703270e270d270c, 0x2b0b2b0a2b092b08, 0x2b032b0e2b0d2b0c,
    0x7c0b7c0a7c097c08, 0x7c037c0e7c0d7c0c, 0x2302230723062305, 0x3e023e073e063e05,
    0x2401240400010004, 0x5b015b0440014004, 0x7e017e045d015d04, 0x005e005d7d005e00,
    0x230b230a23092308, 0x2303230e230d230c, 0x3e0b3e0a3e093e08, 0x3e033e0e3e0d3e0c,
    0x0002000700060005, 0x2402240724062405, 0x4002400740064005, 0x5b025b075b065b05,
    0x5d025d075d065d05, 0x7e027e077e067e05, 0x7d017d045e015e04, 0x005f7b0060003c00,
    0x000b000a00090008, 0x0003000e000d000c, 0x240b240a24092408, 0x2403240e240d240c,
    0x400b400a40094008, 0x4003400e400d400c, 0x5b0b5b0a5b095b08, 0x5b035b0e5b0d5b0c,
    0x5d0b5d0a5d095d08, 0x5d035d0e5d0d5d0c, 0x7e0b7e0a7e097e08, 0x7e037e0e7e0d7e0c,
    0x5e025e075e065e05, 0x7d027d077d067d05, 0x600160043c013c04, 0x006100607b017b04,
    0x5e0b5e0a5e095e08, 0x5e035e0e5e0d5e0c, 0x7d0b7d0a7d097d08, 0x7d037d0e7d0d7d0c,
    0x3c023c073c063c05, 0x6002600760066005, 0x7b027b077b067b05, 0x0065006400630062,
    0x3c0b3c0a3c093c08, 0x3c033c0e3c0d3c0c, 0x600b600a60096008, 0x6003600e600d600c,
    0x7b0b7b0a7b097b08, 0x7b037b0e7b0d7b0c, 0x0069006800670066, 0x006d006c006b006a,
    0x006ed000c3005c00, 0x007200710070006f, 0x0076007500740073, 0x007a007900780077,
    0xc301c3045c015c04, 0x82008000d001d004, 0xc200b800a2008300, 0x007c007be200e000,
    0x0080007f007e007d, 0x0084008300820081, 0x0088008700860085, 0x008c008b008a0089,
    0x5c025c075c065c05, 0xc302c307c306c305, 0xd002d007d006d005, 0x8201820480018004,
    0xa201a20483018304, 0xc201c204b801b804, 0xe201e204e001e004, 0xac00a700a1009900,
    0xd100b300b100b000, 0xe500e300d900d800, 0x008f008e008de600, 0x0093009200910090,
    0x0097009600950094, 0x009b009a00990098, 0x009f009e009d009c, 0x00a300a200a100a0,
    0x5c0b5c0a5c095c08, 0x5c035c0e5c0d5c0c, 0xc30bc30ac309c308, 0xc303c30ec30dc30c,
    0xd00bd00ad009d008, 0xd003d00ed00dd00c, 0x8002800780068005, 0x8202820782068205,
    0x8302830783068305, 0xa202a207a206a205, 0xb802b807b806b805, 0xc202c207c206c205,
    0xe002e007e006e005, 0xe202e207e206e205, 0xa101a10499019904, 0xac01ac04a701a704,
    0xb101b104b001b004, 0xd101d104b301b304, 0xd901d904d801d804, 0xe501e504e301e304,
    0x84008100e601e604, 0x9200880086008500, 0xa300a0009c009a00, 0xad00aa00a900a400,
    0xba00b900b500b200, 0xc400be00bd00bb00, 0xe900e800e400c600, 0x00a700a600a500a4,
    0x00ab00aa00a900a8, 0x00af00ae00ad00ac, 0x00b300b200b100b0, 0x00b700b600b500b4,
    0x800b800a80098008, 0x8003800e800d800c, 0x820b820a82098208, 0x8203820e820d820c,
    0x830b830a83098308, 0x8303830e830d830c, 0xa20ba20aa209a208, 0xa203a20ea20da20c,
    0xb80bb80ab809b808, 0xb803b80eb80db80c, 0xc20bc20ac209c208, 0xc203c20ec20dc20c,
    0xe00be00ae009e008, 0xe003e00ee00de00c, 0xe20be20ae209e208, 0xe203e20ee20de20c,
    0x9902990799069905, 0xa102a107a106a105, 0xa702a707a706a705, 0xac02ac07ac06ac05,
    0xb002b007b006b005, 0xb102b107b106b105, 0xb302b307b306b305, 0xd102d107d106d105,
    0xd802d807d806d805, 0xd902d907d906d905, 0xe302e307e306e305, 0xe502e507e506e505,
    0xe602e607e606e605, 0x8401840481018104, 0x8601860485018504, 0x9201920488018804,
    0x9c019c049a019a04, 0xa301a304a001a004, 0xa901a904a401a404, 0xad01ad04aa01aa04,
    0xb501b504b201b204, 0xba01ba04b901b904, 0xbd01bd04bb01bb04, 0xc401c404be01be04,
    0xe401e404c601c604, 0xe901e904e801e804, 0x8a00890087000100, 0x8f008d008c008b00,
    0x9700960095009300, 0x9e009d009b009800, 0xae00a800a600a500, 0xb700b600b400af00,
    0xe700c500bf00bc00, 0x00ba00b900b8ef00, 0x00be00bd00bc00bb, 0x00c200c100c000bf,
    0x990b990a99099908, 0x9903990e990d990c, 0xa10ba10aa109a108, 0xa103a10ea10da10c,
    0xa70ba70aa709a708, 0xa703a70ea70da70c, 0xac0bac0aac09ac08, 0xac03ac0eac0dac0c,
    0xb00bb00ab009b008, 0xb003b00eb00db00c, 0xb10bb10ab109b108, 0xb103b10eb10db10c,
    0xb30bb30ab309b308, 0xb303b30eb30db30c, 0xd10bd10ad109d108, 0xd103d10ed10dd10c,
    0xd80bd80ad809d808, 0xd803d80ed80dd80c, 0xd90bd90ad909d908, 0xd903d90ed90dd90c,
    0xe30be30ae309e308, 0xe303e30ee30de30c, 0xe50be50ae509e508, 0xe503e50ee50de50c,
    0xe60be60ae609e608, 0xe603e60ee60de60c, 0x8102810781068105, 0x8402840784068405,
    0x8502850785068505, 0x8602860786068605, 0x8802880788068805, 0x9202920792069205,
    0x9a029a079a069a05, 0x9c029c079c069c05, 0xa002a007a006a005, 0xa302a307a306a305,
    0xa402a407a406a405, 0xa902a907a906a905, 0xaa02aa07aa06aa05, 0xad02ad07ad06ad05,
    0xb202b207b206b205, 0xb502b507b506b505, 0xb902b907b906b905, 0xba02ba07ba06ba05,
    0xbb02bb07bb06bb05, 0xbd02bd07bd06bd05, 0xbe02be07be06be05, 0xc402c407c406c405,
    0xc602c607c606c605, 0xe402e407e406e405, 0xe802e807e806e805, 0xe902e907e906e905,
    0x8701870401010104, 0x8a018a0489018904, 0x8c018c048b018b04, 0x8f018f048d018d04,
    0x9501950493019304, 0x9701970496019604, 0x9b019b0498019804, 0x9e019e049d019d04,
    0xa601a604a501a504, 0xae01ae04a801a804, 0xb401b404af01af04, 0xb701b704b601b604,
    0xbf01bf04bc01bc04, 0xe701e704c501c504, 0x8e000900ef01ef04, 0x9f00940091009000,
    0xe100d700ce00ab00, 0x00c400c3ed00ec00, 0x00c800c700c600c5, 0x00cc00cb00ca00c9,
    0x810b810a81098108, 0x8103810e810d810c, 0x840b840a84098408, 0x8403840e840d840c,
    0x850b850a85098508, 0x8503850e850d850c, 0x860b860a86098608, 0x8603860e860d860c,
    0x880b880a88098808, 0x8803880e880d880c, 0x920b920a92099208, 0x9203920e920d920c,
    0x9a0b9a0a9a099a08, 0x9a039a0e9a0d9a0c, 0x9c0b9c0a9c099c08, 0x9c039c0e9c0d9c0c,
    0xa00ba00aa009a008, 0xa003a00ea00da00c, 0xa30ba30aa309a308, 0xa303a30ea30da30c,
    0xa40ba40aa409a408, 0xa403a40ea40da40c, 0xa90ba90aa909a908, 0xa903a90ea90da90c,
    0xaa0baa0aaa09aa08, 0xaa03aa0eaa0daa0c, 0xad0bad0aad09ad08, 0xad03ad0ead0dad0c,
    0xb20bb20ab209b208, 0xb203b20eb20db20c, 0xb50bb50ab509b508, 0xb503b50eb50db50c,
    0xb90bb90ab909b908, 0xb903b90eb90db90c, 0xba0bba0aba09ba08, 0xba03ba0eba0dba0c,
    0xbb0bbb0abb09bb08, 0xbb03bb0ebb0dbb0c, 0xbd0bbd0abd09bd08, 0xbd03bd0ebd0dbd0c,
    0xbe0bbe0abe09be08, 0xbe03be0ebe0dbe0c, 0xc40bc40ac409c408, 0xc403c40ec40dc40c,
    0xc60bc60ac609c608, 0xc603c60ec60dc60c, 0xe40be40ae409e408, 0xe403e40ee40de40c,
    0xe80be80ae809e808, 0xe803e80ee80de80c, 0xe90be90ae909e908, 0xe903e90ee90de90c,
    0x0102010701060105, 0x8702870787068705, 0x8902890789068905, 0x8a028a078a068a05,
    0x8b028b078b068b05, 0x8c028c078c068c05, 0x8d028d078d068d05, 0x8f028f078f068f05,
    0x9302930793069305, 0x9502950795069505, 0x9602960796069605, 0x9702970797069705,
    0x9802980798069805, 0x9b029b079b069b05, 0x9d029d079d069d05, 0x9e029e079e069e05,
    0xa502a507a506a505, 0xa602a607a606a605, 0xa802a807a806a805, 0xae02ae07ae06ae05,
    0xaf02af07af06af05, 0xb402b407b406b405, 0xb602b607b606b605, 0xb702b707b706b705,
    0xbc02bc07bc06bc05, 0xbf02bf07bf06bf05, 0xc502c507c506c505, 0xe702e707e706e705,
    0xef02ef07ef06ef05, 0x8e018e0409010904, 0x9101910490019004, 0x9f019f0494019404,
    0xce01ce04ab01ab04, 0xe101e104d701d704, 0xed01ed04ec01ec04, 0xeb00ea00cf00c700,
    0x00d000cf00ce00cd, 0x00d400d300d200d1, 0x00d800d700d600d5, 0x00dc00db00da00d9,
    0x010b010a01090108, 0x0103010e010d010c, 0x870b870a87098708, 0x8703870e870d870c,
    0x890b890a89098908, 0x8903890e890d890c, 0x8a0b8a0a8a098a08, 0x8a038a0e8a0d8a0c,
    0x8b0b8b0a8b098b08, 0x8b038b0e8b0d8b0c, 0x8c0b8c0a8c098c08, 0x8c038c0e8c0d8c0c,
    0x8d0b8d0a8d098d08, 0x8d038d0e8d0d8d0c, 0x8f0b8f0a8f098f08, 0x8f038f0e8f0d8f0c,
    0x930b930a93099308, 0x9303930e930d930c, 0x950b950a95099508, 0x9503950e950d950c,
    0x960b960a96099608, 0x9603960e960d960c, 0x970b970a97099708, 0x9703970e970d970c,
    0x980b980a98099808, 0x9803980e980d980c, 0x9b0b9b0a9b099b08, 0x9b039b0e9b0d9b0c,
    0x9d0b9d0a9d099d08, 0x9d039d0e9d0d9d0c, 0x9e0b9e0a9e099e08, 0x9e039e0e9e0d9e0c,
    0xa50ba50aa509a508, 0xa503a50ea50da50c, 0xa60ba60aa609a608, 0xa603a60ea60da60c,
    0xa80ba80aa809a808, 0xa803a80ea80da80c, 0xae0bae0aae09ae08, 0xae03ae0eae0dae0c,
    0xaf0baf0aaf09af08, 0xaf03af0eaf0daf0c, 0xb40bb40ab409b408, 0xb403b40eb40db40c,
    0xb60bb60ab609b608, 0xb603b60eb60db60c, 0xb70bb70ab709b708, 0xb703b70eb70db70c,
    0xbc0bbc0abc09bc08, 0xbc03bc0ebc0dbc0c, 0xbf0bbf0abf09bf08, 0xbf03bf0ebf0dbf0c,
    0xc50bc50ac509c508, 0xc503c50ec50dc50c, 0xe70be70ae709e708, 0xe703e70ee70de70c,
    0xef0bef0aef09ef08, 0xef03ef0eef0def0c, 0x0902090709060905, 0x8e028e078e068e05,
    0x9002900790069005, 0x9102910791069105, 0x9402940794069405, 0x9f029f079f069f05,
    0xab02ab07ab06ab05, 0xce02ce07ce06ce05, 0xd702d707d706d705, 0xe102e107e106e105,
    0xec02ec07ec06ec05, 0xed02ed07ed06ed05, 0xcf01cf04c701c704, 0xeb01eb04ea01ea04,
    0xc900c800c100c000, 0xd500d200cd00ca00, 0xf000ee00db00da00, 0x00ddff00f300f200,
    0x00e100e000df00de, 0x00e500e400e300e2, 0x00e900e800e700e6, 0x00ed00ec00eb00ea,
    0x090b090a09090908, 0x0903090e090d090c, 0x8e0b8e0a8e098e08, 0x8e038e0e8e0d8e0c,
    0x900b900a90099008, 0x9003900e900d900c, 0x910b910a91099108, 0x9103910e910d910c,
    0x940b940a94099408, 0x9403940e940d940c, 0x9f0b9f0a9f099f08, 0x9f039f0e9f0d9f0c,
    0xab0bab0aab09ab08, 0xab03ab0eab0dab0c, 0xce0bce0ace09ce08, 0xce03ce0ece0dce0c,
    0xd70bd70ad709d708, 0xd703d70ed70dd70c, 0xe10be10ae109e108, 0xe103e10ee10de10c,
    0xec0bec0aec09ec08, 0xec03ec0eec0dec0c, 0xed0bed0aed09ed08, 0xed03ed0eed0ded0c,
    0xc702c707c706c705, 0xcf02cf07cf06cf05, 0xea02ea07ea06ea05, 0xeb02eb07eb06eb05,
    0xc101c104c001c004, 0xc901c904c801c804, 0xcd01cd04ca01ca04, 0xd501d504d201d204,
    0xdb01db04da01da04, 0xf001f004ee01ee04, 0xf301f304f201f204, 0xcc00cb00ff01ff04,
    0xdd00d600d400d300, 0xf400f100df00de00, 0xf800f700f600f500, 0xfd00fc00fb00fa00,
    0x00f000ef00eefe00, 0x00f400f300f200f1, 0x00f800f700f600f5, 0x00fc00fb00fa00f9,
    0xc70bc70ac709c708, 0xc703c70ec70dc70c, 0xcf0bcf0acf09cf08, 0xcf03cf0ecf0dcf0c,
    0xea0bea0aea09ea08, 0xea03ea0eea0dea0c, 0xeb0beb0aeb09eb08, 0xeb03eb0eeb0deb0c,
    0xc002c007c006c005, 0xc102c107c106c105, 0xc802c807c806c805, 0xc902c907c906c905,
    0xca02ca07ca06ca05, 0xcd02cd07cd06cd05, 0xd202d207d206d205, 0xd502d507d506d505,
    0xda02da07da06da05, 0xdb02db07db06db05, 0xee02ee07ee06ee05, 0xf002f007f006f005,
    0xf202f207f206f205, 0xf302f307f306f305, 0xff02ff07ff06ff05, 0xcc01cc04cb01cb04,
    0xd401d404d301d304, 0xdd01dd04d601d604, 0xdf01df04de01de04, 0xf401f404f101f104,
    0xf601f604f501f504, 0xf801f804f701f704, 0xfb01fb04fa01fa04, 0xfd01fd04fc01fc04,
    0x03000200fe01fe04, 0x0700060005000400, 0x0e000c000b000800, 0x1200110010000f00,
    0x1700150014001300, 0x1b001a0019001800, 0x1f001e001d001c00, 0x00fdf900dc007f00,
    0xc00bc00ac009c008, 0xc003c00ec00dc00c, 0xc10bc10ac109c108, 0xc103c10ec10dc10c,
    0xc80bc80ac809c808, 0xc803c80ec80dc80c, 0xc90bc90ac909c908, 0xc903c90ec90dc90c,
    0xca0bca0aca09ca08, 0xca03ca0eca0dca0c, 0xcd0bcd0acd09cd08, 0xcd03cd0ecd0dcd0c,
    0xd20bd20ad209d208, 0xd203d20ed20dd20c, 0xd50bd50ad509d508, 0xd503d50ed50dd50c,
    0xda0bda0ada09da08, 0xda03da0eda0dda0c, 0xdb0bdb0adb09db08, 0xdb03db0edb0ddb0c,
    0xee0bee0aee09ee08, 0xee03ee0eee0dee0c, 0xf00bf00af009f008, 0xf003f00ef00df00c,
    0xf20bf20af209f208, 0xf203f20ef20df20c, 0xf30bf30af309f308, 0xf303f30ef30df30c,
    0xff0bff0aff09ff08, 0xff03ff0eff0dff0c, 0xcb02cb07cb06cb05, 0xcc02cc07cc06cc05,
    0xd302d307d306d305, 0xd402d407d406d405, 0xd602d607d606d605, 0xdd02dd07dd06dd05,
    0xde02de07de06de05, 0xdf02df07df06df05, 0xf102f107f106f105, 0xf402f407f406f405,
    0xf502f507f506f505, 0xf602f607f606f605, 0xf702f707f706f705, 0xf802f807f806f805,
    0xfa02fa07fa06fa05, 0xfb02fb07fb06fb05, 0xfc02fc07fc06fc05, 0xfd02fd07fd06fd05,
    0xfe02fe07fe06fe05, 0x0301030402010204, 0x0501050404010404, 0x0701070406010604,
    0x0b010b0408010804, 0x0e010e040c010c04, 0x100110040f010f04, 0x1201120411011104,
    0x1401140413011304, 0x1701170415011504, 0x1901190418011804, 0x1b011b041a011a04,
    0x1d011d041c011c04, 0x1f011f041e011e04, 0xdc01dc047f017f04, 0x00ff00fef901f904,
    0xcb0bcb0acb09cb08, 0xcb03cb0ecb0dcb0c, 0xcc0bcc0acc09cc08, 0xcc03cc0ecc0dcc0c,
    0xd30bd30ad309d308, 0xd303d30ed30dd30c, 0xd40bd40ad409d408, 0xd403d40ed40dd40c,
    0xd60bd60ad609d608, 0xd603d60ed60dd60c, 0xdd0bdd0add09dd08, 0xdd03dd0edd0ddd0c,
    0xde0bde0ade09de08, 0xde03de0ede0dde0c, 0xdf0bdf0adf09df08, 0xdf03df0edf0ddf0c,
    0xf10bf10af109f108, 0xf103f10ef10df10c, 0xf40bf40af409f408, 0xf403f40ef40df40c,
    0xf50bf50af509f508, 0xf503f50ef50df50c, 0xf60bf60af609f608, 0xf603f60ef60df60c,
    0xf70bf70af709f708, 0xf703f70ef70df70c, 0xf80bf80af809f808, 0xf803f80ef80df80c,
    0xfa0bfa0afa09fa08, 0xfa03fa0efa0dfa0c, 0xfb0bfb0afb09fb08, 0xfb03fb0efb0dfb0c,
    0xfc0bfc0afc09fc08, 0xfc03fc0efc0dfc0c, 0xfd0bfd0afd09fd08, 0xfd03fd0efd0dfd0c,
    0xfe0bfe0afe09fe08, 0xfe03fe0efe0dfe0c, 0x0202020702060205, 0x0302030703060305,
    0x0402040704060405, 0x0502050705060505, 0x0602060706060605, 0x0702070707060705,
    0x0802080708060805, 0x0b020b070b060b05, 0x0c020c070c060c05, 0x0e020e070e060e05,
    0x0f020f070f060f05, 0x1002100710061005, 0x1102110711061105, 0x1202120712061205,
    0x1302130713061305, 0x1402140714061405, 0x1502150715061505, 0x1702170717061705,
    0x1802180718061805, 0x1902190719061905, 0x1a021a071a061a05, 0x1b021b071b061b05,
    0x1c021c071c061c05, 0x1d021d071d061d05, 0x1e021e071e061e05, 0x1f021f071f061f05,
    0x7f027f077f067f05, 0xdc02dc07dc06dc05, 0xf902f907f906f905, 0xffff16000d000a00,
    0x020b020a02090208, 0x0203020e020d020c, 0x030b030a03090308, 0x0303030e030d030c,
    0x040b040a04090408, 0x0403040e040d040c, 0x050b050a05090508, 0x0503050e050d050c,
    0x060b060a06090608, 0x0603060e060d060c, 0x070b070a07090708, 0x0703070e070d070c,
    0x080b080a08090808, 0x0803080e080d080c, 0x0b0b0b0a0b090b08, 0x0b030b0e0b0d0b0c,
    0x0c0b0c0a0c090c08, 0x0c030c0e0c0d0c0c, 0x0e0b0e0a0e090e08, 0x0e030e0e0e0d0e0c,
    0x0f0b0f0a0f090f08, 0x0f030f0e0f0d0f0c, 0x100b100a10091008, 0x1003100e100d100c,
    0x110b110a11091108, 0x1103110e110d110c, 0x120b120a12091208, 0x1203120e120d120c,
    0x130b130a13091308, 0x1303130e130d130c, 0x140b140a14091408, 0x1403140e140d140c,
    0x150b150a15091508, 0x1503150e150d150c, 0x170b170a17091708, 0x1703170e170d170c,
    0x180b180a18091808, 0x1803180e180d180c, 0x190b190a19091908, 0x1903190e190d190c,
    0x1a0b1a0a1a091a08, 0x1a031a0e1a0d1a0c, 0x1b0b1b0a1b091b08, 0x1b031b0e1b0d1b0c,
    0x1c0b1c0a1c091c08, 0x1c031c0e1c0d1c0c, 0x1d0b1d0a1d091d08, 0x1d031d0e1d0d1d0c,
    0x1e0b1e0a1e091e08, 0x1e031e0e1e0d1e0c, 0x1f0b1f0a1f091f08, 0x1f031f0e1f0d1f0c,
    0x7f0b7f0a7f097f08, 0x7f037f0e7f0d7f0c, 0xdc0bdc0adc09dc08, 0xdc03dc0edc0ddc0c,
    0xf90bf90af909f908, 0xf903f90ef90df90c, 0x0d010d040a010a04, 0xffffffff16011604,
    0x0a020a070a060a05, 0x0d020d070d060d05, 0x1602160716061605, 0xffffffffffffffff,
    0x0a0b0a0a0a090a08, 0x0a030a0e0a0d0a0c, 0x0d0b0d0a0d090d08, 0x0d030d0e0d0d0d0c,
    0x160b160a16091608, 0x1603160e160d160c, 0xffffffffffffffff, 0xffffffffffffffff,
];

#[cfg(test)]
mod tests {
    use super::*;
    use fictionet_codec::parse::Bytewise;
    use fictionet_core::Piece;
    use std::vec::Vec;

    /// Every octet fed with `byte`, symbols taken with `next`, then `end`.
    fn bytewise(coded: &[u8]) -> Result<Vec<u8>, Error> {
        let mut decoder = Decode::new();
        let mut out = Vec::new();
        for &byte in coded {
            decoder.byte(byte);
            while let Some(symbol) = decoder.next() {
                out.push(symbol?);
            }
        }
        decoder.end()?;
        Ok(out)
    }

    /// Section 5.2 read bit by bit against Appendix B: whole codes, then at
    /// most seven one bits; the error the section names otherwise.
    fn reference(coded: &[u8]) -> Result<Vec<u8>, Error> {
        let mut out = Vec::new();
        let (mut code, mut length) = (0u32, 0u32);
        for &byte in coded {
            for shift in (0..8).rev() {
                code = code << 1 | u32::from(byte >> shift & 1);
                length += 1;
                if code == 0x3fff_ffff && length == 30 {
                    return Err(Error::Code);
                }
                if let Some(symbol) =
                    (0..256).find(|&s| CODES[s] == code && u32::from(LENGTHS[s]) == length)
                {
                    out.push(symbol as u8);
                    (code, length) = (0, 0);
                }
            }
        }
        if length > 7 {
            return Err(Error::PaddingTooLong);
        }
        if code != (1 << length) - 1 {
            return Err(Error::PaddingNotEos);
        }
        Ok(out)
    }

    fn encode(plain: &[u8], room: usize) -> Vec<u8> {
        let mut encoder = Encode::new(plain);
        let mut wire = Vec::new();
        loop {
            let mut buffer = [0u8; 64];
            let (n, done) = encoder.emit(&mut buffer[..room]);
            wire.extend_from_slice(&buffer[..n]);
            if done {
                return wire;
            }
            assert!(n != 0);
        }
    }

    #[test]
    fn every_symbol_round_trips_in_every_room() {
        let plain: Vec<u8> = (0..=255).chain((0..=255).rev()).collect();
        let mut reference_wire = Vec::new();
        assert!(httlib_huffman::encode(&plain, &mut reference_wire).is_ok());
        for room in 1..=16 {
            let wire = encode(&plain, room);
            assert!(wire == reference_wire);
            assert!(wire.len() == encoded_len(&plain));
            assert!(bytewise(&wire) == Ok(plain.clone()));
        }
    }

    #[test]
    fn empty_room_keeps_the_remaining_encoding() {
        let plain: Vec<u8> = (0..=255).chain((0..=255).rev()).collect();
        let mut expected = Vec::new();
        httlib_huffman::encode(&plain, &mut expected).unwrap();
        let mut encoder = Encode::new(&plain);
        let mut wire = Vec::new();
        loop {
            assert_eq!(encoder.emit(&mut []), (0, false));
            let mut room = [0; 5];
            let (n, done) = encoder.emit(&mut room);
            wire.extend_from_slice(&room[..n]);
            if done {
                assert_eq!(encoder.emit(&mut []), (0, true));
                assert_eq!(encoder.emit(&mut room), (0, true));
                break;
            }
            assert_eq!(n, room.len());
        }
        assert_eq!(wire, expected);
    }

    #[test]
    fn step_matches_bytewise_in_pieces() {
        let plain = b"custom-key: custom-value; www.example.com".as_slice();
        let wire = encode(plain, 64);
        let mut decoder = Decode::new();
        let mut output = Vec::new();
        for piece in wire.chunks(3) {
            let mut input = Piece::new(piece);
            loop {
                let progress = decoder.step(Time(0), &mut input).is_some();
                let mut emitted = false;
                while let Some(symbol) = decoder.next() {
                    emitted = true;
                    output.push(symbol.ok());
                }
                if !progress && !emitted {
                    break;
                }
            }
        }
        assert!(decoder.end().is_ok());
        assert!(output.iter().all(Option::is_some));
        assert!(output.into_iter().flatten().collect::<Vec<_>>() == plain);
    }

    #[test]
    fn every_two_octet_string_matches_the_reference() {
        for value in 0..=u16::MAX {
            let coded = value.to_be_bytes();
            for cut in 1..=2 {
                let coded = &coded[..cut];
                let expected = reference(coded);
                assert!(bytewise(coded) == expected, "{coded:?}");
            }
        }
    }

    #[test]
    fn eos_and_bad_padding_are_refused() {
        assert!(bytewise(&[255; 4]) == Err(Error::Code));
        assert!(bytewise(&[255]) == Err(Error::PaddingTooLong));
        assert!(bytewise(&[0]) == Err(Error::PaddingNotEos));
        assert!(bytewise(&[]) == Ok(Vec::new()));
    }

    /// `decode_into` with `room` octets of room: `Room` exactly when the
    /// machine's symbols, up to its first error, are more than the room;
    /// otherwise the machine's answer, its symbols at the front of `to` and
    /// the octets after them untouched.
    fn check_slice(coded: &[u8]) {
        let machine = bytewise(coded);
        assert_eq!(
            decoded_len(coded),
            machine.as_ref().map(Vec::len).map_err(|error| *error),
            "{coded:?}"
        );
        let mut decoder = Decode::new();
        let mut before_error = 0;
        'octets: for &byte in coded {
            decoder.byte(byte);
            while let Some(symbol) = decoder.next() {
                if symbol.is_err() {
                    break 'octets;
                }
                before_error += 1;
            }
        }
        for room in 0..=before_error + 2 {
            let mut to = vec![0xa5u8; room];
            let found = decode_into(coded, &mut to);
            if before_error > room {
                assert_eq!(found, Err(Refusal::Room), "{coded:?} in {room}");
                continue;
            }
            match &machine {
                Ok(plain) => {
                    assert_eq!(found, Ok(plain.len()), "{coded:?} in {room}");
                    assert_eq!(&to[..plain.len()], &plain[..]);
                    assert!(to[plain.len()..].iter().all(|&octet| octet == 0xa5));
                }
                Err(error) => {
                    assert_eq!(found, Err(Refusal::Coding(*error)), "{coded:?} in {room}");
                }
            }
        }
    }

    #[test]
    fn the_slice_decoder_is_the_machine() {
        for first in 0..=255u8 {
            check_slice(&[first]);
            for second in 0..=255u8 {
                check_slice(&[first, second]);
            }
        }
        let plain: Vec<u8> = (0..=255).chain((0..=255).rev()).collect();
        let wire = encode(&plain, 16);
        check_slice(&wire);
        for cut in 0..wire.len() {
            check_slice(&wire[..cut]);
            let mut bent = wire.clone();
            bent[cut] ^= 0x10;
            check_slice(&bent);
        }
    }
}
