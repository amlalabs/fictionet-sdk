//! Checksums over consecutive bytes, with equivalent byte and word transitions.

use crate::parse::{Borrowed, Bytewise, pull};
use fictionet_core::{Piece, SM, Source, Time};

/// The one's-complement checksum of big-endian words from RFC 1071.
/// A final odd byte is padded only when reading the value.
///
/// `sum` is the one's-complement sum of the words so far, with every carry
/// folded back in. It is the same whether the words came one byte at a time
/// or a whole run at once.
#[derive(Clone, Copy, Debug)]
pub struct Internet {
    pub(crate) sum: u16,
    pub(crate) odd: Option<u8>,
}

impl Internet {
    /// A checksum over no bytes yet.
    #[must_use]
    pub const fn new() -> Self {
        Self { sum: 0, odd: None }
    }

    /// Reading the checksum leaves a pending high byte available for pairing.
    #[inline]
    #[must_use]
    pub fn value(&self) -> u16 {
        match self.odd {
            Some(high) => !add(self.sum, u16::from(high) << 8),
            None => !self.sum,
        }
    }
}

impl Default for Internet {
    fn default() -> Self {
        Self::new()
    }
}

impl Bytewise for Internet {
    fn full(&self) -> bool {
        false
    }

    #[inline]
    fn byte(&mut self, byte: u8) {
        match self.odd.take() {
            Some(high) => self.sum = add(self.sum, u16::from_be_bytes([high, byte])),
            None => self.odd = Some(byte),
        }
    }

    // `first` translates to an axiom, and a joined `&& let` copies the rest of
    // the function into each branch of the translation. Aeneas's library
    // models `chunks_exact` but not `as_chunks`, and the `while let` keeps
    // the chunks, whose remainder is read after the loop.
    #[allow(
        clippy::collapsible_if,
        clippy::get_first,
        clippy::chunks_exact_to_as_chunks,
        clippy::while_let_on_iterator
    )]
    #[inline]
    fn run(&mut self, bytes: &[u8]) -> usize {
        let mut at = 0usize;
        if self.odd.is_some() {
            if let Some(&byte) = bytes.get(0) {
                self.byte(byte);
                at = 1;
            }
        }
        let rest = &bytes[at..];
        self.sum = add(self.sum, swapped(fold_to_16(total_le(rest))));
        // `total_le` leaves out an odd last byte; it waits for its low byte.
        if let Some(&byte) = rest.get(rest.len() - rest.len() % 2) {
            self.byte(byte);
        }
        bytes.len()
    }
}

/// The bytes `total_le` sums at once: 2^30, so under 2^27 words.
const BLOCK_BYTES: usize = 1_073_741_824;

/// Below this many bytes `total_le` takes `sum_short`: two carry chains of
/// 8-byte words side by side, then 8, 4 and 2 bytes. On x86-64-v3 that beat
/// the vectorized loop, whose main step is 128 bytes, at 40 and 64 bytes
/// (3.2 against 5.0 ns at 40). On aarch64 the widening loop runs from 64
/// bytes, and at 64 the vector loop beat the chain on the M4, so the chain
/// stops at 48 there (40 bytes went from 4.43 to 3.55 ns on the M2 Max).
const SHORT_BYTES: usize = if cfg!(target_arch = "aarch64") {
    48
} else {
    72
};

/// The sum of the little-endian 16-bit words of `bytes`, an odd last byte
/// left out, as a number that folds as that sum does.
///
/// Little-endian words give the sum of the big-endian words with its two
/// bytes swapped (RFC 1071 section 2(B)); `swapped` puts them back after
/// the fold.
#[inline]
fn total_le(bytes: &[u8]) -> u64 {
    if bytes.len() < SHORT_BYTES {
        sum_short(bytes)
    } else {
        total_blocks(bytes)
    }
}

/// The 8-byte words of a short run, then 4 and 2 bytes, each added with
/// its carry added back: no vector setup for an IP header. Sixteen bytes
/// at a time the words go into two sums, two carry chains that run side by
/// side, so a 40-byte IPv6 header waits on three adds with carry, not five.
#[inline]
fn sum_short(bytes: &[u8]) -> u64 {
    let mut even = 0u64;
    let mut odd = 0u64;
    let mut at = 0usize;
    while let Some(pair) = span_at(bytes, at, 16) {
        even = add_wide(even, le_word_at(pair, 0));
        odd = add_wide(odd, le_word_at(pair, 8));
        at += 16;
    }
    let mut sum = add_wide(even, odd);
    if let Some(word) = span_at(bytes, at, 8) {
        sum = add_wide(sum, le_word(word));
        at += 8;
    }
    if let Some(quad) = span_at(bytes, at, 4) {
        sum = add_wide(sum, le_quad(quad));
        at += 4;
    }
    if let Some(pair) = span_at(bytes, at, 2) {
        sum = add_wide(
            sum,
            u64::from(u16::from_le_bytes([byte_in(pair, 0), byte_in(pair, 1)])),
        );
    }
    sum
}

/// Any number of bytes in blocks: a block holds fewer than 2^32 eight-byte
/// words, so `sum_le` cannot overflow on it, and each block adds its folded
/// sum. Below 2^63.
#[allow(clippy::chunks_exact_to_as_chunks, clippy::while_let_on_iterator)]
#[inline]
fn total_blocks(bytes: &[u8]) -> u64 {
    let mut blocks = bytes.chunks_exact(BLOCK_BYTES);
    let mut total = sum_le(blocks.remainder());
    while let Some(block) = blocks.next() {
        total += u64::from(fold_to_16(sum_le(block)));
    }
    total
}

/// The sum of the little-endian 16-bit words of a block of at most 2^30
/// bytes, an odd last byte left out. It is below 2^61.
///
/// Each architecture takes the loop its vector unit runs fastest; both are
/// compiled, translated and proved, and `cfg!` picks one.
#[inline]
fn sum_le(bytes: &[u8]) -> u64 {
    if cfg!(target_arch = "aarch64") {
        sum_le_widened(bytes)
    } else {
        sum_le_halves(bytes)
    }
}

/// Four bytes at a time as a 32-bit word added into a 64-bit sum: on
/// aarch64 one widening add (`uaddw`) per four lanes, the form Apple's
/// cores run fastest.
#[allow(clippy::chunks_exact_to_as_chunks, clippy::while_let_on_iterator)]
#[inline]
fn sum_le_widened(bytes: &[u8]) -> u64 {
    let mut quads = bytes.chunks_exact(4);
    let mut sum = 0u64;
    while let Some(quad) = quads.next() {
        sum = sum.wrapping_add(le_quad(quad));
    }
    let mut pairs = quads.remainder().chunks_exact(2);
    while let Some(pair) = pairs.next() {
        sum += u64::from(u16::from_le_bytes([byte_in(pair, 0), byte_in(pair, 1)]));
    }
    sum
}

/// Eight bytes at a time as a 64-bit word: `full` adds the words wrapping
/// at 2^64 and `high` adds their high halves, so `full - high * 2^32` is
/// the exact sum of their low halves, and the sum of the low and high
/// halves folds as the 16-bit words do (2^32 is 1 more than a multiple of
/// 2^16 - 1). Each word costs one shift and two adds, with no carry
/// between words: the fastest form on x86-64, with SSE2 or AVX2.
#[allow(clippy::chunks_exact_to_as_chunks, clippy::while_let_on_iterator)]
#[inline]
fn sum_le_halves(bytes: &[u8]) -> u64 {
    let mut words = bytes.chunks_exact(8);
    let mut full = 0u64;
    let mut high = 0u64;
    while let Some(word) = words.next() {
        let value = le_word(word);
        full = full.wrapping_add(value);
        high = high.wrapping_add(value >> 32);
    }
    let mut sum = full.wrapping_sub(high << 32) + high;
    let mut pairs = words.remainder().chunks_exact(2);
    while let Some(pair) = pairs.next() {
        sum += u64::from(u16::from_le_bytes([byte_in(pair, 0), byte_in(pair, 1)]));
    }
    sum
}

/// The eight bytes from `at` as one little-endian 64-bit word, for a span
/// known to hold them.
#[inline]
fn le_word_at(span: &[u8], at: usize) -> u64 {
    match span_at(span, at, 8) {
        Some(word) => le_word(word),
        None => 0,
    }
}

/// Eight bytes as one little-endian 64-bit word: a chunk from
/// `chunks_exact(8)`, read with one load.
#[inline]
fn le_word(word: &[u8]) -> u64 {
    match <[u8; 8]>::try_from(word) {
        Ok(bytes) => u64::from_le_bytes(bytes),
        Err(_) => 0,
    }
}

/// A 16-bit sum of little-endian words as the sum of the same words
/// big-endian: its two bytes swapped.
#[inline]
const fn swapped(sum: u16) -> u16 {
    sum.rotate_left(8)
}

impl SM<u8> for Internet {
    #[inline]
    fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        pull(self, now, inputs)
    }
}

/// The checksum of a complete message; a correctly checksummed message gives zero.
#[inline]
#[must_use]
pub fn internet(bytes: &[u8]) -> u16 {
    let mut total = total_le(bytes);
    // An odd last byte is the high byte of a word whose low byte is zero:
    // little-endian, the byte itself.
    if let Some(&byte) = bytes.get(bytes.len() - bytes.len() % 2) {
        total = add_wide(total, u64::from(byte));
    }
    !swapped(fold_to_16(total))
}

/// The one's-complement sum of two 64-bit words: their sum with the carry
/// added back.
#[inline]
const fn add_wide(sum: u64, word: u64) -> u64 {
    let (total, carry) = sum.overflowing_add(word);
    if carry { total + 1 } else { total }
}

/// Four bytes as one little-endian number.
#[inline]
fn le_quad(quad: &[u8]) -> u64 {
    match <[u8; 4]>::try_from(quad) {
        Ok(bytes) => u64::from(u32::from_le_bytes(bytes)),
        Err(_) => 0,
    }
}

/// The one's-complement sum of two words: their sum with the carry added back.
#[inline]
const fn add(sum: u16, word: u16) -> u16 {
    let (total, carry) = sum.overflowing_add(word);
    if carry { total + 1 } else { total }
}

/// Folds every carry above 16 bits back in, as RFC 1071 section 4.1 does.
/// Adding a number to itself with its halves swapped leaves, in the high
/// half, the one's-complement sum of the halves: their sum with the carry
/// out of the low half added back. Once from 64 bits to 32, once from 32
/// to 16.
#[inline]
const fn fold_to_16(sum: u64) -> u16 {
    let half = (sum.wrapping_add(sum.rotate_left(32)) >> 32) as u32;
    (half.wrapping_add(half.rotate_left(16)) >> 16) as u16
}

/// A reflected CRC, initialized with all ones and complemented on reading.
#[derive(Clone, Copy, Debug)]
pub struct Crc<const POLY: u32> {
    pub(crate) state: u32,
}

/// The IEEE 802.3 polynomial used by Ethernet, gzip and PNG.
pub type Crc32 = Crc<0xedb8_8320>;
/// The Castagnoli polynomial used by SCTP and iSCSI.
pub type Crc32c = Crc<0x82f6_3b78>;

impl<const POLY: u32> Crc<POLY> {
    const TABLES: [[u32; 256]; 8] = {
        let mut tables = [[0u32; 256]; 8];
        let mut byte = 0;
        while byte < 256 {
            let mut check = byte as u32;
            let mut bit = 0;
            while bit < 8 {
                check = if check & 1 != 0 {
                    POLY ^ (check >> 1)
                } else {
                    check >> 1
                };
                bit += 1;
            }
            tables[0][byte] = check;
            byte += 1;
        }
        let mut table = 1;
        while table < 8 {
            let mut byte = 0;
            while byte < 256 {
                let before = tables[table - 1][byte];
                tables[table][byte] = (before >> 8) ^ tables[0][(before & 0xff) as usize];
                byte += 1;
            }
            table += 1;
        }
        tables
    };

    /// A CRC over no bytes yet, its register all ones.
    #[must_use]
    pub const fn new() -> Self {
        Self { state: !0 }
    }

    /// The CRC of the bytes so far: the register, complemented.
    #[must_use]
    pub const fn value(&self) -> u32 {
        !self.state
    }
}

impl<const POLY: u32> Default for Crc<POLY> {
    fn default() -> Self {
        Self::new()
    }
}

impl<const POLY: u32> Bytewise for Crc<POLY> {
    fn full(&self) -> bool {
        false
    }

    #[inline]
    fn byte(&mut self, byte: u8) {
        let [table, ..] = &Self::TABLES;
        self.state = entry(table, self.state ^ u32::from(byte)) ^ (self.state >> 8);
    }

    #[inline]
    fn run(&mut self, bytes: &[u8]) -> usize {
        let [t0, t1, t2, t3, t4, t5, t6, t7] = &Self::TABLES;
        let mut state = self.state;
        let mut at = 0usize;
        while let Some(block) = span_at(bytes, at, 8) {
            let low = u32::from_le_bytes([
                byte_in(block, 0),
                byte_in(block, 1),
                byte_in(block, 2),
                byte_in(block, 3),
            ]) ^ state;
            let high = u32::from_le_bytes([
                byte_in(block, 4),
                byte_in(block, 5),
                byte_in(block, 6),
                byte_in(block, 7),
            ]);
            state = entry(t7, low)
                ^ entry(t6, low >> 8)
                ^ entry(t5, low >> 16)
                ^ entry(t4, low >> 24)
                ^ entry(t3, high)
                ^ entry(t2, high >> 8)
                ^ entry(t1, high >> 16)
                ^ entry(t0, high >> 24);
            at = at.saturating_add(8);
        }
        self.state = state;
        while let Some(&byte) = bytes.get(at) {
            self.byte(byte);
            at = at.saturating_add(1);
        }
        bytes.len()
    }
}

impl<const POLY: u32> SM<u8> for Crc<POLY> {
    #[inline]
    fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        pull(self, now, inputs)
    }
}

#[inline]
fn entry(table: &[u32; 256], index: u32) -> u32 {
    match table.get(usize::from(index as u8)) {
        Some(&value) => value,
        None => 0,
    }
}

/// The IEEE checksum of a complete message.
#[inline]
#[must_use]
pub fn crc32(bytes: &[u8]) -> u32 {
    let mut state = Crc32::new();
    state.step(Time(0), &mut Piece::new(Borrowed(bytes)));
    state.value()
}

/// The Castagnoli checksum of a complete message.
#[inline]
#[must_use]
pub fn crc32c(bytes: &[u8]) -> u32 {
    let mut state = Crc32c::new();
    state.step(Time(0), &mut Piece::new(Borrowed(bytes)));
    state.value()
}

/// The `count` bytes from `at`, if there are that many.
#[inline]
fn span_at(bytes: &[u8], at: usize, count: usize) -> Option<&[u8]> {
    match at.checked_add(count) {
        Some(end) => bytes.get(at..end),
        None => None,
    }
}

/// The byte at `at` of a span known to be long enough.
#[inline]
fn byte_in(span: &[u8], at: usize) -> u8 {
    match span.get(at) {
        Some(&byte) => byte,
        None => 0,
    }
}
