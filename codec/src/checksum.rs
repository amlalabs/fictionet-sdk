//! Checksums over consecutive bytes, with equivalent byte and word transitions.

use crate::parse::{Borrowed, Bytewise, pull};
use crate::{SM, Source};
use fictionet_core::{Piece, Time};

mod vector;
pub use vector::internet_simd;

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

    /// A checksum over whole 16-bit words, an even number of bytes, whose
    /// sum is `total`: `total` with every carry folded back in (RFC 1071
    /// section 4.1), and no byte pending. A caller that adds a message's
    /// words itself, as numbers it already holds, starts the checksum here
    /// and takes the rest of the message as `run` takes it.
    #[inline]
    #[must_use]
    pub const fn of_total(total: u64) -> Self {
        Self {
            sum: fold_to_16(total),
            odd: None,
        }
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

    /// A run below `SHORT_BYTES` is summed inline, so a caller's short runs
    /// (a pseudo-header's addresses, protocol and length) cost a few adds
    /// each; a longer one goes out of line to the vector loop.
    #[inline]
    fn run(&mut self, bytes: &[u8]) -> usize {
        if bytes.len() < SHORT_BYTES {
            self.take(bytes, Run::Short)
        } else {
            self.take_long(bytes)
        }
    }
}

/// How `total_le` sums a run's whole words: in chains of adds with carry
/// (`sum_short`), for a run below `SHORT_BYTES`, or in blocks
/// (`total_blocks`). Either sums a run of any length; the choice is only
/// for speed.
#[derive(Clone, Copy)]
enum Run {
    /// `sum_short`.
    Short,
    /// `total_blocks`.
    Blocks,
}

impl Internet {
    /// `take` in blocks, out of line: a short run then saves no registers
    /// for the vector loop, and `run` is small enough to inline.
    #[inline(never)]
    fn take_long(&mut self, bytes: &[u8]) -> usize {
        self.take(bytes, Run::Blocks)
    }

    /// Takes every byte of `bytes`, its whole words summed as `how` says,
    /// leaving the state that taking them one at a time leaves.
    // `first` translates to an axiom, and a joined `&& let` copies the rest of
    // the function into each branch of the translation.
    #[allow(clippy::collapsible_if, clippy::get_first)]
    #[inline]
    fn take(&mut self, bytes: &[u8], how: Run) -> usize {
        let mut at = 0usize;
        if self.odd.is_some() {
            if let Some(&byte) = bytes.get(0) {
                self.byte(byte);
                at = 1;
            }
        }
        let rest = &bytes[at..];
        self.sum = add(self.sum, swapped(fold_to_16(total_le(rest, how))));
        // `total_le` leaves out an odd last byte; it waits for its low byte.
        if let Some(&byte) = rest.get(rest.len() - rest.len() % 2) {
            self.byte(byte);
        }
        bytes.len()
    }
}

/// The bytes `total_le` sums at once: 2^30, so under 2^27 words.
const BLOCK_BYTES: usize = 1_073_741_824;

impl Internet {
    /// Copies `from` into `to`, which is as long, and takes the bytes into
    /// the checksum during the copy: each 64-byte block is summed as soon as
    /// it is copied, while it is in cache (`copy_total_le`). The state after
    /// is the one `run(from)` leaves. Answers how many bytes it copied: all
    /// of them, or none when the two lengths differ.
    // `first` translates to an axiom, and a joined `&& let` copies the rest of
    // the function into each branch of the translation.
    #[allow(
        clippy::collapsible_if,
        clippy::get_first,
        clippy::inline_always,
        reason = "inlining keeps Internet in registers (zero STLF) and constant-folds odd == None after begin"
    )]
    #[cfg_attr(not(feature = "small"), inline(always))]
    pub fn copy(&mut self, from: &[u8], to: &mut [u8]) -> usize {
        if from.len() != to.len() {
            return 0;
        }
        // No bytes leave the state as it is: nothing to copy, sum or fold.
        if from.is_empty() {
            return 0;
        }
        let mut at = 0usize;
        if self.odd.is_some() {
            if let Some(&byte) = from.get(0) {
                to[0] = byte;
                self.byte(byte);
                at = 1;
            }
        }
        let rest = &from[at..];
        self.sum = add(
            self.sum,
            swapped(fold_to_16(copy_total_le(rest, &mut to[at..]))),
        );
        // `copy_total_le` copies an odd last byte and leaves it out of the
        // sum; it waits for its low byte.
        if let Some(&byte) = rest.get(rest.len() - rest.len() % 2) {
            self.byte(byte);
        }
        from.len()
    }
}

/// Copies `from` into `to`, as long, and answers the sum of the
/// little-endian 16-bit words of `from`, an odd last byte left out, as a
/// number that folds as that sum does (`total_le`).
///
/// For runs of `SHORT_BYTES` (128) or more, copying whole and summing `from`
/// through `total_blocks` lets the copy use wide vector stores and the
/// checksum run the carry-free SSE2/NEON `sum_le` loop over L1-resident
/// `from` with zero store-to-load forwarding hazard. Shorter runs copy and
/// sum in one pass without a call.
#[inline]
fn copy_total_le(from: &[u8], to: &mut [u8]) -> u64 {
    if from.len() >= SHORT_BYTES {
        return copy_long_le(from, to);
    }
    let mut total = 0u64;
    let mut at = 0usize;
    if let Some(span) = span_at(from, at, 64) {
        to[at..at + 64].copy_from_slice(span);
        total = add_words(total, span, 8);
        at += 64;
    }
    copy_rest(from, to, total, at)
}

/// Copies and sums a run of `SHORT_BYTES` or more out of line so short runs
/// save no registers for the vector loop.
#[inline(never)]
fn copy_long_le(from: &[u8], to: &mut [u8]) -> u64 {
    to.copy_from_slice(from);
    total_blocks(from)
}

/// Copies the bytes of `from` from `at`, fewer than 64 of them, into `to`,
/// as long as `from`, and adds them to `sum` as `sum_rest` does: 32, 16
/// and 8 bytes, each one fixed copy and one chain of adds with carry, then
/// the last 4 and 2 bytes, and an odd last byte copied and left out of the
/// sum. Each copy is a few moves, with no call to copy a length known only
/// at run time.
#[inline]
fn copy_rest(from: &[u8], to: &mut [u8], sum: u64, at: usize) -> u64 {
    let mut sum = sum;
    let mut at = at;
    if at + 8 <= from.len() {
        if let Some(span) = span_at(from, at, 32) {
            to[at..at + 32].copy_from_slice(span);
            sum = add_words(sum, span, 4);
            at += 32;
        }
        if let Some(span) = span_at(from, at, 16) {
            to[at..at + 16].copy_from_slice(span);
            sum = add_words(sum, span, 2);
            at += 16;
        }
        if let Some(span) = span_at(from, at, 8) {
            to[at..at + 8].copy_from_slice(span);
            sum = add_words(sum, span, 1);
            at += 8;
        }
    }
    copy_tail(from, to, sum, at)
}

/// Copies the bytes of `from` from `at`, fewer than 8 of them, into `to`,
/// as long as `from`, and adds them to `sum` as `sum_tail` does: the last 4
/// and 2 bytes, and an odd last byte copied and left out of the sum.
#[inline]
fn copy_tail(from: &[u8], to: &mut [u8], sum: u64, at: usize) -> u64 {
    let mut tail = 0u64;
    let mut at = at;
    if let Some(quad) = span_at(from, at, 4) {
        to[at..at + 4].copy_from_slice(quad);
        tail = le_quad(quad);
        at += 4;
    }
    if let Some(pair) = span_at(from, at, 2) {
        to[at..at + 2].copy_from_slice(pair);
        tail += le_pair(pair);
        at += 2;
    }
    if let Some(&byte) = from.get(at) {
        to[at] = byte;
    }
    add_wide(sum, tail)
}

/// Below this many bytes `run` and `internet` take `sum_short`, chains
/// of adds with carry as Linux has them, instead of the vector loop, whose
/// main step is 128 bytes on x86-64-v3 and 64 on aarch64. `sum_short`
/// covers every length below 128. On the M4 the chain beat the vector loop
/// at 64 bytes (1.48 against 3.31 ns). On x86-64 (Zen) it took 96 bytes
/// in 58 instructions against the vector loop's 128, and 127 bytes in 15
/// cycles against 23: a TCP segment with a short payload is one chain.
const SHORT_BYTES: usize = 128;

/// The sum of the little-endian 16-bit words of `bytes`, an odd last byte
/// left out, as a number that folds as that sum does, by the way `how`
/// names.
///
/// Little-endian words give the sum of the big-endian words with its two
/// bytes swapped (RFC 1071 section 2(B)); `swapped` puts them back after
/// the fold.
#[inline]
fn total_le(bytes: &[u8], how: Run) -> u64 {
    match how {
        Run::Short => sum_short(bytes),
        Run::Blocks => total_blocks(bytes),
    }
}

/// A short run in chains of adds with carry, as Linux sums one on x86-64
/// (`csum_partial`): 64 bytes in one chain when they are there, or else
/// 40, and exactly 40, an IPv6 header, done there; then `sum_rest`. One
/// chain of eight words beat DPDK's vector step at 64 bytes, where 40, 16
/// and 8 did not. Every length below 128 is covered: after 64 bytes fewer
/// than 64 are left, after 40 fewer than 24.
#[inline]
fn sum_short(bytes: &[u8]) -> u64 {
    if let Some(span) = span_at(bytes, 0, 64) {
        let sum = add_words(0, span, 8);
        // Fewer than 8 bytes after the chain: only the last 4 and 2.
        if bytes.len() < 72 {
            return sum_tail(bytes, sum, 64);
        }
        return sum_rest(bytes, sum, 64);
    }
    match span_at(bytes, 0, 40) {
        Some(span) => {
            let sum = add_words(0, span, 5);
            if bytes.len() == 40 {
                sum
            } else {
                sum_rest(bytes, sum, 40)
            }
        }
        None => sum_rest(bytes, 0, 0),
    }
}

/// `sum` and the bytes of a short run from `at`, fewer than 64 of them:
/// 32, 16 and 8 bytes, each one chain of adds with carry, then the last 4
/// and 2 bytes.
#[inline]
fn sum_rest(bytes: &[u8], sum: u64, at: usize) -> u64 {
    let mut sum = sum;
    let mut at = at;
    if let Some(span) = span_at(bytes, at, 32) {
        sum = add_words(sum, span, 4);
        at += 32;
    }
    if let Some(span) = span_at(bytes, at, 16) {
        sum = add_words(sum, span, 2);
        at += 16;
    }
    if let Some(span) = span_at(bytes, at, 8) {
        sum = add_words(sum, span, 1);
        at += 8;
    }
    sum_tail(bytes, sum, at)
}

/// `sum` and the bytes of a short run from `at`, fewer than 8 of them: the
/// last 4 and 2 bytes.
#[inline]
fn sum_tail(bytes: &[u8], sum: u64, at: usize) -> u64 {
    let mut sum = sum;
    if let Some(quad) = span_at(bytes, at, 4) {
        let mut tail = le_quad(quad);
        if let Some(pair) = span_at(bytes, at + 4, 2) {
            tail += le_pair(pair);
        }
        sum = add_wide(sum, tail);
    } else if let Some(pair) = span_at(bytes, at, 2) {
        sum = add_wide(sum, le_pair(pair));
    }
    sum
}

/// Two bytes as one little-endian number.
#[inline]
fn le_pair(pair: &[u8]) -> u64 {
    u64::from(u16::from_le_bytes([byte_in(pair, 0), byte_in(pair, 1)]))
}

/// `sum` and the first `count` 8-byte words of `span` in one chain of adds
/// with carry, the last carry added back: with `count` known, one `adc`
/// per word on x86-64 and one `adcs` on aarch64.
#[inline]
fn add_words(sum: u64, span: &[u8], count: usize) -> u64 {
    let mut total = sum;
    let mut carry = false;
    let mut word = 0usize;
    while word < count {
        (total, carry) = add_carry(total, le_word_at(span, 8 * word), carry);
        word += 1;
    }
    with_carry(total, carry)
}

/// A sum with the carry out of it added back. Never wraps: a chain that
/// starts with no carry never ends with all ones and a carry.
#[inline]
const fn with_carry(sum: u64, carry: bool) -> u64 {
    sum.wrapping_add(if carry { 1 } else { 0 })
}

/// `sum + word + carry` as a 64-bit sum and the carry out of it.
#[inline]
const fn add_carry(sum: u64, word: u64, carry: bool) -> (u64, bool) {
    let (first, over) = sum.overflowing_add(word);
    let (total, again) = first.overflowing_add(if carry { 1 } else { 0 });
    (total, over | again)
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
    if bytes.len() < SHORT_BYTES {
        complement(bytes, sum_short(bytes))
    } else {
        internet_long(bytes)
    }
}

/// `internet` from `SHORT_BYTES` on, out of line, so the short path saves
/// no registers for the vector loop.
#[inline(never)]
fn internet_long(bytes: &[u8]) -> u16 {
    complement(bytes, total_blocks(bytes))
}

/// The checksum from `total`, the sum of the even part of `bytes`.
#[inline]
fn complement(bytes: &[u8], total: u64) -> u16 {
    let mut total = total;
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
