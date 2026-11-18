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
        // Eight bytes at a time, as one 64-bit word with its carry added
        // back: 2^64 is 1 more than a multiple of 2^16 - 1, so this sum
        // folds to the sum of the 16-bit words (RFC 1071 section 2(C)).
        let mut words = bytes[at..].chunks_exact(8);
        let mut sum = u64::from(self.sum);
        while let Some(word) = words.next() {
            sum = add_wide(sum, wide_word(word));
        }
        self.sum = fold_to_16(sum);
        let rest = words.remainder();
        let mut i = 0usize;
        while let Some(&byte) = rest.get(i) {
            self.byte(byte);
            i = i.saturating_add(1);
        }
        bytes.len()
    }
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
    let mut state = Internet::new();
    state.step(Time(0), &mut Piece::new(Borrowed(bytes)));
    state.value()
}

/// Eight bytes as one big-endian 64-bit word: the bytes of a chunk from
/// `chunks_exact(8)`.
#[inline]
fn wide_word(word: &[u8]) -> u64 {
    u64::from_be_bytes([
        byte_in(word, 0),
        byte_in(word, 1),
        byte_in(word, 2),
        byte_in(word, 3),
        byte_in(word, 4),
        byte_in(word, 5),
        byte_in(word, 6),
        byte_in(word, 7),
    ])
}

/// The one's-complement sum of two 64-bit words: their sum with the carry
/// added back.
#[inline]
const fn add_wide(sum: u64, word: u64) -> u64 {
    let (total, carry) = sum.overflowing_add(word);
    if carry { total + 1 } else { total }
}

/// The one's-complement sum of two words: their sum with the carry added back.
#[inline]
const fn add(sum: u16, word: u16) -> u16 {
    let (total, carry) = sum.overflowing_add(word);
    if carry { total + 1 } else { total }
}

/// Folds every carry above 16 bits back in, as RFC 1071 section 4.1 does.
#[inline]
const fn fold_to_16(mut sum: u64) -> u16 {
    while sum >> 16 != 0 {
        sum = (sum & 0xffff) + (sum >> 16);
    }
    sum as u16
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
