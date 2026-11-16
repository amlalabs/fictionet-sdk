//! Checksums over consecutive bytes, with equivalent byte and word transitions.

use crate::parse::{Bytewise, pull};
use fictionet_core::{Piece, SM, Source, Time};

/// The one's-complement checksum of big-endian words from RFC 1071.
/// A final odd byte is padded only when reading the value.
#[derive(Clone, Copy, Debug)]
pub struct Internet {
    pub(crate) sum: u64,
    pub(crate) odd: Option<u8>,
}

/// Bounds each word loop's accumulator below the width of a machine word.
const BLOCK: usize = 1 << 20;

impl Internet {
    pub const fn new() -> Self {
        Self { sum: 0, odd: None }
    }

    /// Reading the checksum leaves a pending high byte available for pairing.
    #[inline]
    pub fn value(&self) -> u16 {
        let mut sum = fold_to_33(self.sum);
        if let Some(high) = self.odd {
            sum = sum.saturating_add(u64::from(high) << 8);
        }
        while sum >> 16 != 0 {
            sum = (sum & 0xffff).saturating_add(sum >> 16);
        }
        !(sum as u16)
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
            Some(high) => {
                self.sum = fold_to_33(self.sum)
                    .saturating_add(u64::from(u16::from_be_bytes([high, byte])));
            }
            None => self.odd = Some(byte),
        }
    }

    #[inline]
    fn run(&mut self, bytes: &[u8]) -> usize {
        let mut at = 0usize;
        if self.odd.is_some()
            && let Some(&byte) = bytes.first()
        {
            self.byte(byte);
            at = 1;
        }
        let mut sum = fold_to_33(self.sum);
        let mut block = 0usize;
        while let (Some(a), Some(b), Some(c), Some(d)) = (
            bytes.get(at).copied(),
            bytes.get(at.saturating_add(1)).copied(),
            bytes.get(at.saturating_add(2)).copied(),
            bytes.get(at.saturating_add(3)).copied(),
        ) {
            sum = sum.saturating_add(u64::from(u32::from_be_bytes([a, b, c, d])));
            at = at.saturating_add(4);
            block = block.saturating_add(4);
            if block >= BLOCK {
                sum = fold_to_33(sum);
                block = 0;
            }
        }
        self.sum = sum;
        while let Some(byte) = bytes.get(at).copied() {
            self.byte(byte);
            at = at.saturating_add(1);
        }
        at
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
pub fn internet(bytes: &[u8]) -> u16 {
    let mut state = Internet::new();
    state.step(Time(0), &mut Piece::new(bytes));
    state.value()
}

#[inline]
fn fold_to_33(sum: u64) -> u64 {
    (sum & 0xffff_ffff).saturating_add(sum >> 32)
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

    pub const fn new() -> Self {
        Self { state: !0 }
    }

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
        let (words, tail) = bytes.as_chunks::<8>();
        for &[a, b, c, d, e, f, g, h] in words {
            let low = u32::from_le_bytes([a, b, c, d]) ^ state;
            let high = u32::from_le_bytes([e, f, g, h]);
            state = entry(t7, low)
                ^ entry(t6, low >> 8)
                ^ entry(t5, low >> 16)
                ^ entry(t4, low >> 24)
                ^ entry(t3, high)
                ^ entry(t2, high >> 8)
                ^ entry(t1, high >> 16)
                ^ entry(t0, high >> 24);
        }
        self.state = state;
        for &byte in tail {
            self.byte(byte);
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
pub fn crc32(bytes: &[u8]) -> u32 {
    let mut state = Crc32::new();
    state.step(Time(0), &mut Piece::new(bytes));
    state.value()
}

/// The Castagnoli checksum of a complete message.
#[inline]
pub fn crc32c(bytes: &[u8]) -> u32 {
    let mut state = Crc32c::new();
    state.step(Time(0), &mut Piece::new(bytes));
    state.value()
}
