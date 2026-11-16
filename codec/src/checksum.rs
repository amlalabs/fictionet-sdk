//! Checksums, each a state that is fed the bytes it covers.
//!
//! The bytes may be fed in any number of pieces, cut at any byte: the value
//! is the same as for one piece. The protocol chooses which bytes to cover.

/// The Internet checksum (RFC 1071): the one's-complement sum of 16-bit
/// big-endian words, as IPv4, ICMP, UDP and TCP use it.
#[derive(Clone, Copy, Debug)]
pub struct Internet {
    pub(crate) sum: u64,
    pub(crate) odd: Option<u8>,
}

/// The most bytes summed between folds. Words of four bytes, each below
/// 2^32, added to a sum below 2^33, then stay far below 2^64.
const BLOCK: usize = 1 << 20;

impl Internet {
    /// A state that has been fed nothing.
    pub const fn new() -> Self {
        Internet { sum: 0, odd: None }
    }

    /// Covers `data`, which follows the bytes already fed.
    #[inline]
    pub fn feed(&mut self, data: &[u8]) {
        let mut at = 0usize;
        if let Some(high) = self.odd {
            let Some(&low) = data.first() else {
                return;
            };
            self.sum =
                fold_to_33(self.sum).saturating_add(u64::from(u16::from_be_bytes([high, low])));
            self.odd = None;
            at = 1;
        }
        let mut sum = fold_to_33(self.sum);
        let mut block = 0usize;
        while data.len().saturating_sub(at) >= 4 {
            let word = u32::from_be_bytes([
                byte_at(data, at),
                byte_at(data, at.saturating_add(1)),
                byte_at(data, at.saturating_add(2)),
                byte_at(data, at.saturating_add(3)),
            ]);
            sum = sum.saturating_add(u64::from(word));
            at = at.saturating_add(4);
            block = block.saturating_add(4);
            if block >= BLOCK {
                sum = fold_to_33(sum);
                block = 0;
            }
        }
        if data.len().saturating_sub(at) >= 2 {
            sum = sum.saturating_add(u64::from(u16::from_be_bytes([
                byte_at(data, at),
                byte_at(data, at.saturating_add(1)),
            ])));
            at = at.saturating_add(2);
        }
        self.odd = data.get(at).copied();
        self.sum = sum;
    }

    /// The checksum of the bytes fed so far. An odd last byte counts as the
    /// high half of a word. Over bytes that hold their own correct
    /// checksum, the value is zero.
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

/// The Internet checksum of one slice.
#[inline]
pub fn internet(data: &[u8]) -> u16 {
    let mut state = Internet::new();
    state.feed(data);
    state.value()
}

/// Folds a sum to at most 33 bits. The sum stays the same modulo 2^16 - 1,
/// since 2^32 is 1 there.
#[inline]
fn fold_to_33(sum: u64) -> u64 {
    (sum & 0xffff_ffff).saturating_add(sum >> 32)
}

/// A 32-bit cyclic redundancy check with the reflected polynomial `POLY`,
/// starting from all ones and inverted at the end.
#[derive(Clone, Copy, Debug)]
pub struct Crc<const POLY: u32> {
    pub(crate) state: u32,
}

/// CRC-32 with the IEEE 802.3 polynomial, as Ethernet, gzip and PNG use it.
pub type Crc32 = Crc<0xedb8_8320>;

/// CRC-32C with the Castagnoli polynomial, as SCTP and iSCSI use it.
pub type Crc32c = Crc<0x82f6_3b78>;

impl<const POLY: u32> Crc<POLY> {
    /// Eight tables, so that eight bytes are folded in at a time. Table
    /// `k` holds, for each byte, the check of that byte followed by `k`
    /// zero bytes.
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

    /// A state that has been fed nothing.
    pub const fn new() -> Self {
        Crc { state: !0 }
    }

    /// Covers `data`, which follows the bytes already fed.
    #[inline]
    pub fn feed(&mut self, data: &[u8]) {
        let [t0, t1, t2, t3, t4, t5, t6, t7] = &Self::TABLES;
        let mut state = self.state;
        let (eights, tail) = data.as_chunks::<8>();
        for &[a, b, c, d, e, f, g, h] in eights {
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
        for &byte in tail {
            state = entry(t0, state ^ u32::from(byte)) ^ (state >> 8);
        }
        self.state = state;
    }

    /// The check of the bytes fed so far.
    #[inline]
    pub const fn value(&self) -> u32 {
        !self.state
    }
}

impl<const POLY: u32> Default for Crc<POLY> {
    fn default() -> Self {
        Self::new()
    }
}

/// The table entry for the low byte of `index`.
#[inline]
fn entry(table: &[u32; 256], index: u32) -> u32 {
    match table.get(usize::from(index as u8)) {
        Some(&entry) => entry,
        None => 0,
    }
}

/// The CRC-32 of one slice.
#[inline]
pub fn crc32(data: &[u8]) -> u32 {
    let mut state = Crc32::new();
    state.feed(data);
    state.value()
}

/// The CRC-32C of one slice.
#[inline]
pub fn crc32c(data: &[u8]) -> u32 {
    let mut state = Crc32c::new();
    state.feed(data);
    state.value()
}

fn byte_at(bytes: &[u8], at: usize) -> u8 {
    match bytes.get(at) {
        Some(&byte) => byte,
        None => 0,
    }
}
