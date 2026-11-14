//! LEB128 numbers, as protobuf, DWARF and WebAssembly use them: seven bits
//! a byte, least significant first, the top bit set on every byte but the
//! last. Also the zigzag mapping of signed numbers.

use crate::emit::Emit;
use crate::error::Invalid;
use crate::parse::Parse;

/// Reads one unsigned LEB128 number of up to 64 bits.
#[derive(Clone, Copy, Debug)]
pub struct Leb128 {
    pub(crate) most_bytes: u8,
    pub(crate) most: u64,
    pub(crate) value: u64,
    pub(crate) have: u8,
}

impl Leb128 {
    /// A parser at the start of a number of at most `most_bytes` bytes
    /// (never more than ten) and at most the value `most`.
    pub const fn new(most_bytes: u8, most: u64) -> Self {
        Leb128 {
            most_bytes,
            most,
            value: 0,
            have: 0,
        }
    }
}

impl Parse for Leb128 {
    type Out<'a> = u64;

    #[inline]
    fn feed(&mut self, input: &[u8]) -> Result<(usize, Option<u64>), Invalid> {
        const LARGE: Invalid = Invalid("a LEB128 number is above its limit");
        let limit = self.most_bytes.min(10);
        let mut used = 0usize;
        for &byte in input {
            used = used.saturating_add(1);
            if self.have >= limit || (self.have == 9 && byte > 1) {
                return Err(LARGE);
            }
            let digit = u64::from(byte & 0x7f)
                .checked_shl(u32::from(self.have) * 7)
                .ok_or(LARGE)?;
            let value = self.value | digit;
            if byte & 0x80 == 0 {
                self.value = 0;
                self.have = 0;
                return if value <= self.most {
                    Ok((used, Some(value)))
                } else {
                    Err(LARGE)
                };
            }
            self.value = value;
            self.have = self.have.saturating_add(1);
        }
        Ok((used, None))
    }

    fn end(&mut self) -> Result<(), Invalid> {
        if self.have == 0 {
            Ok(())
        } else {
            Err(Invalid("the input ended inside a LEB128 number"))
        }
    }
}

/// Writes one unsigned LEB128 number in its shortest form.
#[derive(Clone, Copy, Debug)]
pub struct PutLeb128 {
    pub(crate) value: u64,
    pub(crate) done: bool,
}

impl PutLeb128 {
    /// An emitter with all of `value` left to write.
    pub const fn new(value: u64) -> Self {
        PutLeb128 { value, done: false }
    }
}

impl Emit for PutLeb128 {
    #[inline]
    fn emit(&mut self, out: &mut [u8]) -> (usize, bool) {
        let mut written = 0usize;
        for slot in out {
            if self.done {
                break;
            }
            if self.value >= 0x80 {
                *slot = self.value as u8 | 0x80;
                self.value >>= 7;
            } else {
                *slot = self.value as u8;
                self.done = true;
            }
            written = written.saturating_add(1);
        }
        (written, self.done)
    }
}

/// Maps a signed 64-bit number to an unsigned one, so that numbers near
/// zero of either sign are small.
pub const fn zigzag_encode64(value: i64) -> u64 {
    ((value << 1) ^ (value >> 63)) as u64
}

/// The signed number that [`zigzag_encode64`] mapped to `value`.
pub const fn zigzag_decode64(value: u64) -> i64 {
    ((value >> 1) as i64) ^ -((value & 1) as i64)
}

/// Maps a signed 32-bit number to an unsigned one, so that numbers near
/// zero of either sign are small.
pub const fn zigzag_encode32(value: i32) -> u32 {
    ((value << 1) ^ (value >> 31)) as u32
}

/// The signed number that [`zigzag_encode32`] mapped to `value`.
pub const fn zigzag_decode32(value: u32) -> i32 {
    ((value >> 1) as i32) ^ -((value & 1) as i32)
}
