//! Unsigned LEB128 integers with caller-owned input and output, and zigzag transforms.

/// Reads an unsigned varint with byte and value bounds, preserving input errors.
///
/// Accepts encodings longer than necessary. Calls `next` at most
/// `max_bytes.min(10)` times and stops at the first byte without a continuation
/// bit. Returns `overflow` if the encoding exceeds either bound. Bytes already
/// read are not rolled back on error.
#[inline]
pub fn decode_with<E>(
    mut next: impl FnMut() -> Result<u8, E>,
    max_bytes: usize,
    max: u64,
    overflow: E,
) -> Result<u64, E> {
    let mut value = 0u64;
    for i in 0..max_bytes.min(10) {
        let byte = next()?;
        if i == 9 && byte > 1 {
            return Err(overflow);
        }
        value |= u64::from(byte & 0x7f) << (7 * i);
        if byte & 0x80 == 0 {
            return if value <= max {
                Ok(value)
            } else {
                Err(overflow)
            };
        }
    }
    Err(overflow)
}

/// Emits an unsigned varint in its shortest form, one byte at a time.
#[inline]
pub fn encode_with(mut value: u64, mut emit: impl FnMut(u8)) {
    while value >= 0x80 {
        emit((value as u8 & 0x7f) | 0x80);
        value >>= 7;
    }
    emit(value as u8);
}

/// Maps a signed 64-bit number onto an unsigned one, so that small
/// negative numbers make short varints: 0, -1, 1, -2 become 0, 1, 2, 3.
pub fn zigzag_encode64(v: i64) -> u64 {
    ((v << 1) ^ (v >> 63)) as u64
}

/// Undoes [`zigzag_encode64`].
pub fn zigzag_decode64(v: u64) -> i64 {
    ((v >> 1) as i64) ^ -((v & 1) as i64)
}

/// Maps a signed 32-bit number onto an unsigned one, as `sint32` fields do.
pub fn zigzag_encode32(v: i32) -> u32 {
    ((v << 1) ^ (v >> 31)) as u32
}

/// Undoes [`zigzag_encode32`].
pub fn zigzag_decode32(v: u32) -> i32 {
    ((v >> 1) as i32) ^ -((v & 1) as i32)
}

