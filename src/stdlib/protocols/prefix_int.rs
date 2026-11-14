//! RFC 7541 prefix integers shared by HPACK and QPACK.
//!
//! Use [`Integer`] for a complete wire value. [`read`] and [`write`](fn@write) handle
//! integers inside a larger header block while preserving its prefix bits.

use fictionet::stdlib::codec::Wire;

/// The most bytes read or written for one `u64`, including its prefix byte.
pub const MAX_BYTES: usize = 11;

/// Why an RFC 7541 prefix integer could not be read or written.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// Input ends before the integer is complete.
    Truncated,
    /// Bytes follow a complete integer.
    Trailing,
    /// The value exceeds `u64` or needs more than [`MAX_BYTES`] bytes.
    Overflow,
    /// The prefix width is outside one through eight bits.
    Prefix,
    /// Flags overlap the integer prefix.
    Flags,
}

impl core::fmt::Display for Error {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match self {
            Self::Truncated => "truncated prefix integer",
            Self::Trailing => "trailing prefix integer bytes",
            Self::Overflow => "prefix integer overflow",
            Self::Prefix => "invalid integer prefix width",
            Self::Flags => "flags overlap the integer prefix",
        })
    }
}
impl core::error::Error for Error {}

fn mask(prefix: u8) -> Result<u8, Error> {
    if !matches!(prefix, 1..=8) {
        return Err(Error::Prefix);
    }
    Ok(((1u16 << prefix) - 1) as u8)
}

/// Reads one RFC 7541 section 5.1 integer and returns its value and byte count.
///
/// `prefix` is the number of low bits used in the first byte, from one to eight.
/// Higher flag bits are ignored. Trailing bytes belong to the caller. Nonminimal
/// encodings are accepted within [`MAX_BYTES`]. Refuses invalid widths,
/// truncation, and overflow. Reads at most [`MAX_BYTES`] bytes and allocates none.
///
/// ```
/// use fictionet::stdlib::protocols::prefix_int;
/// assert_eq!(prefix_int::read(&[0x1f, 0x9a, 0x0a, 0xff], 5)?, (1337, 3));
/// # Ok::<(), prefix_int::Error>(())
/// ```
pub fn read(bytes: &[u8], prefix: u8) -> Result<(u64, usize), Error> {
    let mask = u64::from(mask(prefix)?);
    let value = u64::from(*bytes.first().ok_or(Error::Truncated)?) & mask;
    if value < mask {
        return Ok((value, 1));
    }
    continuation(bytes, 0, value)
}

/// Adds continuation byte `i`, counted from zero after the prefix byte, to
/// `value`, and reads on until a byte without the continuation bit. Calls
/// itself at most `MAX_BYTES - 1` times, in tail position.
fn continuation(bytes: &[u8], i: usize, value: u64) -> Result<(u64, usize), Error> {
    if i == MAX_BYTES - 1 {
        return Err(Error::Overflow);
    }
    let shift = 7 * i;
    let byte = *bytes.get(i + 1).ok_or(Error::Truncated)?;
    let low = u64::from(byte & 0x7f);
    if low > (u64::MAX >> shift) {
        return Err(Error::Overflow);
    }
    let value = value.checked_add(low << shift).ok_or(Error::Overflow)?;
    if byte & 0x80 == 0 {
        return Ok((value, i + 2));
    }
    continuation(bytes, i + 1, value)
}

/// Appends an RFC 7541 section 5.1 integer with the given prefix and flags.
///
/// Refuses widths outside one through eight and flags inside the prefix.
/// Leaves `out` unchanged on error. Appends at most [`MAX_BYTES`] bytes.
/// Protocols with a smaller integer limit must check that limit before calling.
pub fn write(out: &mut impl Extend<u8>, prefix: u8, flags: u8, value: u64) -> Result<(), Error> {
    let mask = mask(prefix)?;
    if flags & mask != 0 {
        return Err(Error::Flags);
    }
    let max = u64::from(mask);
    if value < max {
        out.extend([flags | value as u8]);
        return Ok(());
    }
    out.extend([flags | mask]);
    let mut rest = value - max;
    while rest >= 128 {
        out.extend([(rest & 127) as u8 | 128]);
        rest >>= 7;
    }
    out.extend([rest as u8]);
    Ok(())
}

/// How many bytes [`write`] appends for `value` behind a `prefix`-bit
/// prefix, without writing them. A width outside one through eight is
/// read as eight, the shortest form; [`write`] refuses it.
pub fn len(prefix: u8, value: u64) -> usize {
    let max = mask(prefix).map_or(u64::from(u8::MAX), u64::from);
    if value < max {
        return 1;
    }
    let mut rest = value - max;
    let mut n = 2;
    while rest >= 128 {
        rest >>= 7;
        n += 1;
    }
    n
}

/// An RFC 7541 integer with a prefix width from one to eight bits.
///
/// This shared wire form accepts all `u64` values. Enclosing protocols apply
/// their own limits. HPACK and QPACK use the same prefix representation.
///
/// ```
/// use fictionet::stdlib::{codec::Wire, protocols::prefix_int::Integer};
/// let integer = Integer::<5> { flags: 0x20, value: 1337 };
/// let bytes = integer.to_bytes()?;
/// assert_eq!(bytes, [0x3f, 0x9a, 0x0a]);
/// assert_eq!(Integer::<5>::parse(&bytes)?, integer);
/// # Ok::<(), fictionet::stdlib::protocols::prefix_int::Error>(())
/// ```
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Integer<const PREFIX: u8> {
    /// Bits above the integer prefix.
    pub flags: u8,
    /// The unsigned integer. Protocol limits are checked by the enclosing format.
    pub value: u64,
}

impl<const PREFIX: u8> Wire for Integer<PREFIX> {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads exactly one integer. Refuses invalid widths, overflow, truncation,
    /// and trailing bytes. Preserves the flags above the prefix.
    fn parse(bytes: &[u8]) -> Result<Self, Error> {
        let (value, used) = read(bytes, PREFIX)?;
        if used != bytes.len() {
            return Err(Error::Trailing);
        }
        Ok(Self {
            flags: bytes.first().copied().ok_or(Error::Truncated)? & !mask(PREFIX)?,
            value,
        })
    }

    /// Appends one integer. Refuses invalid widths and flags inside the prefix.
    /// Leaves `out` unchanged on error.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        write(out, PREFIX, self.flags, self.value)
    }
}


