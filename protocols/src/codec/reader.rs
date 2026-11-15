//! Checked reads from a byte slice.

use core::fmt;

/// Reads a 2-byte big-endian integer at `at`.
/// Returns `None` if the full value is unavailable, including offset overflow.
#[inline]
pub fn be16(bytes: &[u8], at: usize) -> Option<u16> {
    let end = at.checked_add(2)?;
    Some(u16::from_be_bytes(bytes.get(at..end)?.try_into().ok()?))
}

/// Reads a 3-byte big-endian integer at `at`.
/// Returns `None` if the full value is unavailable, including offset overflow.
#[inline]
pub fn be24(bytes: &[u8], at: usize) -> Option<u32> {
    let end = at.checked_add(3)?;
    let &[a, b, c] = bytes.get(at..end)? else {
        return None;
    };
    Some(u32::from_be_bytes([0, a, b, c]))
}

/// Reads a 4-byte big-endian integer at `at`.
/// Returns `None` if the full value is unavailable, including offset overflow.
#[inline]
pub fn be32(bytes: &[u8], at: usize) -> Option<u32> {
    let end = at.checked_add(4)?;
    Some(u32::from_be_bytes(bytes.get(at..end)?.try_into().ok()?))
}

/// Reads a 2-byte little-endian integer at `at`.
/// Returns `None` if the full value is unavailable, including offset overflow.
#[inline]
pub fn le16(bytes: &[u8], at: usize) -> Option<u16> {
    let end = at.checked_add(2)?;
    Some(u16::from_le_bytes(bytes.get(at..end)?.try_into().ok()?))
}

/// Reads a 3-byte little-endian integer at `at`.
/// Returns `None` if the full value is unavailable, including offset overflow.
#[inline]
pub fn le24(bytes: &[u8], at: usize) -> Option<u32> {
    let end = at.checked_add(3)?;
    let &[a, b, c] = bytes.get(at..end)? else {
        return None;
    };
    Some(u32::from_le_bytes([a, b, c, 0]))
}

/// Reads a 4-byte little-endian integer at `at`.
/// Returns `None` if the full value is unavailable, including offset overflow.
#[inline]
pub fn le32(bytes: &[u8], at: usize) -> Option<u32> {
    let end = at.checked_add(4)?;
    Some(u32::from_le_bytes(bytes.get(at..end)?.try_into().ok()?))
}

/// Reads an 8-byte big-endian integer at `at`.
/// Returns `None` if the full value is unavailable, including offset overflow.
#[inline]
pub fn be64(bytes: &[u8], at: usize) -> Option<u64> {
    let end = at.checked_add(8)?;
    Some(u64::from_be_bytes(bytes.get(at..end)?.try_into().ok()?))
}

/// Reads an 8-byte little-endian integer at `at`.
/// Returns `None` if the full value is unavailable, including offset overflow.
#[inline]
pub fn le64(bytes: &[u8], at: usize) -> Option<u64> {
    let end = at.checked_add(8)?;
    Some(u64::from_le_bytes(bytes.get(at..end)?.try_into().ok()?))
}

/// Input ended inside a value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Truncated;

impl fmt::Display for Truncated {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str("input ended inside a value")
    }
}
impl core::error::Error for Truncated {}

/// The number of unread bytes after a value.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Trailing(pub usize);

impl fmt::Display for Trailing {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{} unread bytes after a value", self.0)
    }
}
impl core::error::Error for Trailing {}

/// A checked byte cursor.
///
/// Failed reads leave its position unchanged, except length-prefixed reads:
/// they consume a complete length prefix even when the payload is truncated.
#[derive(Clone, Debug)]
pub struct Reader<'a> {
    bytes: &'a [u8],
    position: usize,
}

macro_rules! numbers {
    ($($ty:ty, $be:ident, $le:ident;)*) => {$ (
        #[doc = concat!("Consumes a ", stringify!($ty), " in big-endian order.")]
        #[inline]
        pub fn $be(&mut self) -> Result<$ty, Truncated> {
            self.array().map(<$ty>::from_be_bytes)
        }

        #[doc = concat!("Consumes a ", stringify!($ty), " in little-endian order.")]
        #[inline]
        pub fn $le(&mut self) -> Result<$ty, Truncated> {
            self.array().map(<$ty>::from_le_bytes)
        }
    )*};
}

impl<'a> Reader<'a> {
    /// Starts at the first byte of `bytes`.
    #[inline]
    pub fn new(bytes: &'a [u8]) -> Self {
        Self { bytes, position: 0 }
    }

    /// Returns the number of unread bytes.
    #[inline]
    pub fn remaining(&self) -> usize {
        self.bytes.len() - self.position
    }

    /// Returns the number of bytes consumed.
    #[inline]
    pub fn position(&self) -> usize {
        self.position
    }

    /// Reports whether every byte has been consumed.
    #[inline]
    pub fn is_empty(&self) -> bool {
        self.remaining() == 0
    }

    /// Returns the next byte without consuming it.
    #[inline]
    pub fn peek_u8(&self) -> Option<u8> {
        self.bytes.get(self.position).copied()
    }

    /// Consumes `n` bytes or leaves the position unchanged on truncation.
    #[inline]
    pub fn take(&mut self, n: usize) -> Result<&'a [u8], Truncated> {
        if n > self.remaining() {
            return Err(Truncated);
        }
        let start = self.position;
        self.position += n;
        Ok(&self.bytes[start..self.position])
    }

    /// Borrows a byte slice preceded by its one-byte length (at most 255).
    ///
    /// The returned slice excludes the prefix and may be empty. A missing
    /// prefix returns [`Truncated`] without moving the cursor. A short payload
    /// returns [`Truncated`] after consuming only the prefix. Field validation
    /// and smaller limits belong to the caller.
    ///
    /// ```
    /// use fictionet_protocols::codec::{Reader, Truncated};
    ///
    /// let mut r = Reader::new(b"\x02hi\x00\x03x");
    /// assert_eq!(r.length_prefixed_u8()?, b"hi");
    /// assert_eq!(r.length_prefixed_u8()?, b"");
    /// assert_eq!(r.length_prefixed_u8(), Err(Truncated));
    /// assert_eq!(r.position(), 5);
    /// assert_eq!(r.rest(), b"x");
    /// # Ok::<(), Truncated>(())
    /// ```
    #[inline]
    pub fn length_prefixed_u8(&mut self) -> Result<&'a [u8], Truncated> {
        let len = usize::from(self.u8()?);
        self.take(len)
    }

    /// Borrows a byte slice preceded by its big-endian u16 length (at most 65535).
    ///
    /// The returned slice excludes the prefix and may be empty. An incomplete
    /// prefix returns [`Truncated`] without moving the cursor. A short payload
    /// returns [`Truncated`] after consuming only the prefix. Field validation
    /// and smaller limits belong to the caller.
    ///
    /// ```
    /// use fictionet_protocols::codec::{Reader, Truncated};
    ///
    /// let mut r = Reader::new(b"\x00\x02hi\x00\x00\x00\x03x");
    /// assert_eq!(r.length_prefixed_u16_be()?, b"hi");
    /// assert_eq!(r.length_prefixed_u16_be()?, b"");
    /// assert_eq!(r.length_prefixed_u16_be(), Err(Truncated));
    /// assert_eq!(r.position(), 8);
    /// assert_eq!(r.rest(), b"x");
    /// # Ok::<(), Truncated>(())
    /// ```
    #[inline]
    pub fn length_prefixed_u16_be(&mut self) -> Result<&'a [u8], Truncated> {
        let len = usize::from(self.u16_be()?);
        self.take(len)
    }

    /// Consumes a big-endian u16 tag, u16 length and borrowed body.
    ///
    /// The body excludes the header and may contain zero to 65535 bytes.
    /// Returns [`Truncated`] without moving the cursor if any part is missing.
    /// Tag validation, smaller limits and error translation belong to the caller.
    ///
    /// ```
    /// use fictionet_protocols::codec::{Reader, Truncated};
    ///
    /// let mut r = Reader::new(b"\x00\x07\x00\x02hi\x00\x08\x00\x01");
    /// assert_eq!(r.tlv_u16_be()?, (7, &b"hi"[..]));
    /// assert_eq!(r.tlv_u16_be(), Err(Truncated));
    /// assert_eq!(r.position(), 6);
    /// # Ok::<(), Truncated>(())
    /// ```
    #[inline]
    pub fn tlv_u16_be(&mut self) -> Result<(u16, &'a [u8]), Truncated> {
        let mut next = self.clone();
        let tag = next.u16_be()?;
        let body = next.length_prefixed_u16_be()?;
        self.position = next.position;
        Ok((tag, body))
    }

    /// Borrows the bytes before the next NUL and consumes the terminator.
    ///
    /// Searches all unread bytes. Returns [`Truncated`] without moving the
    /// cursor if no NUL is present. The returned slice excludes the NUL and
    /// may be empty. Text validation and field limits belong to the caller.
    ///
    /// ```
    /// use fictionet_protocols::codec::{Reader, Truncated};
    ///
    /// let mut r = Reader::new(b"\0one\0two\0tail");
    /// assert_eq!(r.nul_bytes()?, b"");
    /// assert_eq!(r.nul_bytes()?, b"one");
    /// assert_eq!(r.nul_bytes()?, b"two");
    /// assert_eq!(r.position(), 9);
    /// assert_eq!(r.nul_bytes(), Err(Truncated));
    /// assert_eq!(r.position(), 9);
    /// assert_eq!(r.rest(), b"tail");
    /// # Ok::<(), Truncated>(())
    /// ```
    #[inline]
    pub fn nul_bytes(&mut self) -> Result<&'a [u8], Truncated> {
        let rest = &self.bytes[self.position..];
        let end = rest.iter().position(|&b| b == 0).ok_or(Truncated)?;
        self.position += end + 1;
        Ok(&rest[..end])
    }

    /// Skips `n` bytes or leaves the position unchanged on truncation.
    #[inline]
    pub fn skip(&mut self, n: usize) -> Result<(), Truncated> {
        self.take(n).map(|_| ())
    }

    /// Consumes an array of `N` bytes.
    #[inline]
    pub fn array<const N: usize>(&mut self) -> Result<[u8; N], Truncated> {
        let mut out = [0; N];
        out.copy_from_slice(self.take(N)?);
        Ok(out)
    }

    /// Consumes one byte.
    #[inline]
    pub fn u8(&mut self) -> Result<u8, Truncated> {
        Ok(self.take(1)?[0])
    }

    numbers! {
        u16, u16_be, u16_le;
        u32, u32_be, u32_le;
        u64, u64_be, u64_le;
        i16, i16_be, i16_le;
        i32, i32_be, i32_le;
        i64, i64_be, i64_le;
        f64, f64_be, f64_le;
    }

    /// Consumes a signed byte.
    #[inline]
    pub fn i8(&mut self) -> Result<i8, Truncated> {
        self.u8().map(|b| b as i8)
    }

    /// Consumes a three-byte integer in big-endian order.
    #[inline]
    pub fn u24_be(&mut self) -> Result<u32, Truncated> {
        let [a, b, c] = self.array()?;
        Ok(u32::from_be_bytes([0, a, b, c]))
    }

    /// Consumes a three-byte integer in little-endian order.
    #[inline]
    pub fn u24_le(&mut self) -> Result<u32, Truncated> {
        let [a, b, c] = self.array()?;
        Ok(u32::from_le_bytes([a, b, c, 0]))
    }

    /// Consumes and returns every unread byte.
    #[inline]
    pub fn rest(&mut self) -> &'a [u8] {
        let out = &self.bytes[self.position..];
        self.position = self.bytes.len();
        out
    }

    /// Checks that no unread bytes remain.
    #[inline]
    pub fn finish(&self) -> Result<(), Trailing> {
        if self.is_empty() {
            Ok(())
        } else {
            Err(Trailing(self.remaining()))
        }
    }
}

