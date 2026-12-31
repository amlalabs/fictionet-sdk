//! The pointers a C call passes, checked once at the start of the call:
//! a null one the call needs is refused with `FNET_ERR_NULL` before
//! anything changes.

use crate::error::Code;

/// The value at `p`, copied.
///
/// # Safety
///
/// `p` is null or valid for reads of a `T`.
pub const unsafe fn value<T: Copy>(p: *const T) -> Result<T, Code> {
    if p.is_null() {
        return Err(Code::Null);
    }
    // SAFETY: not null, and by the contract valid for reads.
    Ok(unsafe { p.read() })
}

/// The value at `p`, copied, or `None` for null.
///
/// # Safety
///
/// As [`value`].
pub const unsafe fn optional<T: Copy>(p: *const T) -> Option<T> {
    if p.is_null() {
        return None;
    }
    // SAFETY: not null, and by the contract valid for reads.
    Some(unsafe { p.read() })
}

/// A Rust slice spans at most `isize::MAX` octets, even for a C array
/// whose element count fits in `size_t`.
pub const fn fits<T>(n: usize) -> bool {
    n.saturating_mul(size_of::<T>()) <= isize::MAX as usize
}

/// The `n` values at `p`; null is the empty slice when `n` is zero.
///
/// # Safety
///
/// `p` is null or valid for reads of `n` values of `T`, which nothing
/// writes during the call.
pub unsafe fn slice<'a, T>(p: *const T, n: usize) -> Result<&'a [T], Code> {
    if p.is_null() {
        return if n == 0 { Ok(&[]) } else { Err(Code::Null) };
    }
    if !fits::<T>(n) {
        return Err(Code::InvalidCount);
    }
    if !p.is_aligned() {
        return Err(Code::Argument);
    }
    // SAFETY: not null, and by the contract valid for reads of `n` values
    // that nothing writes while the slice lives (this call).
    Ok(unsafe { core::slice::from_raw_parts(p, n) })
}

/// The caller's buffer a read copies into: checked when the call starts,
/// written once nothing can refuse the call.
pub struct Buffer {
    at: *mut u8,
    len: usize,
}

impl Buffer {
    /// The `len` octets at `p`; null is the empty buffer when `len` is zero.
    ///
    /// # Safety
    ///
    /// `p` is null or valid for writes of `len` octets, which nothing else
    /// reads or writes until the call returns.
    pub const unsafe fn new(p: *mut u8, len: usize) -> Result<Self, Code> {
        if p.is_null() && len > 0 {
            return Err(Code::Null);
        }
        if !fits::<u8>(len) {
            return Err(Code::InvalidCount);
        }
        Ok(Self { at: p, len })
    }

    /// How many octets it holds.
    pub const fn len(&self) -> usize {
        self.len
    }

    /// The octets, to write. They become zero: C may not have written them.
    pub const fn open(&mut self) -> &mut [u8] {
        if self.at.is_null() {
            return &mut [];
        }
        // SAFETY: not null, and by `new`'s contract valid for writes of
        // `len` octets, exclusive until the call returns. Writing to them
        // makes them initialized before any read.
        unsafe {
            self.at.write_bytes(0, self.len);
            core::slice::from_raw_parts_mut(self.at, self.len)
        }
    }
}

/// Where a call writes a result: checked not null when the call starts.
pub struct Put<T>(*mut T);

impl<T> Put<T> {
    /// The place `p`.
    ///
    /// # Safety
    ///
    /// `p` is null or valid for writes of a `T` until the call returns.
    pub const unsafe fn new(p: *mut T) -> Result<Self, Code> {
        if p.is_null() {
            Err(Code::Null)
        } else {
            Ok(Self(p))
        }
    }

    /// The place `p`, or `None` for null: a result the caller may skip.
    ///
    /// # Safety
    ///
    /// As [`Self::new`].
    pub const unsafe fn optional(p: *mut T) -> Option<Self> {
        if p.is_null() { None } else { Some(Self(p)) }
    }

    /// Writes `v` there.
    pub const fn put(&self, v: T) {
        // SAFETY: not null (checked when made), and valid for writes until
        // the call returns by `new`'s contract.
        unsafe { self.0.write(v) }
    }
}

/// Writes `v` to `place` if the caller gave one.
pub fn put_optional<T>(place: Option<&Put<T>>, v: T) {
    if let Some(p) = place {
        p.put(v);
    }
}
