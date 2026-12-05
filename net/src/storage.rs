//! Storage the caller hands in: a borrowed slice or, with the `alloc`
//! feature, an owned vector.
//!
//! Matches smoltcp's `ManagedSlice`, so `SocketBuffer::new(vec![0; 1024])`
//! and `SocketBuffer::new(&mut array[..])` both work.

#[cfg(feature = "alloc")]
use alloc::vec::Vec;

/// A slice the caller hands in for as long as `'a`, or a vector the caller
/// gives away when `alloc` is enabled.
#[derive(Debug)]
pub enum ManagedSlice<'a, T> {
    /// Borrowed storage.
    Borrowed(&'a mut [T]),
    /// Owned storage.
    #[cfg(feature = "alloc")]
    Owned(Vec<T>),
}

impl<'a, T: 'a> From<&'a mut [T]> for ManagedSlice<'a, T> {
    #[inline]
    fn from(slice: &'a mut [T]) -> Self {
        Self::Borrowed(slice)
    }
}

impl<'a, T: 'a, const N: usize> From<&'a mut [T; N]> for ManagedSlice<'a, T> {
    #[inline]
    fn from(array: &'a mut [T; N]) -> Self {
        Self::Borrowed(&mut array[..])
    }
}

#[cfg(feature = "alloc")]
impl<T> From<Vec<T>> for ManagedSlice<'_, T> {
    #[inline]
    fn from(vec: Vec<T>) -> Self {
        Self::Owned(vec)
    }
}

impl<T> AsRef<[T]> for ManagedSlice<'_, T> {
    #[inline]
    fn as_ref(&self) -> &[T] {
        match self {
            Self::Borrowed(slice) => slice,
            #[cfg(feature = "alloc")]
            Self::Owned(vec) => vec,
        }
    }
}

impl<T> AsMut<[T]> for ManagedSlice<'_, T> {
    #[inline]
    fn as_mut(&mut self) -> &mut [T] {
        match self {
            Self::Borrowed(slice) => slice,
            #[cfg(feature = "alloc")]
            Self::Owned(vec) => vec,
        }
    }
}

impl<T> core::ops::Deref for ManagedSlice<'_, T> {
    type Target = [T];
    fn deref(&self) -> &[T] {
        self.as_ref()
    }
}

impl<T> core::ops::DerefMut for ManagedSlice<'_, T> {
    fn deref_mut(&mut self) -> &mut [T] {
        self.as_mut()
    }
}

/// Copies `dst.len().min(src.len())` octets from the start of `src` into the
/// start of `dst`, returning the count copied. Never panics.
#[inline]
#[deny(
    clippy::indexing_slicing,
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    clippy::unreachable,
    clippy::todo,
    clippy::unimplemented,
    clippy::arithmetic_side_effects,
    clippy::string_slice
)]
pub(crate) fn copy_prefix(dst: &mut [u8], src: &[u8]) -> usize {
    let n = dst.len().min(src.len());
    for (d, s) in dst.iter_mut().zip(src.iter()) {
        *d = *s;
    }
    n
}

/// Copies the first `N` octets of `src` into an array, or `None` when
/// `src.len() < N`. Never panics.
#[cfg(any(feature = "socket-dhcpv4", feature = "socket-dns"))]
#[inline]
#[deny(
    clippy::indexing_slicing,
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    clippy::unreachable,
    clippy::todo,
    clippy::unimplemented,
    clippy::arithmetic_side_effects,
    clippy::string_slice
)]
pub(crate) fn copy_array<const N: usize>(src: &[u8]) -> Option<[u8; N]> {
    src.get(..N).and_then(|head| head.try_into().ok())
}

/// Moves `buf[from..end]` down to `buf[dst_start..]` when
/// `dst_start < from <= end <= buf.len()`. Leaves `buf` unchanged if any
/// bound is out of order or out of range. Never panics.
#[inline]
#[deny(
    clippy::indexing_slicing,
    clippy::unwrap_used,
    clippy::expect_used,
    clippy::panic,
    clippy::unreachable,
    clippy::todo,
    clippy::unimplemented,
    clippy::arithmetic_side_effects,
    clippy::string_slice
)]
pub(crate) fn shift_left<T: Copy>(buf: &mut [T], from: usize, end: usize, dst_start: usize) {
    let end = end.min(buf.len());
    if dst_start >= from || from >= end {
        return;
    }
    let mut dst = dst_start;
    let mut src = from;
    while src < end {
        if let Some(&item) = buf.get(src)
            && let Some(slot) = buf.get_mut(dst)
        {
            *slot = item;
        }
        dst = dst.saturating_add(1);
        src = src.saturating_add(1);
    }
}

#[cfg(kani)]
mod kani_proofs {
    use super::{ManagedSlice, copy_prefix, shift_left};

    #[kani::proof]
    fn kani_managed_slice_borrowed_lawful() {
        let mut backing: [u8; 4] = kani::any();
        let idx: usize = kani::any();
        let other: usize = kani::any();
        let val: u8 = kani::any();
        kani::assume(idx < 4 && other < 4 && idx != other);
        let before_other = backing[other];

        let mut ms = ManagedSlice::from(&mut backing[..]);
        assert!(ms.as_ref().len() == 4);
        assert!(ms.as_mut().len() == 4);
        ms.as_mut()[idx] = val;
        assert!(ms.as_ref()[idx] == val);
        assert!(ms.as_ref()[other] == before_other);
    }

    #[kani::proof]
    #[kani::unwind(9)]
    fn kani_copy_prefix_and_shift_left_no_panic() {
        let mut dst: [u8; 6] = kani::any();
        let src: [u8; 6] = kani::any();
        let dst_len: usize = kani::any();
        let src_len: usize = kani::any();
        kani::assume(dst_len <= 6 && src_len <= 6);
        let copied = copy_prefix(&mut dst[..dst_len], &src[..src_len]);
        assert!(copied == dst_len.min(src_len));
        for i in 0..copied {
            assert!(dst[i] == src[i]);
        }

        let mut buf: [u8; 6] = kani::any();
        let orig = buf;
        let from: usize = kani::any();
        let end: usize = kani::any();
        let dst_start: usize = kani::any();
        shift_left(&mut buf, from, end, dst_start);
        if dst_start < from && from < end && end <= 6 {
            let count = end - from;
            for i in 0..count {
                assert!(buf[dst_start + i] == orig[from + i]);
            }
        }
    }
}
