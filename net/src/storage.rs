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

#[cfg(kani)]
mod kani_proofs {
    use super::ManagedSlice;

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
}
