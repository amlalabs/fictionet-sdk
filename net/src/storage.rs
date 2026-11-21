//! Storage the caller hands in: a borrowed slice or an owned vector, as
//! smoltcp's `ManagedSlice` has it, so `SocketBuffer::new(vec![0; 1024])`
//! and `SocketBuffer::new(&mut array[..])` both work.

/// A slice the caller hands in for as long as `'a`, or a vector the caller
/// gives away.
#[derive(Debug)]
pub enum ManagedSlice<'a, T> {
    /// Borrowed storage.
    Borrowed(&'a mut [T]),
    /// Owned storage.
    Owned(Vec<T>),
}

impl<'a, T: 'a> From<&'a mut [T]> for ManagedSlice<'a, T> {
    fn from(slice: &'a mut [T]) -> Self {
        Self::Borrowed(slice)
    }
}

impl<'a, T: 'a, const N: usize> From<&'a mut [T; N]> for ManagedSlice<'a, T> {
    fn from(array: &'a mut [T; N]) -> Self {
        Self::Borrowed(&mut array[..])
    }
}

impl<T> From<Vec<T>> for ManagedSlice<'_, T> {
    fn from(vec: Vec<T>) -> Self {
        Self::Owned(vec)
    }
}

impl<T> AsRef<[T]> for ManagedSlice<'_, T> {
    fn as_ref(&self) -> &[T] {
        match self {
            Self::Borrowed(slice) => slice,
            Self::Owned(vec) => vec,
        }
    }
}

impl<T> AsMut<[T]> for ManagedSlice<'_, T> {
    fn as_mut(&mut self) -> &mut [T] {
        match self {
            Self::Borrowed(slice) => slice,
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
