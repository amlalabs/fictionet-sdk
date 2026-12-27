//! The containers a router works on.

mod borrowed;

mod sealed {
    pub trait Sealed {}
}

/// A container a router takes: an array, a borrowed slice or a `Vec`. No
/// other type is one, and no program names this trait.
pub trait Room: sealed::Sealed {
    /// What it holds.
    type Item;
    /// All it holds.
    fn all(&self) -> &[Self::Item];
    /// All it holds, to change.
    fn all_mut(&mut self) -> &mut [Self::Item];
}

impl<T, const N: usize> sealed::Sealed for [T; N] {}
impl<T, const N: usize> Room for [T; N] {
    type Item = T;
    fn all(&self) -> &[T] {
        self
    }
    fn all_mut(&mut self) -> &mut [T] {
        self
    }
}

#[cfg(feature = "alloc")]
impl<T> sealed::Sealed for alloc::vec::Vec<T> {}
#[cfg(feature = "alloc")]
impl<T> Room for alloc::vec::Vec<T> {
    type Item = T;
    fn all(&self) -> &[T] {
        self
    }
    fn all_mut(&mut self) -> &mut [T] {
        self
    }
}
