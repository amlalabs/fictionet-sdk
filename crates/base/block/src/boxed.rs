//! One value on its own.

use core::alloc::{AllocError, Allocator};
use core::fmt;
use core::ops::{Deref, DerefMut};

use crate::block::Filling;
use crate::room::One;

/// One value in memory of an allocator, or cut from a [`Region`](crate::Region).
///
/// It is for a value too large to be moved about, such as a table: what is
/// moved is a pointer. Its memory goes back to the allocator when it is
/// dropped.
///
/// ```
/// use std::alloc::Global;
/// use fictionet_block::Boxed;
///
/// let mut squares = Boxed::new([0u32; 100], Global)?;
/// squares[9] = 81;
/// assert_eq!(squares[9], 81);
/// # Ok::<(), std::alloc::AllocError>(())
/// ```
pub struct Boxed<T, A: Allocator>(One<T, A>);

impl<T, A: Allocator> Boxed<T, A> {
    /// `value`, in memory from `allocator`.
    ///
    /// # Errors
    ///
    /// As [`Filling::new`].
    pub fn new(value: T, allocator: A) -> Result<Self, AllocError> {
        Filling::new(1, allocator)?.boxed(value).ok_or(AllocError)
    }
}

impl<T, A: Allocator> Filling<T, A> {
    /// `value` in the first place, and no more values. `None` when there is no
    /// place, or a value is in it already.
    #[must_use]
    pub fn boxed(self, value: T) -> Option<Boxed<T, A>> {
        self.0.one(value).map(Boxed)
    }
}

impl<T, A: Allocator> Deref for Boxed<T, A> {
    type Target = T;

    fn deref(&self) -> &T {
        self.0.get()
    }
}

impl<T, A: Allocator> DerefMut for Boxed<T, A> {
    fn deref_mut(&mut self) -> &mut T {
        self.0.get_mut()
    }
}

impl<U: ?Sized, T: AsRef<U>, A: Allocator> AsRef<U> for Boxed<T, A> {
    fn as_ref(&self) -> &U {
        self.0.get().as_ref()
    }
}

impl<U: ?Sized, T: AsMut<U>, A: Allocator> AsMut<U> for Boxed<T, A> {
    fn as_mut(&mut self) -> &mut U {
        self.0.get_mut().as_mut()
    }
}

impl<T: fmt::Debug, A: Allocator> fmt::Debug for Boxed<T, A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        self.0.get().fmt(f)
    }
}

/// `clone` ends the program when the allocator refuses, as that of a
/// [`Block`](crate::Block) does.
#[cfg(feature = "alloc")]
impl<T: Clone, A: Allocator + Clone> Clone for Boxed<T, A> {
    fn clone(&self) -> Self {
        let Ok(copy) = Self::new(self.0.get().clone(), self.0.allocator().clone()) else {
            alloc::alloc::handle_alloc_error(core::alloc::Layout::new::<T>())
        };
        copy
    }
}
