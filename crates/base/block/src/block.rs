//! The two types a program holds: [`Filling`], then [`Block`].

use core::alloc::{AllocError, Allocator};
use core::fmt;
use core::ops::{Deref, DerefMut};

use crate::region::{Borrowed, Region};
use crate::room::{Room, Values};

/// Room for a fixed number of values, which are put in one by one.
///
/// [`full`](Self::full) makes it a [`Block`] once every place has its value.
pub struct Filling<T, A: Allocator>(pub(crate) Room<T, A>);

impl<T, A: Allocator> Filling<T, A> {
    /// Room for `places` values from `allocator`.
    ///
    /// No places, or values that take no memory, ask the allocator nothing.
    ///
    /// # Errors
    ///
    /// The allocator refused, or the values would take more than
    /// `isize::MAX` octets.
    pub fn new(places: usize, allocator: A) -> Result<Self, AllocError> {
        match Room::new(places, allocator) {
            Ok(room) => Ok(Self(room)),
            Err(refused) => Err(refused),
        }
    }

    /// How many octets of a [`Region`] are always enough for `places` values,
    /// wherever they lie: the values, and what aligning them can take. `None`
    /// when no memory is that large.
    #[must_use]
    pub const fn octets_for(places: usize) -> Option<usize> {
        Room::<T, A>::octets_for(places)
    }

    /// How many values are in.
    #[must_use]
    pub const fn len(&self) -> usize {
        self.0.len()
    }

    /// Whether no value is in yet.
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Puts `value` in the next place.
    ///
    /// # Errors
    ///
    /// Every place has a value already: `value` comes back.
    pub const fn push(&mut self, value: T) -> Result<(), T> {
        self.0.push(value)
    }

    /// The block, with `value` in every place that has none yet.
    #[must_use]
    pub fn repeat(mut self, value: T) -> Block<T, A>
    where
        T: Clone,
    {
        if let Some(last) = self.0.places().checked_sub(1) {
            // The compiler sees that no push is refused, and writes many places
            // at a time.
            while self.len() < last {
                _ = self.push(value.clone());
            }
        }
        // The last place takes `value` itself. Without a place it is dropped.
        _ = self.push(value);
        Block(self.0.close())
    }

    /// The block, once every place has a value.
    ///
    /// # Errors
    ///
    /// A place is still empty: the filling comes back as it was.
    pub fn full(self) -> Result<Block<T, A>, Self> {
        if self.len() == self.0.places() {
            Ok(Block(self.0.close()))
        } else {
            Err(self)
        }
    }
}

impl<'a, T> Filling<T, Borrowed<'a>> {
    /// Room for `places` values from the front of `region`. `None`, and the
    /// region as it was, when too few octets are left in it. That never happens
    /// while [`octets_for`](Self::octets_for) of them are left.
    #[must_use]
    pub fn cut(places: usize, region: &mut Region<'a>) -> Option<Self> {
        Room::cut(places, region).map(Self)
    }
}

impl<T, A: Allocator> fmt::Debug for Filling<T, A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Filling")
            .field("len", &self.len())
            .field("places", &self.0.places())
            .finish()
    }
}

/// A fixed number of values in memory of an allocator.
///
/// It reads and writes as a slice. Its memory goes back to the allocator when
/// it is dropped.
pub struct Block<T, A: Allocator>(pub(crate) Values<T, A>);

impl<T, A: Allocator> Block<T, A> {
    /// `places` times `value`, in memory from `allocator`.
    ///
    /// # Errors
    ///
    /// As [`Filling::new`]. `value` is not cloned then.
    pub fn repeat(value: T, places: usize, allocator: A) -> Result<Self, AllocError>
    where
        T: Clone,
    {
        Ok(Filling::new(places, allocator)?.repeat(value))
    }
}

impl<T, A: Allocator> Deref for Block<T, A> {
    type Target = [T];

    fn deref(&self) -> &[T] {
        self.0.get()
    }
}

impl<T, A: Allocator> DerefMut for Block<T, A> {
    fn deref_mut(&mut self) -> &mut [T] {
        self.0.get_mut()
    }
}

impl<T, A: Allocator> AsRef<[T]> for Block<T, A> {
    fn as_ref(&self) -> &[T] {
        self.0.get()
    }
}

impl<T, A: Allocator> AsMut<[T]> for Block<T, A> {
    fn as_mut(&mut self) -> &mut [T] {
        self.0.get_mut()
    }
}

impl<T: fmt::Debug, A: Allocator> fmt::Debug for Block<T, A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(&**self, f)
    }
}

/// `clone` asks the allocator for memory of its own and has no way to say
/// that it was refused. It then ends the program through
/// [`handle_alloc_error`](alloc::alloc::handle_alloc_error), as the `clone`
/// of a `Vec` does.
#[cfg(feature = "alloc")]
impl<T: Clone, A: Allocator + Clone> Clone for Block<T, A> {
    fn clone(&self) -> Self {
        let Ok(mut room) = Room::new(self.len(), self.0.allocator().clone()) else {
            alloc::alloc::handle_alloc_error(core::alloc::Layout::for_value(&**self))
        };
        for value in &**self {
            _ = room.push(value.clone());
        }
        Self(room.close())
    }
}
