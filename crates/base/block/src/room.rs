//! Memory for a number of values, the first of them written: all the unsafe
//! code of the crate.
//!
//! What every function here keeps:
//!
//! - `first` is aligned for `T`. When the places take any octets at all, it
//!   is the start of a block for their layout, which nothing else uses:
//!   `allocator` gave it and has not got it back, or it was cut from octets
//!   that are lent, and `allocator` is `Borrowed`.
//! - `len <= places`, and the first `len` places hold a value each, which the
//!   room owns.

use core::alloc::{AllocError, Allocator, Layout};
use core::ptr::{NonNull, drop_in_place, slice_from_raw_parts_mut};
use core::slice;

mod borrowed;

/// Room for `places` values, the first `len` of them written.
pub struct Room<T, A: Allocator> {
    first: NonNull<T>,
    places: usize,
    len: usize,
    allocator: A,
}

// SAFETY: a room owns its values and its block, as a `Vec` does: nothing
// else has a pointer to either.
unsafe impl<T: Send, A: Allocator + Send> Send for Room<T, A> {}
// SAFETY: a shared room gives out shared references to its values only.
unsafe impl<T: Sync, A: Allocator + Sync> Sync for Room<T, A> {}

impl<T, A: Allocator> Room<T, A> {
    /// Room for `places` values, none written. It is refused when the
    /// allocator refuses it, or when no layout is that large.
    pub fn new(places: usize, allocator: A) -> Result<Self, AllocError> {
        let layout = Layout::array::<T>(places).map_err(|_| AllocError)?;
        let first = if layout.size() == 0 {
            NonNull::dangling()
        } else {
            allocator.allocate(layout)?.cast()
        };
        Ok(Self {
            first,
            places,
            len: 0,
            allocator,
        })
    }

    pub const fn places(&self) -> usize {
        self.places
    }

    /// Writes `value` in the next place, or gives it back when there is none.
    pub const fn push(&mut self, value: T) -> Result<(), T> {
        if self.len == self.places {
            return Err(value);
        }
        // SAFETY: `len < places`, so the place is inside the block, or takes
        // no octets.
        let place = unsafe { self.first.add(self.len) };
        // SAFETY: the place is inside the block and aligned, and holds no
        // value yet.
        unsafe { place.write(value) };
        self.len += 1;
        Ok(())
    }

    /// Room for `places` values, those written as they are. Nothing changes
    /// when the allocator refuses, when no layout is that large, or when
    /// there is as much room already.
    pub fn grow(&mut self, places: usize) -> Result<(), AllocError> {
        if places <= self.places {
            return Ok(());
        }
        let old = Layout::array::<T>(self.places).map_err(|_| AllocError)?;
        let new = Layout::array::<T>(places).map_err(|_| AllocError)?;
        if new.size() != 0 {
            let block = if old.size() == 0 {
                self.allocator.allocate(new)?
            } else {
                // SAFETY: `allocator` gave the block for `old`, and `new` is
                // no smaller. The old block is not used again: `first` is
                // replaced below, or stays valid when this is refused.
                unsafe { self.allocator.grow(self.first.cast(), old, new)? }
            };
            self.first = block.cast();
        }
        self.places = places;
        Ok(())
    }

    /// The room closed, with `value` in the first place and no more. `None`
    /// when there is no place, or a value is written already.
    pub fn one(mut self, value: T) -> Option<One<T, A>> {
        if self.len != 0 || self.push(value).is_err() {
            return None;
        }
        Some(One(self))
    }

    /// How many values are written.
    pub const fn len(&self) -> usize {
        self.len
    }

    /// The values written.
    pub const fn get(&self) -> &[T] {
        // SAFETY: the first `len` places hold a value each, and no one
        // writes to them while `self` is borrowed.
        unsafe { slice::from_raw_parts(self.first.as_ptr(), self.len) }
    }

    /// The values written, to change.
    pub const fn get_mut(&mut self) -> &mut [T] {
        // SAFETY: the first `len` places hold a value each, and no one else
        // reads or writes them while `self` is borrowed for writing.
        unsafe { slice::from_raw_parts_mut(self.first.as_ptr(), self.len) }
    }

    #[cfg(feature = "alloc")]
    pub const fn allocator(&self) -> &A {
        &self.allocator
    }

    /// The values written, in a room that is full.
    ///
    /// # Panics
    ///
    /// A place is still empty.
    pub const fn close(self) -> Values<T, A> {
        assert!(self.len == self.places, "a place is still empty");
        Values(self)
    }
}

/// The values in a room that is closed: one in every place.
pub struct Values<T, A: Allocator>(Room<T, A>);

impl<T, A: Allocator> Values<T, A> {
    pub const fn get(&self) -> &[T] {
        self.0.get()
    }

    pub const fn get_mut(&mut self) -> &mut [T] {
        self.0.get_mut()
    }

    /// The room again, full.
    pub fn open(self) -> Room<T, A> {
        self.0
    }

    #[cfg(feature = "alloc")]
    pub const fn allocator(&self) -> &A {
        self.0.allocator()
    }
}

/// The one value written in a room that is closed: the first.
pub struct One<T, A: Allocator>(Room<T, A>);

impl<T, A: Allocator> One<T, A> {
    pub const fn get(&self) -> &T {
        // SAFETY: the first place holds a value, and no one writes to it while `self` is borrowed.
        unsafe { self.0.first.as_ref() }
    }

    pub const fn get_mut(&mut self) -> &mut T {
        // SAFETY: the first place holds a value, and no one else reads or
        // writes it while `self` is borrowed for writing.
        unsafe { self.0.first.as_mut() }
    }

    #[cfg(feature = "alloc")]
    pub const fn allocator(&self) -> &A {
        &self.0.allocator
    }
}

impl<T, A: Allocator> Drop for Room<T, A> {
    fn drop(&mut self) {
        /// Gives the block back, also when dropping a value panics.
        struct GiveBack<'a, T, A: Allocator>(&'a Room<T, A>);
        impl<T, A: Allocator> Drop for GiveBack<'_, T, A> {
            fn drop(&mut self) {
                // The room was made with the same layout, so there is one.
                if let Ok(layout) = Layout::array::<T>(self.0.places)
                    && layout.size() != 0
                {
                    // SAFETY: `allocator` gave the block for this layout, and
                    // it goes back here only; or it is `Borrowed`, which does
                    // nothing with a block.
                    unsafe { self.0.allocator.deallocate(self.0.first.cast(), layout) };
                }
            }
        }

        let values = slice_from_raw_parts_mut(self.first.as_ptr(), self.len);
        let _give_back = GiveBack(self);
        // SAFETY: the first `len` places hold a value each, and no one reads
        // them again.
        unsafe { drop_in_place(values) };
    }
}

#[cfg(kani)]
pub mod proofs;
