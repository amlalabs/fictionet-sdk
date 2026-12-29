//! Values whose number is not known before: [`Table`].

use core::alloc::{AllocError, Allocator};
use core::fmt;

use crate::room::Room;
use crate::{Block, Filling};

/// Values in memory of an allocator, and room for more.
///
/// It reads and writes as a slice of the values in it. [`push`](Self::push) puts
/// one more in and asks the allocator nothing. When the table
/// [is full](Self::is_full), [`grow`](Self::grow) asks for more room first, and
/// [`more_places`](Self::more_places) says for how much.
///
/// ```
/// use std::alloc::Global;
/// use fictionet_block::{Filling, Table};
///
/// let mut ports = Table::from(Filling::new(2, Global)?);
/// for port in [80, 443, 8080] {
///     if ports.is_full() {
///         ports.grow(ports.more_places())?;
///     }
///     ports.push(port).expect("room was reserved");
/// }
/// assert_eq!(ports.as_ref(), [80, 443, 8080]);
/// # Ok::<(), std::alloc::AllocError>(())
/// ```
pub struct Table<T, A: Allocator>(Room<T, A>);

impl<T, A: Allocator> Table<T, A> {
    /// How many values are in.
    #[must_use]
    pub const fn len(&self) -> usize {
        self.0.len()
    }

    /// Whether no value is in.
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.len() == 0
    }

    /// Whether there is no room for one more value.
    #[must_use]
    pub const fn is_full(&self) -> bool {
        self.len() >= self.0.places()
    }

    /// How many places to [`grow`](Self::grow) a full table to: twice as many as
    /// it has values, so that `n` values ask the allocator about `log2(n)` times.
    #[must_use]
    pub const fn more_places(&self) -> usize {
        let len = self.len();
        if len == 0 { 1 } else { len.saturating_add(len) }
    }

    /// Room for `places` values in all, at least.
    ///
    /// # Errors
    ///
    /// The allocator refused, or the values would take more than
    /// `isize::MAX` octets. The table is as it was.
    pub fn grow(&mut self, places: usize) -> Result<(), AllocError> {
        self.0.grow(places)
    }

    /// Puts `value` after the others.
    ///
    /// # Errors
    ///
    /// There is no room: `value` comes back.
    pub const fn push(&mut self, value: T) -> Result<(), T> {
        self.0.push(value)
    }
}

/// The table holds the values written, and has the room that is left.
impl<T, A: Allocator> From<Filling<T, A>> for Table<T, A> {
    fn from(filling: Filling<T, A>) -> Self {
        Self(filling.0)
    }
}

/// The table holds the values of the block, and has no room for more yet.
impl<T, A: Allocator> From<Block<T, A>> for Table<T, A> {
    fn from(block: Block<T, A>) -> Self {
        Self(block.0.open())
    }
}

impl<T, A: Allocator> AsRef<[T]> for Table<T, A> {
    fn as_ref(&self) -> &[T] {
        self.0.get()
    }
}

impl<T, A: Allocator> AsMut<[T]> for Table<T, A> {
    fn as_mut(&mut self) -> &mut [T] {
        self.0.get_mut()
    }
}

impl<T: fmt::Debug, A: Allocator> fmt::Debug for Table<T, A> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        fmt::Debug::fmt(self.as_ref(), f)
    }
}

/// `clone` ends the program when the allocator refuses, as the `clone` of a
/// [`Block`] does. The new table has room for as many values as the old one.
#[cfg(feature = "alloc")]
impl<T: Clone, A: Allocator + Clone> Clone for Table<T, A> {
    fn clone(&self) -> Self {
        let Ok(mut room) = Room::new(self.0.places(), self.0.allocator().clone()) else {
            alloc::alloc::handle_alloc_error(core::alloc::Layout::for_value(self.as_ref()))
        };
        for value in self.as_ref() {
            _ = room.push(value.clone());
        }
        Self(room)
    }
}

#[cfg(all(kani, feature = "alloc"))]
mod proofs;
