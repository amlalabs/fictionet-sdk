//! Octets a program lent.

use core::fmt;
use core::marker::PhantomData;
use core::mem::MaybeUninit;

/// Octets a program lent. [`Filling::cut`](crate::Filling::cut) takes room for
/// values from them, from the front to the back.
///
/// ```
/// use core::mem::MaybeUninit;
/// use fictionet_block::{Borrowed, Filling, Region};
///
/// const ENOUGH: usize = Filling::<u64, Borrowed<'_>>::octets_for(3).unwrap();
/// let mut memory = [MaybeUninit::uninit(); ENOUGH];
/// let mut region = Region::new(&mut memory);
///
/// let sizes = Filling::cut(3, &mut region).unwrap().repeat(9u64);
/// assert_eq!(*sizes, [9, 9, 9]);
/// assert!(Filling::<u64, _>::cut(1, &mut region).is_none(), "nothing is left");
/// ```
pub struct Region<'a>(pub(crate) &'a mut [MaybeUninit<u8>]);

impl<'a> Region<'a> {
    /// All of `memory`.
    #[must_use]
    pub const fn new(memory: &'a mut [MaybeUninit<u8>]) -> Self {
        Self(memory)
    }

    /// How many octets are left.
    #[must_use]
    pub const fn len(&self) -> usize {
        self.0.len()
    }

    /// Whether none is left.
    #[must_use]
    pub const fn is_empty(&self) -> bool {
        self.0.is_empty()
    }
}

impl fmt::Debug for Region<'_> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Region").field("len", &self.len()).finish()
    }
}

/// In place of an allocator, for a block cut from a [`Region`].
///
/// It grants nothing. A block that is dropped goes nowhere: its octets are
/// the program's again when `'a` ends.
#[derive(Debug)]
pub struct Borrowed<'a>(pub(crate) PhantomData<&'a mut [u8]>);
