//! Rooms cut from octets a program lent, with no allocator behind them.

use core::alloc::{AllocError, Allocator, Layout};
use core::marker::PhantomData;
use core::mem::take;
use core::ptr::NonNull;

use super::Room;
use crate::region::{Borrowed, Region};

impl<T, A: Allocator> Room<T, A> {
    /// How many octets are always enough to cut room for `places` values
    /// from: the values, and what aligning them can take. `None` when no
    /// layout is that large.
    pub const fn octets_for(places: usize) -> Option<usize> {
        let Ok(layout) = Layout::array::<T>(places) else {
            return None;
        };
        if layout.size() == 0 {
            return Some(0);
        }
        layout.size().checked_add(layout.align() - 1)
    }
}

// SAFETY: it gives out no block, so there is none to keep valid.
unsafe impl Allocator for Borrowed<'_> {
    fn allocate(&self, _: Layout) -> Result<NonNull<[u8]>, AllocError> {
        Err(AllocError)
    }

    unsafe fn deallocate(&self, _: NonNull<u8>, _: Layout) {}
}

impl<'a, T> Room<T, Borrowed<'a>> {
    /// Room for `places` values from the front of `region`, which keeps the
    /// octets behind it. `None`, and `region` as it was, when it is too short.
    pub fn cut(places: usize, region: &mut Region<'a>) -> Option<Self> {
        let layout = Layout::array::<T>(places).ok()?;
        let first = if layout.size() == 0 {
            NonNull::dangling()
        } else {
            let skip = region.0.as_ptr().align_offset(layout.align());
            let end = skip.checked_add(layout.size())?;
            if end > region.len() {
                return None;
            }
            let (block, rest) = take(&mut region.0).split_at_mut(end);
            region.0 = rest;
            // Aligned, and as long as `layout`. No one else has these octets
            // for `'a`.
            NonNull::from(&mut block[skip..]).cast()
        };
        Some(Self {
            first,
            places,
            len: 0,
            allocator: Borrowed(PhantomData),
        })
    }
}

#[cfg(kani)]
mod proofs;
