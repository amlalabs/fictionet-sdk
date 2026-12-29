//! Kani proofs of the unsafe code, for every answer an allocator may give.
//!
//! Kani itself checks that each read and write is inside live memory and
//! aligned. The allocator here checks the rest of its contract.

use core::alloc::{AllocError, Allocator, Layout};
use core::cell::Cell;
use core::ptr::NonNull;

use std::alloc::{alloc, dealloc};

use super::Room;

/// An allocator that refuses whenever Kani likes. It has one block out at a
/// time, and takes it back once, with the layout it was asked for.
#[derive(Default)]
struct Any {
    out: Cell<Option<(NonNull<u8>, Layout)>>,
}

// SAFETY: a block is of the layout asked, and lives until it is given back.
unsafe impl Allocator for &Any {
    fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
        assert!(layout.size() != 0 && self.out.get().is_none());
        if kani::any() {
            return Err(AllocError);
        }
        // SAFETY: the layout is not empty.
        let block = NonNull::new(unsafe { alloc(layout) }).ok_or(AllocError)?;
        self.out.set(Some((block, layout)));
        Ok(NonNull::slice_from_raw_parts(block, layout.size()))
    }

    unsafe fn deallocate(&self, block: NonNull<u8>, layout: Layout) {
        assert!(self.out.take() == Some((block, layout)));
        // SAFETY: `alloc` gave the block, for this layout.
        unsafe { dealloc(block.as_ptr(), layout) };
    }
}

/// A value aligned to more than its size would ask.
#[derive(Clone, Copy, PartialEq, kani::Arbitrary)]
#[repr(align(64))]
pub struct Wide(u8);

/// Any number of places, one value: no bound on the length.
fn one_value_in_any_length<T: Copy + PartialEq + kani::Arbitrary>() {
    let allocator = Any::default();
    let (places, value) = (kani::any::<usize>(), kani::any::<T>());
    if let Ok(mut room) = Room::new(places, &allocator) {
        assert!(room.places() == places && room.len() == 0);
        assert!(room.push(value).is_ok() == (places > 0));
        let mut values = room.close();
        assert!(values.get().len() == places.min(1));
        if let Some(first) = values.get_mut().first_mut() {
            assert!(*first == value);
            *first = kani::any();
        }
    } else {
        assert!(size_of::<T>() != 0 && places != 0);
    }
    assert!(allocator.out.get().is_none());
}

#[kani::proof]
fn one_octet_in_any_length() {
    one_value_in_any_length::<u8>();
}

#[kani::proof]
fn one_wide_value_in_any_length() {
    one_value_in_any_length::<Wide>();
}

#[kani::proof]
fn one_empty_value_in_any_length() {
    one_value_in_any_length::<()>();
}

/// A layout past `isize::MAX` octets is refused, and not asked for.
#[kani::proof]
fn too_large_a_layout_is_refused() {
    let allocator = Any::default();
    let places: usize = kani::any();
    kani::assume(places > isize::MAX as usize / size_of::<u64>());
    assert!(Room::<u64, _>::new(places, &allocator).is_err());
}

/// The most places of the proofs that write more than one value.
const MOST: usize = 3;

/// The values stand in the order they were written, up to [`MOST`].
#[kani::proof]
#[kani::unwind(5)]
fn octets_stay_in_order() {
    let allocator = Any::default();
    let places = kani::any_where(|&places| places <= MOST);
    let given: [u8; MOST + 1] = kani::any();
    if let Ok(mut room) = Room::new(places, &allocator) {
        for &octet in &given {
            _ = room.push(octet);
        }
        assert!(room.close().get() == &given[..places]);
    }
    assert!(allocator.out.get().is_none());
}

/// Counts how often it is dropped.
struct Counted<'a>(&'a Cell<u8>);

impl Drop for Counted<'_> {
    fn drop(&mut self) {
        self.0.set(self.0.get() + 1);
    }
}

/// Each value is dropped once, a room full or not, up to [`MOST`].
#[kani::proof]
#[kani::unwind(5)]
fn each_value_is_dropped_once() {
    let allocator = Any::default();
    let places = kani::any_where(|&places| places <= MOST);
    let pushed = kani::any_where(|&pushed| pushed <= MOST + 1);
    let drops: [Cell<u8>; MOST + 1] = [const { Cell::new(0) }; MOST + 1];
    if let Ok(mut room) = Room::new(places, &allocator) {
        for count in drops.iter().take(pushed) {
            _ = room.push(Counted(count));
        }
        for (at, count) in drops.iter().enumerate() {
            assert!(count.get() == u8::from(places <= at && at < pushed));
        }
        drop(room);
        for (at, count) in drops.iter().enumerate() {
            assert!(count.get() == u8::from(at < pushed));
        }
    }
    assert!(allocator.out.get().is_none());
}
