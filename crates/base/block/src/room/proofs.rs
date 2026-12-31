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

/// An allocator with any number of blocks out, as [`Allocator::grow`] and a
/// clone need. It refuses whenever Kani likes, or never.
#[derive(Default)]
pub struct Moving {
    out: Cell<usize>,
    never_refuses: bool,
}

impl Moving {
    pub const fn granting() -> Self {
        Self {
            out: Cell::new(0),
            never_refuses: true,
        }
    }

    pub const fn none_out(&self) -> bool {
        self.out.get() == 0
    }
}

// SAFETY: a block is of the layout asked, and lives until it is given back.
unsafe impl Allocator for &Moving {
    fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
        if !self.never_refuses && kani::any() {
            return Err(AllocError);
        }
        // SAFETY: no room asks for an empty layout.
        let block = NonNull::new(unsafe { alloc(layout) });
        kani::assume(!self.never_refuses || block.is_some());
        let block = block.ok_or(AllocError)?;
        self.out.set(self.out.get() + 1);
        Ok(NonNull::slice_from_raw_parts(block, layout.size()))
    }

    unsafe fn deallocate(&self, block: NonNull<u8>, layout: Layout) {
        self.out.set(self.out.get() - 1);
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
        assert!(room.get().len() == places.min(1));
        if let Some(first) = room.get_mut().first_mut() {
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

/// A room that grows keeps its values in their order, and one that is refused
/// stays as it was, up to [`MOST`].
#[kani::proof]
#[kani::unwind(10)]
fn a_grown_room_keeps_its_values() {
    let allocator = Moving::default();
    let places = kani::any_where(|&places| places <= MOST);
    let more = kani::any_where(|&more| more <= MOST);
    let given: [u16; MOST + 1] = kani::any();
    if let Ok(mut room) = Room::new(places, &allocator) {
        let grown = room.grow(more).is_ok();
        let half = if places < more { places } else { more };
        for &value in &given[..half] {
            assert!(room.push(value).is_ok());
        }
        let now = if grown { places.max(more) } else { places };
        assert!(room.places() == now);
        let again = room.grow(MOST + 1).is_ok();
        assert!(room.get() == &given[..half]);
        for &value in &given[half..] {
            _ = room.push(value);
        }
        assert!(room.get() == &given[..if again { MOST + 1 } else { now }]);
    }
    assert!(allocator.none_out());
}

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

/// What is written through a room, and through the values of a closed one, is
/// what they hold then. A closed room opens full, with its values, up to
/// [`MOST`].
#[kani::proof]
#[kani::unwind(5)]
fn a_change_stays_and_a_closed_room_opens_full() {
    let allocator = Any::default();
    let places = kani::any_where(|&places| places <= MOST);
    let (at, mut held): (usize, [u8; MOST]) = kani::any();
    kani::assume(at < places);
    if let Ok(mut room) = Room::new(places, &allocator) {
        for &octet in &held[..places] {
            assert!(room.push(octet).is_ok());
        }
        held[at] = kani::any();
        room.get_mut()[at] = held[at];
        assert!(room.get() == &held[..places]);
        let mut values = room.close();
        held[at] = kani::any();
        values.get_mut()[at] = held[at];
        assert!(values.get() == &held[..places]);
        let mut room = values.open();
        assert!(room.get() == &held[..places]);
        assert!(room.places() == places && room.push(0).is_err());
    }
    assert!(allocator.out.get().is_none());
}

/// A value on its own is the one that was given, and then what is written
/// through it. A room gives one when it has a place and nothing in it, up to
/// [`MOST`].
#[kani::proof]
#[kani::unwind(7)]
fn one_value_stays_as_it_is_written() {
    let allocator = Any::default();
    let places = kani::any_where(|&places| places <= MOST);
    let (begun, value, change): (bool, [u16; 3], [u16; 3]) = kani::any();
    if let Ok(mut room) = Room::new(places, &allocator) {
        let begun = begun && room.push(value).is_ok();
        let one = room.one(value);
        assert!(one.is_some() == (places > 0 && !begun));
        if let Some(mut one) = one {
            assert!(*one.get() == value);
            *one.get_mut() = change;
            assert!(*one.get() == change);
        }
    }
    assert!(allocator.out.get().is_none());
}

/// It is dropped once, and so is one that is refused.
#[kani::proof]
#[kani::unwind(5)]
fn one_value_is_dropped_once() {
    let allocator = Any::default();
    let places = kani::any_where(|&places| places <= MOST);
    let drops = Cell::new(0);
    if let Ok(room) = Room::new(places, &allocator) {
        let one = room.one(Counted(&drops));
        assert!(drops.get() == u8::from(places == 0));
        drop(one);
        assert!(drops.get() == 1);
    }
    assert!(allocator.out.get().is_none());
}

/// A room with an empty place does not close.
#[kani::proof]
#[kani::should_panic]
fn a_room_with_an_empty_place_stays_open() {
    let allocator = Any::default();
    let places = kani::any_where(|&places| places == 1);
    if let Ok(room) = Room::<u8, _>::new(places, &allocator) {
        _ = room.close();
    }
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
