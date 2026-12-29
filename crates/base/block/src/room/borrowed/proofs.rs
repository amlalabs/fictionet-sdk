//! Kani proofs of the cut, for octets of any number up to [`MOST`] that begin
//! anywhere.

use core::alloc::Layout;
use core::mem::MaybeUninit;
use core::slice::from_raw_parts_mut;

use std::alloc::{alloc, dealloc};

use crate::region::{Borrowed, Region};
use crate::room::Room;
use crate::room::proofs::Wide;

/// Kani counts the octets of a pointer in fewer bits than the machine does.
const MOST: usize = 1 << 40;

/// Cuts rooms of two types from octets that begin `at` octets into a block.
/// What is checked of each cut: the room is aligned and at the front of the
/// region, which keeps exactly the octets behind it; `octets_for` octets were
/// enough, and no more were used; a refusal leaves the region as it was.
fn cut_anywhere<T: Copy + PartialEq + kani::Arbitrary, U>() {
    let (len, at) = (kani::any::<usize>(), kani::any::<usize>());
    kani::assume(at < 128 && at < len && len <= MOST);
    let Ok(layout) = Layout::array::<u8>(len) else {
        return;
    };
    // SAFETY: the layout is not empty.
    let block = unsafe { alloc(layout) };
    kani::assume(!block.is_null());
    // SAFETY: the octets are in the block, and nothing else uses them.
    let octets = unsafe { from_raw_parts_mut(block.add(at).cast::<MaybeUninit<u8>>(), len - at) };
    let mut region = Region::new(octets);

    if let Some(mut room) = cut::<T>(kani::any(), &mut region) {
        let value: T = kani::any();
        assert!(room.push(value).is_ok() == (room.places() > 0));
        drop(cut::<U>(kani::any(), &mut region));
        let mut values = room.close();
        if let Some(first) = values.get_mut().first_mut() {
            assert!(*first == value);
            *first = kani::any();
        }
    }
    // SAFETY: the block is of this layout, and no room is left.
    unsafe { dealloc(block, layout) };
}

fn cut<'a, T>(places: usize, region: &mut Region<'a>) -> Option<Room<T, Borrowed<'a>>> {
    let (start, had) = (region.0.as_ptr().addr(), region.len());
    let enough = Room::<T, Borrowed<'_>>::octets_for(places);
    let room = Room::cut(places, region);
    let (rest, left) = (region.0.as_ptr().addr(), region.len());
    if let Some(room) = &room {
        assert!(room.places() == places && room.len() == 0);
        assert!(room.first.is_aligned());
        let size = places * size_of::<T>();
        if size == 0 {
            assert!(rest == start && left == had);
        } else {
            let first = room.first.addr().get();
            assert!(start <= first && first + size == rest);
            assert!(rest - start <= enough.unwrap());
            assert!(left == had - (rest - start));
        }
    } else {
        assert!(rest == start && left == had);
        assert!(enough.is_none_or(|enough| had < enough));
    }
    room
}

#[kani::proof]
fn octets_then_wide_values_cut_anywhere() {
    cut_anywhere::<u8, Wide>();
}

#[kani::proof]
fn wide_values_then_words_cut_anywhere() {
    cut_anywhere::<Wide, u64>();
}

#[kani::proof]
fn empty_values_then_octets_cut_anywhere() {
    cut_anywhere::<(), u8>();
}
