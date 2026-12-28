//! Kani proofs of the unsafe code of [`crate::allocator`], for every answer the three functions may
//! give.
//!
//! Kani itself checks that each read and write is inside live memory. The
//! functions here check what they are called with.

use core::alloc::{Allocator, Layout};
use core::cell::Cell;
use core::ffi::c_void;
use core::ptr::{NonNull, null_mut};

use std::alloc::{alloc, dealloc, realloc};

use crate::allocator::CAllocator;
use crate::types::Allocator as Functions;

/// The most octets of a block here.
const MOST: usize = 8;

/// The blocks out, two at most: a move holds the old one and the new one.
#[derive(Default)]
struct Out([Cell<Option<(*mut c_void, usize, usize)>>; 2]);

impl Out {
    fn put(&self, block: *mut c_void, size: usize, align: usize) {
        let free = usize::from(self.0[0].get().is_some());
        assert!(self.0[free].replace(Some((block, size, align))).is_none());
    }

    fn take(&self, block: *mut c_void, size: usize, align: usize) {
        let at = usize::from(self.0[0].get() != Some((block, size, align)));
        assert!(self.0[at].take() == Some((block, size, align)));
    }

    fn count(&self) -> usize {
        usize::from(self.0[0].get().is_some()) + usize::from(self.0[1].get().is_some())
    }
}

/// # Safety
///
/// `user` is an [`Out`].
unsafe fn out<'a>(user: *mut c_void) -> &'a Out {
    // SAFETY: the caller's contract.
    unsafe { &*user.cast::<Out>() }
}

unsafe extern "C" fn any_alloc(user: *mut c_void, size: usize, align: usize) -> *mut c_void {
    assert!(size != 0);
    if kani::any() {
        return null_mut();
    }
    let layout = Layout::from_size_align(size, align).unwrap();
    // SAFETY: the size is not zero.
    let block = unsafe { alloc(layout) }.cast();
    // SAFETY: `user` is the harness's.
    unsafe { out(user) }.put(block, size, align);
    block
}

unsafe extern "C" fn any_realloc(
    user: *mut c_void,
    block: *mut c_void,
    old: usize,
    new: usize,
    align: usize,
) -> *mut c_void {
    assert!(old != 0 && new != 0);
    if kani::any() {
        return null_mut();
    }
    // SAFETY: `user` is the harness's.
    let out = unsafe { out(user) };
    out.take(block, old, align);
    let layout = Layout::from_size_align(old, align).unwrap();
    // SAFETY: `block` is live and of this layout, as `take` found.
    let moved = unsafe { realloc(block.cast(), layout, new) }.cast();
    out.put(moved, new, align);
    moved
}

unsafe extern "C" fn any_free(user: *mut c_void, block: *mut c_void, size: usize, align: usize) {
    assert!(size != 0);
    // SAFETY: `user` is the harness's.
    unsafe { out(user) }.take(block, size, align);
    let layout = Layout::from_size_align(size, align).unwrap();
    // SAFETY: `block` is live and of this layout, as `take` found.
    unsafe { dealloc(block.cast(), layout) };
}

fn allocator(out: &Out) -> CAllocator {
    let functions = Functions {
        user: core::ptr::from_ref(out).cast_mut().cast(),
        alloc: Some(any_alloc),
        realloc: Some(any_realloc),
        free: Some(any_free),
    };
    // SAFETY: the functions above keep the contract, and `out` outlives it.
    unsafe { CAllocator::new(&functions) }.unwrap()
}

fn any_layout() -> Layout {
    let size = kani::any_where(|&size| size <= MOST);
    let align = 1 << kani::any_where::<u32, _>(|&shift| shift <= 4);
    Layout::from_size_align(size, align).unwrap()
}

/// A block of any size: no bound on its length.
#[kani::proof]
fn a_block_goes_back_as_it_came() {
    let out = Out::default();
    let allocator = allocator(&out);
    let size = kani::any();
    let align = 1usize << kani::any_where::<u32, _>(|&shift| shift <= 12);
    if let Ok(layout) = Layout::from_size_align(size, align)
        && let Ok(block) = allocator.allocate(layout)
    {
        assert!(block.len() == size && block.cast::<u8>().addr().get() % align == 0);
        assert!(out.count() == usize::from(size != 0));
        if size != 0 {
            // SAFETY: the block has an octet.
            unsafe { block.cast::<u8>().write(1) };
        }
        // SAFETY: the block is the allocator's, of this layout.
        unsafe { allocator.deallocate(block.cast(), layout) };
    }
    assert!(out.count() == 0);
}

/// A block of any size up to [`MOST`] changed to any other: its octets come
/// along, and a refusal leaves it whole.
#[kani::proof]
#[kani::unwind(10)]
fn a_changed_block_keeps_its_octets() {
    let out = Out::default();
    let allocator = allocator(&out);
    let (old, new) = (any_layout(), any_layout());
    let Ok(block) = allocator.allocate(old) else {
        return;
    };
    let block: NonNull<u8> = block.cast();
    let (at, octet) = (kani::any::<usize>(), kani::any::<u8>());
    kani::assume(at < MOST);
    if at < old.size() {
        // SAFETY: the place is in the block.
        unsafe { block.add(at).write(octet) };
    }
    // SAFETY: the block is the allocator's, of layout `old`.
    let changed = unsafe {
        if new.size() >= old.size() {
            allocator.grow(block, old, new)
        } else {
            allocator.shrink(block, old, new)
        }
    };
    let (held, layout) = match changed {
        Ok(moved) => (moved.cast(), new),
        Err(_) => (block, old),
    };
    assert!(out.count() == usize::from(layout.size() != 0));
    if at < old.size() && at < layout.size() {
        // SAFETY: the place is in the block, and was written.
        assert!(unsafe { held.add(at).read() } == octet);
    }
    // SAFETY: the block is the allocator's, of this layout.
    unsafe { allocator.deallocate(held, layout) };
    assert!(out.count() == 0);
}
