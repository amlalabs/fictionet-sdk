//! An allocator made of three C functions, for Rust's allocator interface.

use core::alloc::{AllocError, Allocator, Layout};
use core::ffi::c_void;
use core::ptr::{NonNull, copy_nonoverlapping};

use crate::error::Code;
use crate::types::Allocator as Functions;

/// The allocator of three C functions, all of them given.
///
/// No function is called for a size of zero. A `realloc` keeps the
/// alignment, so a block that changes it moves by `alloc` and `free`.
#[derive(Clone, Copy, Debug)]
pub struct CAllocator {
    user: *mut c_void,
    alloc: unsafe extern "C" fn(*mut c_void, usize, usize) -> *mut c_void,
    realloc: unsafe extern "C" fn(*mut c_void, *mut c_void, usize, usize, usize) -> *mut c_void,
    free: unsafe extern "C" fn(*mut c_void, *mut c_void, usize, usize),
}

impl CAllocator {
    /// The allocator of `functions`.
    ///
    /// # Errors
    ///
    /// `Argument` when a function is missing.
    ///
    /// # Safety
    ///
    /// As long as the allocator, a clone of it or a block of it is in use,
    /// the functions may be called with `user`, and:
    ///
    /// - `alloc` gives null, or a block of `size` octets aligned to `align`
    ///   that nothing else uses until `free` or `realloc` takes it;
    /// - `realloc` gives null and leaves the block as it was, or gives such a
    ///   block of the new size that begins with the octets of the old one;
    /// - none of them unwinds.
    pub unsafe fn new(functions: &Functions) -> Result<Self, Code> {
        let (Some(alloc), Some(realloc), Some(free)) =
            (functions.alloc, functions.realloc, functions.free)
        else {
            return Err(Code::Argument);
        };
        Ok(Self {
            user: functions.user,
            alloc,
            realloc,
            free,
        })
    }

    /// The block at `first`, of layout `old`, with the size and alignment of
    /// `new`. When it is refused, the block stays as it was.
    ///
    /// # Safety
    ///
    /// The block is this allocator's, of layout `old`, and is in use.
    unsafe fn resize(
        &self,
        first: NonNull<u8>,
        old: Layout,
        new: Layout,
    ) -> Result<NonNull<[u8]>, AllocError> {
        if old.size() != 0 && new.size() != 0 && old.align() == new.align() {
            let block = first.as_ptr().cast();
            // SAFETY: `block` came from these functions with this size and
            // alignment, and neither size is zero.
            let moved =
                unsafe { (self.realloc)(self.user, block, old.size(), new.size(), new.align()) };
            return given(moved, new);
        }
        let moved = self.allocate(new)?;
        let octets = old.size().min(new.size());
        // SAFETY: both blocks have at least that many octets, and the new one
        // is no part of the old one.
        unsafe { copy_nonoverlapping(first.as_ptr(), moved.as_ptr().cast(), octets) };
        // SAFETY: the block is this allocator's, of layout `old`, and is not
        // used again.
        unsafe { self.deallocate(first, old) };
        Ok(moved)
    }
}

/// What a function gave for `layout`: null is a refusal.
fn given(block: *mut c_void, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
    let first = NonNull::new(block.cast()).ok_or(AllocError)?;
    Ok(NonNull::slice_from_raw_parts(first, layout.size()))
}

// SAFETY: a block given is the program's, valid until it is given back, by
// the contract of `new`. A clone has the same functions and `user`, so it may
// give back what this one gave.
unsafe impl Allocator for CAllocator {
    fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
        if layout.size() == 0 {
            return Ok(NonNull::slice_from_raw_parts(layout.dangling_ptr(), 0));
        }
        // SAFETY: the contract of `new`, and the size is not zero.
        given(
            unsafe { (self.alloc)(self.user, layout.size(), layout.align()) },
            layout,
        )
    }

    unsafe fn deallocate(&self, first: NonNull<u8>, layout: Layout) {
        if layout.size() != 0 {
            let block = first.as_ptr().cast();
            // SAFETY: `block` came from these functions with this size and
            // alignment, and is not used again.
            unsafe { (self.free)(self.user, block, layout.size(), layout.align()) };
        }
    }

    unsafe fn grow(
        &self,
        first: NonNull<u8>,
        old: Layout,
        new: Layout,
    ) -> Result<NonNull<[u8]>, AllocError> {
        // SAFETY: the caller's contract.
        unsafe { self.resize(first, old, new) }
    }

    unsafe fn shrink(
        &self,
        first: NonNull<u8>,
        old: Layout,
        new: Layout,
    ) -> Result<NonNull<[u8]>, AllocError> {
        // SAFETY: the caller's contract.
        unsafe { self.resize(first, old, new) }
    }
}
