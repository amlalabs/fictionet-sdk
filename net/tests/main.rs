#![allow(missing_docs)]

#[cfg(not(feature = "trace"))]
mod allocator {
    use std::alloc::{GlobalAlloc, Layout, System};
    use std::cell::Cell;

    thread_local! {
        static MADE: Cell<u64> = const { Cell::new(0) };
    }

    pub fn made() -> u64 {
        MADE.with(Cell::get)
    }

    fn tally() {
        let _ = MADE.try_with(|made| made.set(made.get().saturating_add(1)));
    }

    struct Counting;

    // SAFETY: every call forwards directly to the system allocator with the
    // same arguments; counting only updates a thread-local integer cell and
    // never allocates.
    #[allow(
        unsafe_code,
        reason = "a global allocator is an unsafe trait implementation"
    )]
    unsafe impl GlobalAlloc for Counting {
        unsafe fn alloc(&self, layout: Layout) -> *mut u8 {
            tally();
            // SAFETY: caller upholds the GlobalAlloc contract.
            unsafe { System.alloc(layout) }
        }

        unsafe fn alloc_zeroed(&self, layout: Layout) -> *mut u8 {
            tally();
            // SAFETY: caller upholds the GlobalAlloc contract.
            unsafe { System.alloc_zeroed(layout) }
        }

        unsafe fn dealloc(&self, ptr: *mut u8, layout: Layout) {
            // SAFETY: caller upholds the GlobalAlloc contract.
            unsafe { System.dealloc(ptr, layout) }
        }

        unsafe fn realloc(&self, ptr: *mut u8, layout: Layout, new_size: usize) -> *mut u8 {
            tally();
            // SAFETY: caller upholds the GlobalAlloc contract.
            unsafe { System.realloc(ptr, layout, new_size) }
        }
    }

    #[global_allocator]
    static ALLOCATOR: Counting = Counting;
}

#[cfg(not(feature = "trace"))]
pub(crate) fn allocations_made() -> u64 {
    allocator::made()
}

mod suite;
