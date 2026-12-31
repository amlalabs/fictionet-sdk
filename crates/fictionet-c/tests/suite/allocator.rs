//! The allocator of three C functions, called as Rust's collections call it.

use std::alloc::{Allocator, Layout, alloc, dealloc, realloc};
use std::cell::{Cell, RefCell};
use std::ffi::c_void;
use std::ptr::{from_ref, null_mut};

use fictionet_c::Code;
use fictionet_c::allocator::CAllocator;
use fictionet_c::types::Allocator as Functions;

/// The program's side: refuses once `room` requests are granted, and holds
/// every block to the size and alignment it was made with.
pub struct Ledger {
    pub room: Cell<usize>,
    /// Observe the caller's handle during destruction.
    pub destroying: Cell<*const *mut fictionet_c::Net>,
    pub saw_live: Cell<bool>,
    pub granted: Cell<usize>,
    pub moved: Cell<usize>,
    /// Refuse one request, after as many more as this.
    pub before_refusal: Cell<Option<usize>>,
    live: RefCell<Vec<(*mut c_void, usize, usize)>>,
}

impl Ledger {
    pub const fn new(room: usize) -> Self {
        Self {
            room: Cell::new(room),
            destroying: Cell::new(std::ptr::null()),
            saw_live: Cell::new(false),
            granted: Cell::new(0),
            moved: Cell::new(0),
            before_refusal: Cell::new(None),
            live: RefCell::new(Vec::new()),
        }
    }

    pub fn functions(&self) -> Functions {
        Functions {
            user: from_ref(self).cast_mut().cast(),
            alloc: Some(ledger_alloc),
            realloc: Some(ledger_realloc),
            free: Some(ledger_free),
        }
    }

    pub fn live(&self) -> usize {
        self.live.borrow().len()
    }

    fn grants(&self) -> bool {
        let before = self.before_refusal.take();
        if before == Some(0) {
            return false;
        }
        self.before_refusal.set(before.map(|more| more - 1));
        let granted = self.granted.get();
        self.granted
            .set(granted + usize::from(granted < self.room.get()));
        granted < self.room.get()
    }

    /// The layout of the live block `block`, no longer live.
    fn take(&self, block: *mut c_void, size: usize, align: usize) -> Layout {
        let mut live = self.live.borrow_mut();
        let at = live.iter().position(|&held| held == (block, size, align));
        live.swap_remove(at.expect("a live block, with the size and alignment it was made with"));
        Layout::from_size_align(size, align).expect("a layout")
    }
}

unsafe extern "C" fn ledger_alloc(user: *mut c_void, size: usize, align: usize) -> *mut c_void {
    // SAFETY: `user` is the test's ledger.
    let ledger = unsafe { &*user.cast::<Ledger>() };
    assert_ne!(size, 0);
    if !ledger.grants() {
        return null_mut();
    }
    let layout = Layout::from_size_align(size, align).expect("a layout");
    // SAFETY: the size is not zero.
    let block = unsafe { alloc(layout) }.cast();
    ledger.live.borrow_mut().push((block, size, align));
    block
}

unsafe extern "C" fn ledger_realloc(
    user: *mut c_void,
    block: *mut c_void,
    old: usize,
    new: usize,
    align: usize,
) -> *mut c_void {
    // SAFETY: `user` is the test's ledger.
    let ledger = unsafe { &*user.cast::<Ledger>() };
    assert_ne!(new, 0);
    if !ledger.grants() {
        return null_mut();
    }
    let layout = ledger.take(block, old, align);
    // SAFETY: `block` was live, and of this layout.
    let moved = unsafe { realloc(block.cast(), layout, new) }.cast();
    ledger.live.borrow_mut().push((moved, new, align));
    ledger.moved.set(ledger.moved.get() + 1);
    moved
}

unsafe extern "C" fn ledger_free(user: *mut c_void, block: *mut c_void, size: usize, align: usize) {
    // SAFETY: `user` is the test's ledger.
    let ledger = unsafe { &*user.cast::<Ledger>() };
    let place = ledger.destroying.get();
    // SAFETY: when set, this is the live local passed to the destroy call.
    if !place.is_null() && !unsafe { place.read() }.is_null() {
        ledger.saw_live.set(true);
    }
    let layout = ledger.take(block, size, align);
    // SAFETY: `block` was live, and of this layout.
    unsafe { dealloc(block.cast(), layout) };
}

fn allocator(ledger: &Ledger) -> CAllocator {
    // SAFETY: the ledger's functions keep the contract, and it outlives the
    // allocator.
    unsafe { CAllocator::new(&ledger.functions()) }.expect("every function is there")
}

#[test]
fn a_vector_grows_and_shrinks_by_realloc() {
    let ledger = Ledger::new(usize::MAX);
    let mut octets = Vec::new_in(allocator(&ledger));
    octets.extend_from_slice(&[1u8, 2, 3]);
    let before = ledger.moved.get();
    octets.reserve_exact(1000);
    assert_eq!((ledger.moved.get(), ledger.live()), (before + 1, 1));
    octets.shrink_to_fit();
    assert_eq!((ledger.moved.get(), ledger.live()), (before + 2, 1));
    assert_eq!(octets, [1, 2, 3]);
    octets.clear();
    octets.shrink_to_fit();
    assert_eq!((ledger.moved.get(), ledger.live()), (before + 2, 0));
}

#[test]
fn a_refused_realloc_leaves_the_block() {
    let ledger = Ledger::new(1);
    let mut octets = Vec::new_in(allocator(&ledger));
    octets.try_reserve_exact(3).expect("the first request");
    octets.extend_from_slice(&[1u8, 2, 3]);
    assert!(octets.try_reserve_exact(1000).is_err());
    assert_eq!(octets, [1, 2, 3]);
    assert_eq!((ledger.moved.get(), ledger.live()), (0, 1));
    drop(octets);
    assert_eq!(ledger.live(), 0);
}

#[test]
fn a_new_alignment_moves_the_block_without_realloc() {
    let ledger = Ledger::new(usize::MAX);
    let allocator = allocator(&ledger);
    let [narrow, wide] = [(4, 4), (8, 64)]
        .map(|(size, align)| Layout::from_size_align(size, align).expect("a layout"));
    let block = allocator.allocate(narrow).expect("a block").cast::<u32>();
    // SAFETY: the block has four octets, aligned to four.
    unsafe { block.write(7) };
    // SAFETY: the block is the allocator's, of layout `narrow`.
    let moved = unsafe { allocator.grow(block.cast(), narrow, wide) }.expect("a block");
    assert_eq!(moved.cast::<u8>().addr().get() % 64, 0);
    // SAFETY: the first four octets came along.
    assert_eq!(unsafe { moved.cast::<u32>().read() }, 7);
    assert_eq!((ledger.moved.get(), ledger.live()), (0, 1));
    // SAFETY: the block is the allocator's, of layout `wide`.
    unsafe { allocator.deallocate(moved.cast(), wide) };
    assert_eq!(ledger.live(), 0);
}

#[test]
fn a_missing_function_is_refused() {
    let ledger = Ledger::new(0);
    for missing in 0..3 {
        let mut functions = ledger.functions();
        match missing {
            0 => functions.alloc = None,
            1 => functions.realloc = None,
            _ => functions.free = None,
        }
        // SAFETY: no function is called.
        let refused = unsafe { CAllocator::new(&functions) };
        assert_eq!(refused.err(), Some(Code::Argument));
    }
}
