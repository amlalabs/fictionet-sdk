//! Blocks on allocators that count, refuse and check.
#![allow(clippy::unwrap_used)]

use std::alloc::{AllocError, Allocator, Global, Layout};
use std::cell::{Cell, RefCell};
use std::panic::{AssertUnwindSafe, catch_unwind};
use std::ptr::NonNull;
use std::rc::Rc;

use fictionet_block::{Block, Boxed, Filling, Table};

/// Refuses the request numbered `refuse`, and holds every block to the
/// layout it was made with.
#[derive(Default)]
struct Ledger {
    asked: Cell<usize>,
    refuse: Cell<Option<usize>>,
    live: RefCell<Vec<(NonNull<u8>, Layout)>>,
}

// SAFETY: the blocks are the global allocator's.
unsafe impl Allocator for Ledger {
    fn allocate(&self, layout: Layout) -> Result<NonNull<[u8]>, AllocError> {
        assert_ne!(layout.size(), 0, "nothing is asked for no octets");
        let request = self.asked.replace(self.asked.get() + 1);
        if self.refuse.get() == Some(request) {
            return Err(AllocError);
        }
        let block = Global.allocate(layout)?;
        self.live.borrow_mut().push((block.cast(), layout));
        Ok(block)
    }

    unsafe fn deallocate(&self, first: NonNull<u8>, layout: Layout) {
        let at = self
            .live
            .borrow()
            .iter()
            .position(|&block| block == (first, layout))
            .expect("a live block, with the layout it was made with");
        self.live.borrow_mut().swap_remove(at);
        // SAFETY: the block is the global allocator's, of this layout.
        unsafe { Global.deallocate(first, layout) };
    }
}

impl Ledger {
    fn live(&self) -> usize {
        self.live.borrow().len()
    }
}

#[repr(align(64))]
#[derive(Clone, Debug, PartialEq)]
struct Wide(u8);

#[test]
fn a_block_holds_what_was_put_in() {
    let ledger = Ledger::default();
    let mut octets = Block::repeat(7u8, 5, &ledger).unwrap();
    octets[4] = 9;
    octets.as_mut()[0] = 1;
    assert_eq!(octets.as_ref(), [1, 7, 7, 7, 9]);
    let wide = Block::repeat(Wide(3), 2, &ledger).unwrap();
    assert_eq!(*wide, [Wide(3), Wide(3)]);
    assert_eq!(wide.as_ptr().addr() % 64, 0);
    assert_eq!(ledger.live(), 2);
    drop((octets, wide));
    assert_eq!(ledger.live(), 0);
}

#[test]
fn repeat_fills_every_place_or_leaves_nothing() {
    for places in [0, 1, 2, 5] {
        let ledger = Ledger::default();
        let value = Rc::new(7);
        let block = Block::repeat(Rc::clone(&value), places, &ledger).unwrap();
        assert_eq!(*block, vec![Rc::clone(&value); places]);
        // One value for each place, and `value` itself.
        assert_eq!(Rc::strong_count(&value), places + 1);
        drop(block);
        assert_eq!((Rc::strong_count(&value), ledger.live()), (1, 0));
    }
    for places in [1, 2, 5] {
        let ledger = Ledger::default();
        ledger.refuse.set(Some(0));
        let value = Rc::new(7);
        assert!(Block::repeat(Rc::clone(&value), places, &ledger).is_err());
        assert_eq!((Rc::strong_count(&value), ledger.live()), (1, 0));
    }
}

#[test]
fn repeat_keeps_what_was_pushed_and_fills_the_rest() {
    for places in 0..=4 {
        for pushed in 0..=places {
            let ledger = Ledger::default();
            let value = Rc::new(7);
            let mut rows = Filling::new(places, &ledger).unwrap();
            for at in 0..pushed {
                rows.push(Rc::new(at)).unwrap();
            }
            let block = rows.repeat(Rc::clone(&value));
            let rest = std::iter::repeat_n(7, places - pushed);
            assert!(block.iter().map(|row| **row).eq((0..pushed).chain(rest)));
            assert_eq!(Rc::strong_count(&value), places - pushed + 1);
        }
    }
}

#[test]
fn no_octets_ask_the_allocator_nothing() {
    let ledger = Ledger::default();
    assert!(Block::repeat(0u8, 0, &ledger).unwrap().is_empty());
    assert_eq!(Block::repeat((), 1000, &ledger).unwrap().len(), 1000);
    assert!(Filling::<(), _>::new(usize::MAX, &ledger).is_ok());
    assert_eq!(ledger.asked.get(), 0);
}

#[test]
fn a_refusal_is_an_answer() {
    let ledger = Ledger::default();
    ledger.refuse.set(Some(0));
    assert!(Block::repeat(0u8, 5, &ledger).is_err());
    assert!(Filling::<u8, _>::new(5, &ledger).is_ok());
    assert!(Filling::<u64, _>::new(usize::MAX, &ledger).is_err());
    assert!(Filling::<u8, _>::new(usize::MAX, &ledger).is_err());
    assert_eq!(ledger.asked.get(), 2, "too large a layout is not asked for");
    assert_eq!(ledger.live(), 0);
}

#[test]
fn a_filling_becomes_a_block_when_full() {
    let ledger = Ledger::default();
    let counted = Rc::new(());
    let mut rows = Filling::new(2, &ledger).unwrap();
    assert!(rows.is_empty());
    rows.push(Rc::clone(&counted)).unwrap();
    let mut rows = rows.full().unwrap_err();
    rows.push(Rc::clone(&counted)).unwrap();
    assert_eq!(rows.len(), 2);
    assert!(rows.push(Rc::clone(&counted)).is_err());
    assert_eq!(Rc::strong_count(&counted), 3);
    let rows = rows.full().unwrap();
    assert_eq!(Rc::strong_count(&counted), 3);
    drop(rows);
    assert_eq!(Rc::strong_count(&counted), 1);

    let mut left = Filling::new(3, &ledger).unwrap();
    left.push(Rc::clone(&counted)).unwrap();
    drop(left);
    assert_eq!(Rc::strong_count(&counted), 1);
    assert_eq!(ledger.live(), 0);
}

/// Room for one more value in `table`.
fn make_room<T>(table: &mut Table<T, &Ledger>) -> Result<(), AllocError> {
    if table.is_full() {
        table.grow(table.more_places())
    } else {
        Ok(())
    }
}

#[test]
fn a_table_grows_and_keeps_what_is_in_it() {
    let ledger = Ledger::default();
    let mut table = Table::from(Filling::new(0, &ledger).unwrap());
    for value in 0..100u8 {
        make_room(&mut table).unwrap();
        table.push(Wide(value)).unwrap();
    }
    assert!((0..100).map(Wide).eq(table.as_ref().iter().cloned()));
    assert_eq!(table.as_ref().as_ptr().addr() % 64, 0);
    assert_eq!(ledger.live(), 1, "the smaller blocks went back");
    assert_eq!(ledger.asked.get(), 8, "1, 2, 4 and on to 128 places");
    drop(table);
    assert_eq!(ledger.live(), 0);
}

#[test]
fn a_table_that_is_refused_room_is_as_it_was() {
    let ledger = Ledger::default();
    let counted = Rc::new(());
    let mut table = Table::from(Filling::new(2, &ledger).unwrap());
    for _ in 0..2 {
        make_room(&mut table).unwrap();
        table.push(Rc::clone(&counted)).unwrap();
    }
    assert_eq!(ledger.asked.get(), 1, "the first two have room already");
    ledger.refuse.set(Some(1));
    assert!(make_room(&mut table).is_err());
    assert!(table.push(Rc::clone(&counted)).is_err());
    assert_eq!(table.len(), 2);
    assert_eq!(Rc::strong_count(&counted), 3);

    make_room(&mut table).unwrap();
    table.push(Rc::clone(&counted)).unwrap();
    assert_eq!(
        Rc::strong_count(&counted),
        4,
        "a later request may be granted"
    );
    drop(table);
    assert_eq!(Rc::strong_count(&counted), 1);
    assert_eq!(ledger.live(), 0);
}

/// A table with the values 1 and 2 and room for `places`.
fn one_and_two(places: usize, ledger: &Ledger) -> Table<u8, &Ledger> {
    let mut filling = Filling::new(places, ledger).unwrap();
    filling.push(1).unwrap();
    filling.push(2).unwrap();
    Table::from(filling)
}

#[test]
fn a_table_has_the_places_it_was_granted() {
    let ledger = Ledger::default();
    let mut table = one_and_two(2, &ledger);
    table.grow(5).unwrap();
    for value in 3..=5 {
        table.push(value).unwrap();
    }
    assert_eq!(table.as_ref(), [1, 2, 3, 4, 5]);
    assert_eq!(ledger.asked.get(), 2, "one block of 2, one of 5");
}

#[test]
fn a_refused_table_keeps_its_places_too() {
    let ledger = Ledger::default();
    let mut table = one_and_two(3, &ledger);
    ledger.refuse.set(Some(1));
    assert!(table.grow(5).is_err());
    assert_eq!(table.as_ref(), [1, 2]);
    table.push(3).unwrap();
    assert_eq!(table.push(4), Err(4));
}

#[test]
fn a_clone_of_a_table_has_the_same_room() {
    let ledger = Ledger::default();
    let table = one_and_two(3, &ledger);
    let mut copy = table.clone();
    copy.push(3).unwrap();
    assert_eq!(copy.push(4), Err(4));
    assert_eq!(
        (table.as_ref(), copy.as_ref()),
        (&[1, 2][..], &[1, 2, 3][..])
    );
    assert_eq!(ledger.live(), 2);
}

#[test]
fn a_table_of_values_without_size_asks_nothing() {
    let ledger = Ledger::default();
    let mut table = Table::from(Filling::new(0, &ledger).unwrap());
    for _ in 0..5 {
        make_room(&mut table).unwrap();
        table.push(()).unwrap();
    }
    assert_eq!(table.len(), 5);
    assert_eq!(ledger.asked.get(), 0);
}

/// Its `clone` panics when no clones are left, and its drop when `bad`.
struct Fragile {
    left: Rc<Cell<usize>>,
    bad: bool,
}

impl Fragile {
    fn new(left: &Rc<Cell<usize>>) -> Self {
        Self {
            left: Rc::clone(left),
            bad: false,
        }
    }
}

impl Clone for Fragile {
    fn clone(&self) -> Self {
        self.left
            .set(self.left.get().checked_sub(1).expect("a clone left"));
        Self::new(&self.left)
    }
}

impl Drop for Fragile {
    fn drop(&mut self) {
        assert!(!self.bad, "a value that does not drop");
    }
}

#[test]
fn a_clone_that_panics_leaves_nothing() {
    let ledger = Ledger::default();
    let left = Rc::new(Cell::new(2));
    let value = Fragile::new(&left);
    let repeat = || Block::repeat(value, 5, &ledger).is_ok();
    assert!(catch_unwind(AssertUnwindSafe(repeat)).is_err());
    assert_eq!((Rc::strong_count(&left), ledger.live()), (1, 0));

    left.set(3);
    let block = Block::repeat(Fragile::new(&left), 3, &ledger).unwrap();
    assert!(catch_unwind(AssertUnwindSafe(|| block.clone().len())).is_err());
    assert_eq!((Rc::strong_count(&left), ledger.live()), (4, 1));
    drop(block);
    assert_eq!((Rc::strong_count(&left), ledger.live()), (1, 0));
}

#[test]
fn a_drop_that_panics_gives_the_block_back() {
    let ledger = Ledger::default();
    let left = Rc::new(Cell::new(0));
    let mut rows = Filling::new(3, &ledger).unwrap();
    for at in 0..3 {
        let mut value = Fragile::new(&left);
        value.bad = at == 1;
        assert!(rows.push(value).is_ok());
    }
    assert!(catch_unwind(AssertUnwindSafe(|| drop(rows))).is_err());
    assert_eq!((Rc::strong_count(&left), ledger.live()), (1, 0));
}

#[test]
fn a_clone_has_memory_of_its_own() {
    let ledger = Ledger::default();
    let one = Block::repeat(4u32, 3, &ledger).unwrap();
    let mut two = one.clone();
    two[0] = 5;
    assert_eq!(*one, [4, 4, 4]);
    assert_eq!(*two, [5, 4, 4]);
    assert_eq!(ledger.live(), 2);
}

#[test]
fn one_value_has_memory_of_its_own() {
    let ledger = Ledger::default();
    let mut one = Boxed::new([4u32; 3], &ledger).unwrap();
    let two = one.clone();
    one[0] = 5;
    assert_eq!((*one, *two), ([5, 4, 4], [4, 4, 4]));
    assert_eq!(ledger.live(), 2);
    drop((one, two));
    assert_eq!(ledger.live(), 0);
}

#[test]
fn a_room_gives_one_value_when_it_has_a_place_and_none_in_it() {
    let ledger = Ledger::default();
    assert!(Filling::new(0, &ledger).unwrap().boxed(4u32).is_none());
    let mut begun = Filling::new(2, &ledger).unwrap();
    begun.push(4u32).unwrap();
    assert!(begun.boxed(5).is_none());
    assert_eq!(ledger.live(), 0);
}
