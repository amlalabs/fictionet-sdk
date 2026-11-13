//! Kani proofs over `Arena`. Compiled only under `cargo kani -p
//! fictionet-buf`, as a child module of `buf/src/arena.rs`, so every
//! harness calls the production arena through its API and can read its
//! slots to check what the API says about them.
//!
//! Each claim has two harnesses. One checks it after every order of
//! three calls from an empty arena. The other checks it after every order
//! of two calls following three inserts and then two removes, which leave
//! the middle value and two free slots: the first and the last value
//! removed in one order, and in the other. A call is an insert, a remove
//! of a value that is in the arena, or a remove through an id that
//! resolves to nothing: one whose value was removed, or one the arena
//! never gave out. Which value a call removes, and which id it tries, are
//! symbolic; the removes of the start are fixed. The value put in at the
//! `n`th insert is `n`, so a value says which insert put it there.
//!
//! Every insert, in the start and after it, checks that it took the
//! lowest free slot, or a new slot when none was free, with the free
//! slots read from the slots themselves. The start with two free slots is
//! there because three calls from empty never leave two slots free, so
//! that check would never have a choice to make, and whether an insert
//! takes its slot off the free list would go unchecked. Two inserts after
//! the start take both free slots. Covers show that an insert after the
//! start chose among two free slots, and that an insert took a slot freed
//! before the last one.
//!
//! The kinds of call are run in every order, one order after another,
//! and the choices inside them are left to the solver. That keeps the
//! length of every vector in a run fixed: an earlier version chose the
//! kind of each call symbolically, the lengths of the arena's vectors
//! became symbolic, and the solver ran out of memory at its 12 GiB cap
//! on their growth, as the layer proofs over `Slots` did. Larger bounds
//! in one formula ran out of memory too: all 81 orders of four calls from
//! empty, a start whose removes were chosen symbolically, and the empty
//! start together with all six orders of removing two of three values.
//! Each start alone takes about 300,000 steps of symbolic execution.
//!
//! The claims are checked after the last call. A get changes nothing, and
//! neither does a remove through an id that resolves to nothing, so the
//! orders that end in such calls cover the states fewer calls reach, and
//! gets need no turn of their own.

use super::*;

/// The kinds of call: an insert, a remove of a value that is here, and a
/// remove through an id that resolves to nothing.
const KINDS: usize = 3;

/// How many calls follow each start: three from empty, two after the
/// inserts and removes that leave two slots free.
const FROM_EMPTY: usize = 3;
const AFTER_START: usize = 2;

/// The inserts of a start with two slots free.
const START_INSERTS: usize = 3;

/// The empty start.
const EMPTY: [Option<[usize; 2]>; 1] = [None];

/// The starts with two slots free: three inserts, then the first and the
/// last value removed, in both orders.
const TWO_FREE: [Option<[usize; 2]>; 2] = [Some([0, 2]), Some([2, 0])];

/// The most inserts a run makes, and so the most slots.
const MOST: usize = START_INSERTS + AFTER_START;

/// An arena and what its callers know: the id each insert returned, by
/// the value it put in, and whether that value has been taken out. It
/// also notes, for the covers, whether an insert had two or more free
/// slots to choose from, and whether an insert took a slot freed before
/// the last one.
struct Run {
    arena: Arena<u32>,
    given: [Id<u32>; MOST],
    gone: [bool; MOST],
    inserts: usize,
    removes: usize,
    last_freed: Option<u32>,
    chose: bool,
    older_reused: bool,
}

impl Run {
    /// Runs `start`, then the calls of order `order`, the kind of the
    /// `n`th call being its `n`th digit in base `KINDS`. `None` if the
    /// order removes a value when none is here.
    fn of(start: Option<[usize; 2]>, order: usize) -> Option<Run> {
        let mut run = Run {
            arena: Arena::with_capacity(MOST),
            given: [Id::new(0, 0); MOST],
            gone: [false; MOST],
            inserts: 0,
            removes: 0,
            last_freed: None,
            chose: false,
            older_reused: false,
        };
        let calls = match start {
            Some(removes) => {
                for _ in 0..START_INSERTS {
                    run.insert();
                }
                for value in removes {
                    run.remove(value);
                }
                AFTER_START
            }
            None => FROM_EMPTY,
        };
        let mut digits = order;
        for _ in 0..calls {
            match digits % KINDS {
                0 => run.insert(),
                1 => {
                    if run.inserts == run.removes {
                        return None;
                    }
                    let value = run.any_kept();
                    run.remove(value);
                }
                _ => {
                    let id = run.any_id();
                    kani::assume(run.arena.get(id).is_none());
                    assert!(run.arena.remove(id).is_none());
                }
            }
            digits /= KINDS;
        }
        Some(run)
    }

    /// Inserts the next value, and checks that it took the lowest free
    /// slot, or a new slot after the last when none was free. Which slots
    /// are free is read from the slots themselves, not from the free list:
    /// a slot is free when it holds no value and its generation has not
    /// run out.
    fn insert(&mut self) {
        let slots = self.arena.slots.len();
        let mut lowest = slots;
        let mut free = 0;
        for (index, slot) in self.arena.slots.iter().enumerate() {
            if slot.value.is_none() && slot.generation < u32::MAX {
                lowest = lowest.min(index);
                free += 1;
            }
        }
        let value = self.inserts as u32;
        let id = self.arena.insert(value);
        assert_eq!(
            id.index as usize, lowest,
            "an insert did not take the lowest free slot"
        );
        self.given[self.inserts] = id;
        self.inserts += 1;
        if free >= 2 {
            self.chose = true;
        }
        if (id.index as usize) < slots && self.last_freed != Some(id.index) {
            self.older_reused = true;
        }
    }

    /// Removes `value`, which is here.
    fn remove(&mut self, value: usize) {
        let id = self.given[value];
        assert_eq!(self.arena.remove(id), Some(value as u32));
        self.gone[value] = true;
        self.removes += 1;
        self.last_freed = Some(id.index);
    }

    /// A value put in and not taken out, by the insert that put it in.
    fn any_kept(&self) -> usize {
        let value: usize = kani::any();
        kani::assume(value < self.inserts && !self.gone[value]);
        value
    }

    /// An id the arena gave out, or one it did not. A run makes at most
    /// `MOST` slots, and every index past the last slot resolves to
    /// nothing in the same way, so an id that was not given out has any
    /// index up to `MOST` and any generation.
    fn any_id(&self) -> Id<u32> {
        if self.inserts > 0 && kani::any() {
            let pick: usize = kani::any();
            kani::assume(pick < self.inserts);
            self.given[pick]
        } else {
            let index: u32 = kani::any();
            kani::assume(index as usize <= MOST);
            Id::new(index, kani::any())
        }
    }
}

/// Runs every order of calls after each of `starts`, and hands each run
/// that keeps to its calls to `check`. After a start with two free slots,
/// covers show that an insert in the calls that follow chose among two
/// or more free slots, and that an insert took a slot freed before the
/// last one.
fn every_run(starts: &[Option<[usize; 2]>], check: fn(Run)) {
    for &start in starts {
        let calls = if start.is_some() {
            AFTER_START
        } else {
            FROM_EMPTY
        };
        for order in 0..KINDS.pow(calls as u32) {
            let Some(run) = Run::of(start, order) else {
                continue;
            };
            if start.is_some() {
                kani::cover!(run.chose, "an insert chose among two free slots");
                kani::cover!(
                    run.older_reused,
                    "an insert took a slot freed before the last one"
                );
            }
            check(run);
        }
    }
}

/// Once a value is removed, the id it was given resolves to nothing:
/// `get`, `get_mut` and `remove` through it all find nothing, whatever
/// calls came after, including inserts that reuse its slot.
fn a_removed_id_resolves_to_nothing(mut run: Run) {
    if run.removes == 0 {
        return;
    }
    let removed: usize = kani::any();
    kani::assume(removed < run.inserts && run.gone[removed]);
    let id = run.given[removed];
    let reused = run.arena.slots[id.index as usize].value.is_some();
    kani::cover!(reused, "a removed id's slot holds a later value");
    assert!(run.arena.get(id).is_none(), "a removed id resolved");
    assert!(run.arena.get_mut(id).is_none());
    assert!(run.arena.remove(id).is_none());
}

/// An id, given out or not, resolves only to the value whose insert
/// returned that very id, and only while it is in the arena; and each
/// value in the arena is reached by its own id.
fn an_id_resolves_only_to_its_own_value(mut run: Run) {
    let id = run.any_id();
    if let Some(&value) = run.arena.get(id) {
        kani::cover!(true, "an id resolved");
        assert_eq!(run.given[value as usize], id);
        assert!(!run.gone[value as usize]);
    }
    if let Some(&mut value) = run.arena.get_mut(id) {
        kani::cover!(true, "an id resolved to change");
        assert_eq!(run.given[value as usize], id);
    }
    if run.inserts > run.removes {
        let kept = run.any_kept();
        assert_eq!(
            run.arena.get(run.given[kept]),
            Some(&(kept as u32)),
            "a value is not reached by its own id"
        );
    }
}

/// The arena's count of values is the number of slots that hold one, and
/// the number of values put in and not taken out.
fn the_count_is_the_slots_in_use(run: Run) {
    let in_use = run
        .arena
        .slots
        .iter()
        .filter(|slot| slot.value.is_some())
        .count();
    assert_eq!(
        run.arena.live as usize, in_use,
        "the count is not the slots in use"
    );
    assert_eq!(run.arena.len(), run.inserts - run.removes);
}

/// [`a_removed_id_resolves_to_nothing`], from empty.
///
/// Control: without the generation bump in `remove`, the next insert into
/// the slot makes the old id resolve to the new value, and the first
/// assertion fails.
#[kani::proof]
#[kani::unwind(28)]
fn a_removed_id_never_resolves() {
    every_run(&EMPTY, a_removed_id_resolves_to_nothing);
}

/// [`a_removed_id_resolves_to_nothing`], with two slots free.
///
/// Control: the generation bump, as above.
#[kani::proof]
#[kani::unwind(28)]
fn a_removed_id_never_resolves_with_two_free() {
    every_run(&TWO_FREE, a_removed_id_resolves_to_nothing);
}

/// [`an_id_resolves_only_to_its_own_value`], from empty.
#[kani::proof]
#[kani::unwind(28)]
fn an_id_never_resolves_to_another_values_slot() {
    every_run(&EMPTY, an_id_resolves_only_to_its_own_value);
}

/// [`an_id_resolves_only_to_its_own_value`], with two slots free.
///
/// Control: with `insert` leaving the slot it takes on the free list, the
/// next insert puts its value in the same slot, and the value that was
/// there is reached by its id no more.
#[kani::proof]
#[kani::unwind(28)]
fn an_id_never_resolves_to_another_values_slot_with_two_free() {
    every_run(&TWO_FREE, an_id_resolves_only_to_its_own_value);
}

/// [`the_count_is_the_slots_in_use`], from empty.
#[kani::proof]
#[kani::unwind(28)]
fn live_matches_the_slots_in_use() {
    every_run(&EMPTY, the_count_is_the_slots_in_use);
}

/// [`the_count_is_the_slots_in_use`], with two slots free.
///
/// Control: the free list, as above. Two inserts count two values while
/// one slot holds a value.
#[kani::proof]
#[kani::unwind(28)]
fn live_matches_the_slots_in_use_with_two_free() {
    every_run(&TWO_FREE, the_count_is_the_slots_in_use);
}
