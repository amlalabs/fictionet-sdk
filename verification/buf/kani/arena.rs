//! Kani proofs over `Arena`. Compiled only under `cargo kani -p
//! fictionet-buf`, as a child module of `buf/src/arena.rs`, so every
//! harness calls the production arena through its API and can write and
//! read its slots and free list.
//!
//! Each harness makes one call on any arena state the calls can reach,
//! and checks what must hold after it. The state is written straight into
//! the slots and the free list: up to `SLOTS` slots, each at any
//! generation, each holding a value or empty. It is a state the arena can
//! reach because it is built to the rules the arena keeps: an empty slot
//! has had a value removed, so its generation is above zero; the free list
//! holds every empty slot whose generation has not run out, and only empty
//! slots, highest index first; and the count is the number of slots in
//! use. An empty slot at the last generation may be on the free list or
//! not: it is free if its value was removed at the generation before, and
//! used up if it was removed at the last one. A slot's
//! value in the start state is its own index, and an insert puts in
//! `INSERTED`, so a value says which slot it was put in.
//!
//! The three claims, as each call keeps them:
//!
//! - A removed id never resolves. A remove leaves the slot's generation
//!   higher than the removed id's, or leaves the slot off the free list; an
//!   insert gives its id the slot's generation as it stands; and no call
//!   lowers a generation. So an id, once removed, is below its slot's
//!   generation for good, and no later value can be given it.
//! - An id never resolves to another value's slot. A get finds a value
//!   only through the id of the slot that holds it, and an insert or a
//!   remove changes what no other id resolves to.
//! - The count matches the slots in use. After every call the state is
//!   again one the arena can reach, by the rules above.
//!
//! An insert also takes the lowest free slot, or a new one when none is
//! free. A remove through an id that resolves to nothing changes nothing.
//!
//! The orderings, "after any sequence of calls", are the work of the
//! exploration of the arena in `fictionet-explore`, which runs the real
//! arena through every order of a few calls. These harnesses are the
//! induction step for every state up to `SLOTS` slots, with no bound on
//! the generations.
//!
//! The arena's slots and free list are `Seq`s, which under Kani are arrays
//! of `FIXED_PLACES` places, and every loop is unrolled to the harness's
//! bound, which is kept at 7 for that reason.

use super::*;
use crate::store::FIXED_PLACES;

/// The most slots a start state has. An insert may add one more, so this
/// is one less than the places a `Seq` has under Kani.
const SLOTS: usize = FIXED_PLACES - 1;

/// What an insert puts in. A start state's values are slot indices, all
/// below this.
const INSERTED: u32 = 100;

/// Any arena state the calls can reach, with up to `SLOTS` slots.
fn any_arena() -> Arena<u32> {
    let mut arena = Arena::<_>::with_capacity(FIXED_PLACES);
    let slots: usize = kani::any();
    kani::assume(slots <= SLOTS);
    for index in 0..SLOTS {
        if index < slots {
            let generation: u32 = kani::any();
            let full: bool = kani::any();
            // A slot is made by an insert, so an empty one has had its
            // value removed, which moved its generation on.
            kani::assume(full || generation > 0);
            arena.slots.push(Slot {
                generation,
                value: full.then_some(index as u32),
            });
        }
    }
    for index in (0..SLOTS).rev() {
        // An empty slot at the last generation is free if its value was
        // removed at the generation before, and used up if it was removed
        // at the last one; either can be.
        let used_up: bool = kani::any();
        if let Some(slot) = arena.slots.get(index)
            && slot.value.is_none()
            && (slot.generation < u32::MAX || !used_up)
        {
            arena.free.push(index as u32);
        }
    }
    arena.live = in_use(&arena);
    arena
}

/// How many slots hold a value.
fn in_use(arena: &Arena<u32>) -> u32 {
    let mut count = 0;
    for index in 0..FIXED_PLACES {
        if arena
            .slots
            .get(index)
            .is_some_and(|slot| slot.value.is_some())
        {
            count += 1;
        }
    }
    count
}

/// Whether `index` is on the free list.
fn listed_free(arena: &Arena<u32>, index: usize) -> bool {
    arena.free.iter().any(|&free| free as usize == index)
}

/// Any id: one of a slot the arena has, or one past them, at any
/// generation. Every index past the last slot resolves to nothing in the
/// same way.
fn any_id() -> Id<u32> {
    let index: u32 = kani::any();
    kani::assume(index as usize <= FIXED_PLACES);
    Id::new(index, kani::any())
}

/// Checks that the state is one the arena can reach: every empty slot has
/// a generation above zero; the free list holds every empty slot whose
/// generation has not run out, and holds only empty slots, highest index
/// first; and the count is the number of slots in use.
fn assert_reachable(arena: &Arena<u32>) {
    for index in 0..FIXED_PLACES {
        if let Some(slot) = arena.slots.get(index)
            && slot.value.is_none()
        {
            assert!(slot.generation > 0, "an empty slot at generation zero");
            if slot.generation < u32::MAX {
                assert!(
                    listed_free(arena, index),
                    "a free slot is not on the free list"
                );
            }
        }
    }
    for at in 0..FIXED_PLACES {
        if let Some(&index) = arena.free.get(at) {
            let empty = arena
                .slots
                .get(index as usize)
                .is_some_and(|slot| slot.value.is_none());
            assert!(empty, "the free list holds a slot that is not free");
        }
    }
    for at in 1..FIXED_PLACES {
        if let (Some(higher), Some(lower)) = (arena.free.get(at - 1), arena.free.get(at)) {
            assert!(higher > lower, "the free list is not highest index first");
        }
    }
    assert_eq!(
        arena.live,
        in_use(arena),
        "the count is not the slots in use"
    );
}

/// Checks that no slot's generation went down from `before`.
fn assert_no_generation_lowered(before: &Arena<u32>, after: &Arena<u32>) {
    for index in 0..FIXED_PLACES {
        if let (Some(was), Some(is)) = (before.slots.get(index), after.slots.get(index)) {
            assert!(is.generation >= was.generation, "a generation went down");
        }
    }
}

/// An insert, on any state the arena can reach: it takes the lowest free
/// slot, or a new one when none is free; its id has that slot's generation
/// and resolves to the value put in; every other id resolves as it did;
/// and the state is again one the arena can reach.
///
/// Controls: with `insert` leaving the slot it takes on the free list, the
/// state is no longer one the arena can reach.
#[kani::proof]
#[kani::unwind(7)]
fn an_insert_keeps_every_claim() {
    let mut arena = any_arena();
    let before = arena.fork();
    let slots = before.slots.len();
    // The free slots, read from the slots: an empty one below the last
    // generation is free, and only the free list says whether an empty one
    // at the last generation is.
    let mut lowest = slots;
    let mut free = 0;
    for index in (0..SLOTS).rev() {
        if let Some(slot) = before.slots.get(index)
            && slot.value.is_none()
            && (slot.generation < u32::MAX || listed_free(&before, index))
        {
            lowest = index;
            free += 1;
        }
    }
    kani::cover!(free >= 2, "the insert chose among two free slots");
    kani::cover!(lowest == slots, "the insert made a new slot");
    kani::cover!(
        before
            .slots
            .get(lowest)
            .is_some_and(|slot| slot.generation == u32::MAX),
        "the insert reused a free slot at the last generation"
    );

    let id = arena.insert(INSERTED);
    assert_eq!(
        id.index as usize, lowest,
        "an insert did not take the lowest free slot"
    );
    let generation = before.slots.get(lowest).map_or(0, |slot| slot.generation);
    assert_eq!(
        id.generation, generation,
        "an insert gave its id another generation"
    );
    assert_eq!(arena.get(id), Some(&INSERTED));

    let other = any_id();
    if other != id {
        assert_eq!(
            arena.get(other),
            before.get(other),
            "an insert changed another id"
        );
    }
    assert_no_generation_lowered(&before, &arena);
    assert_reachable(&arena);
}

/// A remove of a value that is in the arena, on any state the arena can
/// reach: it hands the value back; the removed id resolves to nothing; the
/// slot's generation is then higher than the id's, or the slot is not
/// free; every other id resolves as it did; and the state is again one the
/// arena can reach.
///
/// Controls: without the generation bump, the slot is free at the removed
/// id's generation. With the free list kept unsorted, it is no longer
/// highest index first.
#[kani::proof]
#[kani::unwind(7)]
fn a_remove_of_a_live_id_keeps_every_claim() {
    let mut arena = any_arena();
    let before = arena.fork();
    let index: usize = kani::any();
    kani::assume(index < SLOTS);
    let generation = match arena.slots.get(index) {
        Some(slot) if slot.value.is_some() => slot.generation,
        _ => {
            kani::assume(false);
            return;
        }
    };
    let id = Id::new(index as u32, generation);
    kani::cover!(
        generation == u32::MAX,
        "the slot was at its last generation"
    );
    kani::cover!(arena.free.len() >= 2, "two other slots were free");

    assert_eq!(arena.remove(id), Some(index as u32));
    assert!(arena.get(id).is_none(), "a removed id resolved");
    assert!(arena.get_mut(id).is_none());
    let slot = arena.slots.get(index).map(|slot| slot.generation);
    assert!(
        slot.is_some_and(|after| after > generation) || !listed_free(&arena, index),
        "a removed slot is free at a generation no higher than its old id's"
    );

    let other = any_id();
    if other != id {
        assert_eq!(
            arena.get(other),
            before.get(other),
            "a remove changed another id"
        );
    }
    assert_no_generation_lowered(&before, &arena);
    assert_reachable(&arena);
    assert!(arena.remove(id).is_none(), "a removed id removed something");
}

/// A remove through an id that resolves to nothing, on any state the arena
/// can reach: it hands nothing back and changes nothing.
#[kani::proof]
#[kani::unwind(7)]
fn a_remove_through_a_dead_id_changes_nothing() {
    let mut arena = any_arena();
    let before = arena.fork();
    let id = any_id();
    kani::assume(arena.get(id).is_none());
    kani::cover!(
        (id.index as usize) < arena.slots.len(),
        "the dead id names a slot the arena has"
    );

    assert!(arena.remove(id).is_none());
    assert_eq!(arena.live, before.live, "a dead remove changed the count");
    assert_eq!(arena.free.len(), before.free.len());
    for at in 0..FIXED_PLACES {
        assert_eq!(
            arena.free.get(at),
            before.free.get(at),
            "a dead remove changed the free list"
        );
        let (is, was) = (arena.slots.get(at), before.slots.get(at));
        assert_eq!(is.is_some(), was.is_some());
        if let (Some(is), Some(was)) = (is, was) {
            assert_eq!(
                is.generation, was.generation,
                "a dead remove changed a generation"
            );
            assert_eq!(is.value, was.value, "a dead remove changed a value");
        }
    }
}

/// A get, on any state the arena can reach: an id finds a value only when
/// its slot holds one at the id's generation, and then finds that slot's
/// value. `get_mut` finds the same.
#[kani::proof]
#[kani::unwind(7)]
fn a_get_finds_only_its_own_slots_value() {
    let mut arena = any_arena();
    let id = any_id();
    let expected = match arena.slots.get(id.index as usize) {
        Some(slot) if slot.generation == id.generation => slot.value,
        _ => None,
    };
    kani::cover!(expected.is_some(), "the id resolves");
    assert_eq!(
        arena.get(id).copied(),
        expected,
        "a get found another value"
    );
    assert_eq!(arena.get_mut(id).copied(), expected);
    if let Some(value) = expected {
        assert_eq!(value, id.index, "an id resolved to another slot's value");
    }
}

/// One slot, started at any generation, the last one included, has its
/// value removed and the slot used again. The rule a remove keeps is
/// checked as it stands: afterwards the slot's generation is higher than
/// the removed id's, or the slot is not free, so no later value can be
/// given the removed id. Then the old id resolves to nothing, and the new
/// value is reached by its own id.
///
/// The generation is set by writing the slot, which this module can do
/// as a child of the arena's; nothing is added to the arena for it.
///
/// Controls: a remove that moves the generation once and then stops
/// (`next.min(1)` for `next`) breaks the rule at generation one; a remove
/// that wraps the last generation round to zero (`wrapping_add` for
/// `checked_add`) breaks it at the last generation.
#[kani::proof]
#[kani::unwind(8)]
fn a_removed_id_never_resolves_at_any_generation() {
    let mut arena: Arena<u32> = Arena::with_capacity(2);
    arena.insert(0);
    let generation: u32 = kani::any();
    arena.slots.get_mut(0).unwrap().generation = generation;
    let old = Id::new(0, generation);
    assert_eq!(arena.get(old), Some(&0));
    assert_eq!(arena.remove(old), Some(0));
    assert!(
        arena.slots.get(0).unwrap().generation > generation
            || !arena.free.iter().any(|&free| free == 0),
        "a removed slot is free at a generation no higher than its old id's"
    );
    let new = arena.insert(1);
    kani::cover!(
        generation == u32::MAX,
        "the slot was at its last generation"
    );
    kani::cover!(new.index == 0, "the next value reused the slot");
    kani::cover!(new.index == 1, "the next value went to a new slot");
    assert!(arena.get(old).is_none(), "a removed id resolved");
    assert_eq!(arena.get(new), Some(&1));
    assert!(new != old);
}
