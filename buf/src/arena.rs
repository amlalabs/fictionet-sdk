//! Typed ids into arenas: how one part of a world names another without
//! holding it.

use std::cmp::Ordering;
use std::fmt;
use std::hash::{Hash, Hasher};
use std::marker::PhantomData;

use crate::{Audit, FIXED_PLACES, Fork, Held, Seq};

#[cfg(all(verus_keep_ghost, verus_arena))]
use vstd::prelude::*;

/// The covariant marker owns no value and imposes no thread-safety bounds.
/// Its function pointer type is opaque to Verus.
#[cfg_attr(all(verus_keep_ghost, verus_arena), verus_verify)]
#[cfg_attr(all(verus_keep_ghost, verus_arena), verifier::external_body)]
#[cfg_attr(
    all(verus_keep_ghost, verus_arena),
    verifier::accept_recursive_types(T)
)]
struct IdType<T>(PhantomData<fn() -> T>);

impl<T> Clone for IdType<T> {
    fn clone(&self) -> Self {
        *self
    }
}

impl<T> Copy for IdType<T> {}

#[cfg_attr(all(verus_keep_ghost, verus_arena), verus_verify)]
impl<T> IdType<T> {
    /// Constructs only the zero-sized marker, with no identifier semantics.
    /// The marker has no size, so it has one value; the Verus proofs
    /// trust that, and the assertion has the compiler check it.
    #[cfg_attr(all(verus_keep_ghost, verus_arena), verifier::external_body)]
    const fn new() -> Self {
        const { assert!(std::mem::size_of::<Self>() == 0) };
        IdType(PhantomData)
    }
}

/// The name of a value in an [`Arena`]: the slot it sits in, and which of
/// the values that slot has held.
///
/// An id is plain data. It is `Copy` whatever `T` is, and it holds nothing
/// of the value it names, so a part can keep ids of values another part
/// owns. Once the value is removed the id resolves to nothing, even after
/// the slot holds another value.
///
/// Ids order by slot and then by generation, the order an arena iterates
/// in.
#[cfg_attr(all(verus_keep_ghost, verus_arena), verus_verify)]
pub struct Id<T> {
    index: u32,
    generation: u32,
    _of: IdType<T>,
}

#[cfg_attr(all(verus_keep_ghost, verus_arena), verus_verify)]
impl<T> Id<T> {
    #[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(result =>
        ensures result.slot_index() == index as usize, result.slot_generation() == generation
    ))]
    pub(crate) const fn new(index: u32, generation: u32) -> Id<T> {
        Id {
            index,
            generation,
            _of: IdType::new(),
        }
    }

    /// The slot the id names. Ids of values that sat in the same slot,
    /// one after another, have the same index, and an arena's slots are
    /// numbered from zero with no gaps, so a value kept beside an arena
    /// can sit at its id's index in a sequence.
    #[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(result =>
        ensures result == self.slot_index()
    ))]
    pub const fn index(self) -> usize {
        self.index as usize
    }

    /// Which of the values its slot has held the id names: the slot's
    /// generation when the value was put in.
    #[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(result =>
        ensures result == self.slot_generation()
    ))]
    pub const fn generation(self) -> u32 {
        self.generation
    }

    /// The id of the same slot at `generation`. For a checker that
    /// renumbers the generations in a state it keys, through
    /// [`Arena::renumber`]; an id made this way names whatever the slot
    /// holds at that generation, which is no value an arena gave it.
    #[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(result =>
        ensures result.slot_index() == self.slot_index(), result.slot_generation() == generation
    ))]
    pub const fn renumbered(self, generation: u32) -> Id<T> {
        Id::new(self.index, generation)
    }

    /// The id of the same slot and generation, read as an id of `U`: for
    /// a crate that names a value kept in an arena whose value type it
    /// cannot name, as this crate names a world's buffers
    /// ([`BufferId`](crate::BufferId)) while the world keeps their arena.
    /// The arena that gave the id out reads it back the same way.
    #[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(result =>
        ensures result.slot_index() == self.slot_index(), result.slot_generation() == self.slot_generation()
    ))]
    pub const fn cast<U>(self) -> Id<U> {
        Id::new(self.index, self.generation)
    }

    /// An id that names nothing in any arena: its slot index is
    /// `u32::MAX`, one past the last slot an arena can have, since an
    /// arena has at most `u32::MAX` slots, numbered from zero. No arena
    /// gives it out, and it resolves to nothing in every arena. For a
    /// call that must hand back an id but made nothing.
    #[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(result =>
        ensures result.slot_index() == u32::MAX
    ))]
    pub const fn detached() -> Id<T> {
        Id::new(u32::MAX, 0)
    }
}

impl<T> Clone for Id<T> {
    fn clone(&self) -> Id<T> {
        *self
    }
}

impl<T> Copy for Id<T> {}

#[cfg_attr(all(verus_keep_ghost, verus_arena), verus_verify)]
impl<T> PartialEq for Id<T> {
    #[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(result =>
        ensures result == (self.slot_index() == other.slot_index()
            && self.slot_generation() == other.slot_generation())
    ))]
    fn eq(&self, other: &Id<T>) -> bool {
        (self.index, self.generation) == (other.index, other.generation)
    }
}

#[cfg_attr(all(verus_keep_ghost, verus_arena), verus_verify)]
impl<T> Eq for Id<T> {}

/// The comparison is written out, not taken from `cmp`. Verus checks
/// `cmp` against the order's specification only if it reads the
/// specification first, and a call from here to `cmp` led it to read
/// `cmp` first (`verification/verus/README.md`, "Trust boundary"). Verus
/// proves that both give the order of `id_order`, so they agree.
#[cfg_attr(all(verus_keep_ghost, verus_arena), verus_verify)]
#[allow(clippy::non_canonical_partial_ord_impl)]
impl<T> PartialOrd for Id<T> {
    fn partial_cmp(&self, other: &Id<T>) -> Option<Ordering> {
        let ordering = (self.index, self.generation).cmp(&(other.index, other.generation));
        #[cfg(all(verus_keep_ghost, verus_arena))]
        proof! { verus_proofs::pair_order(*self, *other, ordering); }
        Some(ordering)
    }
}

#[cfg_attr(all(verus_keep_ghost, verus_arena), verus_verify)]
impl<T> Ord for Id<T> {
    fn cmp(&self, other: &Id<T>) -> Ordering {
        let ordering = (self.index, self.generation).cmp(&(other.index, other.generation));
        #[cfg(all(verus_keep_ghost, verus_arena))]
        proof! { verus_proofs::pair_order(*self, *other, ordering); }
        ordering
    }
}

impl<T> Hash for Id<T> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.index.hash(state);
        self.generation.hash(state);
    }
}

impl<T> fmt::Debug for Id<T> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("Id")
            .field("index", &self.index)
            .field("generation", &self.generation)
            .finish()
    }
}

/// An id forks to itself: it names the forked value in the forked arena.
impl<T> Fork for Id<T> {
    fn fork(&self) -> Id<T> {
        *self
    }
}

/// An id holds nothing of what it names.
impl<T> Audit for Id<T> {
    fn audit(&self, _: &mut Held) {}
}

/// Values reached by [`Id`]s: a list of slots, each holding a value or
/// free, with a generation that moves on every time its value is removed.
///
/// Everything an arena does follows from its calls alone, so two runs
/// that make the same calls get the same ids. A new value takes the free
/// slot with the lowest index, or a new slot after the last one when none
/// is free. [`iter`](Self::iter) goes in index order.
///
/// To reuse the lowest index first, the free indices are kept sorted,
/// highest first, so `insert` takes the lowest from the end at no extra
/// cost. `remove` finds its index's place by binary search and moves the
/// free indices lower than it up by one place, so it costs one move for
/// each free slot with a lower index.
///
/// A slot whose generation has reached `u32::MAX` is not used again once
/// its value is removed: a generation never repeats, so an id taken from
/// a slot never resolves again after its value has gone.
///
/// The slots and the free list are [`Seq`]s of proof size `N`, so under
/// Kani an arena holds at most `N` slots, [`FIXED_PLACES`] unless its
/// declaration says otherwise, and panics past that.
///
/// Two arenas are equal when they hold the same values in the same slots,
/// at the same generations, with the same free slots in the same order.
/// Equal arenas answer every call the same way, which is what lets a
/// search over arenas tell two states apart.
#[derive(PartialEq, Eq, Hash)]
#[cfg_attr(all(verus_keep_ghost, verus_arena), verus_verify)]
pub struct Arena<T, const N: usize = FIXED_PLACES> {
    slots: Seq<Slot<T>, N>,
    free: Seq<u32, N>,
    live: u32,
}

/// One place in an arena: the value it holds, if any, and the generation
/// of the id that names it.
#[derive(Fork, PartialEq, Eq, Hash)]
#[cfg_attr(all(verus_keep_ghost, verus_arena), verus_verify)]
struct Slot<T> {
    generation: u32,
    value: Option<T>,
}

#[cfg_attr(all(verus_keep_ghost, verus_arena), verus_verify)]
pub(crate) struct ArenaIter<'a, T, const N: usize> {
    arena: &'a Arena<T, N>,
    at: usize,
    marker: IdType<T>,
}

#[cfg_attr(all(verus_keep_ghost, verus_arena), verus_verify)]
impl<'a, T, const N: usize> Iterator for ArenaIter<'a, T, N> {
    type Item = (Id<T>, &'a T);

    fn next(&mut self) -> Option<Self::Item> {
        self.advance()
    }

    fn size_hint(&self) -> (usize, Option<usize>) {
        #[cfg(all(verus_keep_ghost, verus_arena))]
        proof! { self.remaining_fit(); }
        let length = self.arena.slots.len();
        (0, Some(length.saturating_sub(self.at)))
    }
}

#[cfg_attr(all(verus_keep_ghost, verus_arena), verus_verify)]
impl<'a, T, const N: usize> ArenaIter<'a, T, N> {
    /// The next value and its id, from the slot after the last one given:
    /// what `next` gives, with a contract that holds from any position.
    #[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(result =>
        ensures final(self).moved_on(*old(self), result)
    ))]
    pub(crate) fn advance(&mut self) -> Option<(Id<T>, &'a T)> {
        #[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(
            invariant self.scanned_from(*old(self)),
            decreases self.arena.slots@.len() - self.at
        ))]
        while self.at < self.arena.slots.len() {
            let index = self.at;
            let slot = self.arena.slots.get(index).expect("within the slots");
            self.at += 1;
            if let Some(value) = slot.value.as_ref() {
                #[cfg(all(verus_keep_ghost, verus_arena))]
                proof! { old(self).took(*self, index as int); }
                return Some((
                    Id {
                        index: index as u32,
                        generation: slot.generation,
                        _of: self.marker,
                    },
                    value,
                ));
            }
        }
        #[cfg(all(verus_keep_ghost, verus_arena))]
        proof! { old(self).ran_out(*self); }
        None
    }
}

#[cfg_attr(all(verus_keep_ghost, verus_arena), verus_verify)]
impl<T, const N: usize> Arena<T, N> {
    /// An arena with nothing in it.
    #[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(result =>
        ensures result.empty_storage(), result.valid(), result.has_room(),
            result.stored_live() == 0, result.slot_view().len() == 0
    ))]
    pub const fn new() -> Arena<T, N> {
        Arena {
            slots: Seq::new(),
            free: Seq::new(),
            live: 0,
        }
    }

    /// An arena with nothing in it and room for `capacity` values before
    /// it allocates again.
    #[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(result =>
        ensures result.empty_storage(), result.valid(), result.has_room(),
            result.stored_live() == 0, result.slot_view().len() == 0
    ))]
    pub fn with_capacity(capacity: usize) -> Arena<T, N> {
        Arena {
            slots: Seq::with_capacity(capacity),
            free: Seq::with_capacity(capacity),
            live: 0,
        }
    }

    /// Puts `value` in the free slot with the lowest index, or in a new
    /// slot, and returns its id.
    ///
    /// # Panics
    ///
    /// If every one of the `u32::MAX` slots an arena can have is in use or
    /// used up.
    #[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(result =>
        requires old(self).valid(), old(self).has_room(),
        ensures old(self).inserted(*final(self), result, value), final(self).valid(),
            final(self).values() == old(self).values().insert((result.slot_index(), result.slot_generation()), value),
            final(self).slot_view() =~= (if result.slot_index() < old(self).slot_view().len() {
                old(self).slot_view().update(result.slot_index() as int, (result.slot_generation(), Some(value)))
            } else { old(self).slot_view().push((result.slot_generation(), Some(value))) }),
            final(self).resolve(result) == Some(value),
            result.slot_index() < u32::MAX,
            final(self).stored_live() == old(self).stored_live() + 1,
            forall|id: Id<T>| old(self).retired(id) ==> final(self).retired(id),
            forall|id: Id<T>| old(self).resolve(id).is_some() ==>
                id.slot_index() != result.slot_index()
                && final(self).resolve(id) == old(self).resolve(id),
            forall|id: Id<T>| id.slot_index() != result.slot_index() ==>
                final(self).resolve(id) == old(self).resolve(id)
    ))]
    pub fn insert(&mut self, value: T) -> Id<T> {
        let index = match self.free.pop() {
            Some(index) => index,
            None => {
                let length = self.slots.len();
                assert!(
                    length < u32::MAX as usize,
                    "an arena has at most u32::MAX slots"
                );
                let index = length as u32;
                self.slots.push(Slot {
                    generation: 0,
                    value: None,
                });
                index
            }
        };
        let slot = self
            .slots
            .get_mut(index as usize)
            .expect("a free index or a new one names a slot");
        slot.value = Some(value);
        let generation = slot.generation;
        self.live += 1;
        #[cfg(all(verus_keep_ghost, verus_arena))]
        proof! { old(self).insert_valid(*self, index, generation, value); }
        Id::new(index, generation)
    }

    /// The value `id` names, if it is still here.
    #[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(result =>
        ensures result.is_some() == self.resolve(id).is_some(),
            result.is_some() ==> *result.unwrap() == self.resolve(id).unwrap()
    ))]
    pub fn get(&self, id: Id<T>) -> Option<&T> {
        let slot = self.slots.get(id.index as usize)?;
        if slot.generation == id.generation {
            slot.value.as_ref()
        } else {
            None
        }
    }

    /// The value `id` names, if it is still here, to change.
    #[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(result =>
        ensures result.is_some() == old(self).resolve(id).is_some(),
            result.is_some() ==> *result.unwrap() == old(self).resolve(id).unwrap()
                && old(self).value_updated(*final(self), id, *final(result.unwrap())),
            result.is_some() ==> final(self).resolve(id) == Some(*final(result.unwrap())),
            result.is_some() ==> final(self).slot_view() =~= old(self).slot_view().update(
                id.slot_index() as int, (id.slot_generation(), Some(*final(result.unwrap())))),
            result.is_none() ==> final(self).slot_view() == old(self).slot_view(),
            old(self).valid() && result.is_some() ==> final(self).values() == old(self).values().insert(
                (id.slot_index(), id.slot_generation()), *final(result.unwrap())),
            result.is_none() ==> final(self).values() == old(self).values(),
            result.is_none() ==> old(self).same_contents(*final(self)),
            result.is_none() ==> final(self).resolve(id) == old(self).resolve(id),
            old(self).valid() ==> final(self).valid(),
            final(self).stored_live() == old(self).stored_live(),
            forall|other: Id<T>| old(self).retired(other) ==> final(self).retired(other),
            forall|other: Id<T>| other.slot_index() != id.slot_index()
                    || other.slot_generation() != id.slot_generation() ==>
                final(self).resolve(other) == old(self).resolve(other)
    ))]
    pub fn get_mut(&mut self, id: Id<T>) -> Option<&mut T> {
        let slot = self.slots.get(id.index as usize)?;
        if slot.generation != id.generation || slot.value.is_none() {
            return None;
        }
        #[cfg(all(verus_keep_ghost, verus_arena))]
        proof! { self.value_changeable(id); }
        let slot = self
            .slots
            .get_mut(id.index as usize)
            .expect("the live id names a slot");
        slot.value.as_mut()
    }

    /// Takes out the value `id` names, if it is still here. The slot's
    /// generation moves on, so `id` and every copy of it resolve to
    /// nothing from now on, and the slot is free for the next value.
    #[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(result =>
        requires old(self).valid(),
        ensures old(self).removed(*final(self), id, result), final(self).valid(),
            final(self).values() == old(self).values().remove((id.slot_index(), id.slot_generation())),
            final(self).slot_view() =~= (if result.is_some() {
                old(self).slot_view().update(id.slot_index() as int,
                    (if id.slot_generation() < u32::MAX { (id.slot_generation() + 1) as u32 }
                        else { id.slot_generation() }, None))
            } else { old(self).slot_view() }),
            result == old(self).resolve(id), final(self).resolve(id).is_none(),
            result.is_some() ==> final(self).stored_live() + 1 == old(self).stored_live(),
            result.is_none() ==> final(self).stored_live() == old(self).stored_live(),
            result.is_some() ==> final(self).retired(id),
            forall|other: Id<T>| old(self).retired(other) ==> final(self).retired(other),
            forall|other: Id<T>| other.slot_index() != id.slot_index() ==>
                final(self).resolve(other) == old(self).resolve(other)
    ))]
    pub fn remove(&mut self, id: Id<T>) -> Option<T> {
        #[cfg(all(verus_keep_ghost, verus_arena))]
        proof! { self.removable(id); }
        let slot = self.slots.get_mut(id.index as usize)?;
        if slot.generation != id.generation {
            #[cfg(all(verus_keep_ghost, verus_arena))]
            proof! { old(self).nothing_removed(*self, id); }
            return None;
        }
        let value = match slot.value.take() {
            Some(value) => value,
            None => {
                #[cfg(all(verus_keep_ghost, verus_arena))]
                proof! { old(self).nothing_removed(*self, id); }
                return None;
            }
        };
        self.live -= 1;
        if let Some(next) = slot.generation.checked_add(1) {
            slot.generation = next;
            let mut low = 0;
            let mut high = self.free.len();
            #[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(
                invariant low <= high <= self.free@.len(),
                    forall|i: int, j: int| 0 <= i < j < self.free@.len() ==> self.free@[i] > self.free@[j],
                    forall|i: int| 0 <= i < low ==> self.free@[i] > id.index,
                    forall|i: int| high <= i < self.free@.len() ==> self.free@[i] <= id.index,
                decreases high - low
            ))]
            while low < high {
                let middle = low + (high - low) / 2;
                if *self.free.get(middle).expect("within the free list") > id.index {
                    low = middle + 1;
                } else {
                    high = middle;
                }
            }
            self.free.insert(low, id.index);
        }
        #[cfg(all(verus_keep_ghost, verus_arena))]
        proof! { old(self).removal_valid(*self, id, Some(value)); old(self).removal_map(*self, id, Some(value)); }
        Some(value)
    }

    /// Every value here, with its id, in index order.
    #[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(result =>
        requires self.valid(),
        ensures vstd::std_specs::iter::IteratorSpec::obeys_prophetic_iter_laws(&result),
            vstd::std_specs::iter::IteratorSpec::decrease(&result).is_some(),
            self.iteration_from(vstd::std_specs::iter::IteratorSpec::remaining(&result), 0)
    ))]
    pub fn iter(&self) -> impl Iterator<Item = (Id<T>, &T)> {
        self.scan()
    }

    /// The same iteration as [`iter`](Self::iter), as a type the crate's
    /// other containers can keep.
    #[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(result =>
        requires self.fits(),
        ensures vstd::std_specs::iter::IteratorSpec::obeys_prophetic_iter_laws(&result),
            vstd::std_specs::iter::IteratorSpec::decrease(&result).is_some(),
            self.iteration_from(vstd::std_specs::iter::IteratorSpec::remaining(&result), 0)
    ))]
    pub(crate) fn scan(&self) -> ArenaIter<'_, T, N> {
        let marker = IdType::new();
        #[cfg(all(verus_keep_ghost, verus_arena))]
        proof! { self.entries_valid(0, marker); }
        ArenaIter {
            arena: self,
            at: 0,
            marker,
        }
    }

    /// How many values are here.
    #[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(result =>
        ensures result == self.stored_live(),
            self.occupancy() ==> result == self.occupied(),
            self.valid() ==> result == self.occupied()
    ))]
    pub fn len(&self) -> usize {
        self.live as usize
    }

    /// Whether every one of the `u32::MAX` slots an arena can have is in
    /// use or used up, so that [`insert`](Self::insert) has nowhere to
    /// put a value.
    #[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(result =>
        ensures result == !self.has_room()
    ))]
    pub fn is_full(&self) -> bool {
        self.free.is_empty() && self.slots.len() >= u32::MAX as usize
    }

    /// Whether no value is here.
    #[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(result =>
        ensures result == (self.stored_live() == 0)
    ))]
    pub fn is_empty(&self) -> bool {
        self.live == 0
    }

    /// The generation of the value in slot `index`, if a value is there:
    /// an id names it when its generation is this one.
    #[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(result =>
        ensures result == self.generation_at(index)
    ))]
    pub fn live_generation(&self, index: usize) -> Option<u32> {
        let slot = self.slots.get(index)?;
        if slot.value.is_some() {
            Some(slot.generation)
        } else {
            None
        }
    }

    /// How many slots the arena has, used or free: every live id's index
    /// is below it.
    #[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(result =>
        ensures result == self.slot_view().len()
    ))]
    pub fn slots(&self) -> usize {
        self.slots.len()
    }

    /// Sets every slot's generation to zero, so that two arenas that hold
    /// the same values in the same slots are equal whatever they held
    /// before. For a checker that keys states on what they hold: it
    /// renumbers every id into the arena with it, the ids of values here
    /// to generation zero, through [`Id::renumbered`]. After it, ids taken
    /// before no longer name what they named, and a slot's generations
    /// may repeat, so it is not an arena to go on with.
    #[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(
        ensures final(self).stored_live() == old(self).stored_live(),
            final(self).slot_view() =~= old(self).slot_view().map_values(|slot: (u32, Option<T>)| (0u32, slot.1))
    ))]
    pub fn renumber(&mut self) {
        let mut at = 0;
        #[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(
            invariant at <= self.slots@.len(),
                self.slots@.len() == old(self).slots@.len(),
                self.live == old(self).live,
                self.free@ == old(self).free@,
                forall|i: int| 0 <= i < self.slots@.len() ==>
                    self.slots@[i].value == old(self).slots@[i].value,
                forall|i: int| 0 <= i < at ==> self.slots@[i].generation == 0,
            decreases self.slots@.len() - at
        ))]
        while at < self.slots.len() {
            self.slots
                .get_mut(at)
                .expect("within the length")
                .generation = 0;
            at += 1;
        }
    }
}

#[cfg_attr(all(verus_keep_ghost, verus_arena), verus_verify)]
impl<T, const N: usize> Default for Arena<T, N> {
    #[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(result =>
        ensures result.valid(), result.has_room(), result.stored_live() == 0,
            result.slot_view().len() == 0
    ))]
    fn default() -> Arena<T, N> {
        Arena::new()
    }
}

impl<T: fmt::Debug, const N: usize> fmt::Debug for Arena<T, N> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_map().entries(self.iter()).finish()
    }
}

/// A fork has every value forked into the same slot, under the same
/// generation, with the same slots free and the same room for more: every
/// id resolves in the fork as it does here, the fork gives the next value
/// the id this arena would, and it allocates again when this arena would.
impl<T: Fork, const N: usize> Fork for Arena<T, N> {
    fn fork(&self) -> Arena<T, N> {
        Arena {
            slots: self.slots.fork(),
            free: self.free.fork(),
            live: self.live,
        }
    }
}

/// An arena holds what its values hold.
impl<T: Audit, const N: usize> Audit for Arena<T, N> {
    fn audit(&self, held: &mut Held) {
        for (_, value) in self.iter() {
            value.audit(held);
        }
    }
}

#[cfg(test)]
mod tests;

#[cfg(kani)]
#[path = "../../verification/buf/kani/arena.rs"]
mod proofs;

#[cfg(all(verus_keep_ghost, verus_arena))]
#[path = "../../verification/verus/buf/arena.rs"]
mod verus_proofs;

#[cfg(all(verus_keep_ghost, verus_arena))]
pub(crate) use verus_proofs::{
    id_fits, ids_concrete, ids_ordered, same_alike, same_alike_second, updated_alike,
    updated_alike_second, valid_fits,
};
#[cfg(all(verus_keep_ghost, verus_arena))]
pub use verus_proofs::{id_of, id_of_names};
