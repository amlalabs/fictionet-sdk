//! Typed ids into arenas: how one part of a world names another without
//! holding it.

use std::cmp::Ordering;
use std::fmt;
use std::hash::{Hash, Hasher};
use std::marker::PhantomData;

use crate::{Audit, FIXED_PLACES, Fork, Held, Seq};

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
pub struct Id<T> {
    index: u32,
    generation: u32,
    of: PhantomData<fn() -> T>,
}

impl<T> Id<T> {
    pub(crate) const fn new(index: u32, generation: u32) -> Id<T> {
        Id {
            index,
            generation,
            of: PhantomData,
        }
    }

    /// The slot the id names. Ids of values that sat in the same slot,
    /// one after another, have the same index, and an arena's slots are
    /// numbered from zero with no gaps, so a value kept beside an arena
    /// can sit at its id's index in a sequence.
    pub const fn index(self) -> usize {
        self.index as usize
    }

    /// Which of the values its slot has held the id names: the slot's
    /// generation when the value was put in.
    pub const fn generation(self) -> u32 {
        self.generation
    }

    /// The id of the same slot at `generation`. For a checker that
    /// renumbers the generations in a state it keys, through
    /// [`Arena::renumber`]; an id made this way names whatever the slot
    /// holds at that generation, which is no value an arena gave it.
    pub const fn renumbered(self, generation: u32) -> Id<T> {
        Id::new(self.index, generation)
    }
}

impl<T> Clone for Id<T> {
    fn clone(&self) -> Id<T> {
        *self
    }
}

impl<T> Copy for Id<T> {}

impl<T> PartialEq for Id<T> {
    fn eq(&self, other: &Id<T>) -> bool {
        (self.index, self.generation) == (other.index, other.generation)
    }
}

impl<T> Eq for Id<T> {}

impl<T> PartialOrd for Id<T> {
    fn partial_cmp(&self, other: &Id<T>) -> Option<Ordering> {
        Some(self.cmp(other))
    }
}

impl<T> Ord for Id<T> {
    fn cmp(&self, other: &Id<T>) -> Ordering {
        (self.index, self.generation).cmp(&(other.index, other.generation))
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
pub struct Arena<T, const N: usize = FIXED_PLACES> {
    slots: Seq<Slot<T>, N>,
    free: Seq<u32, N>,
    live: u32,
}

/// One place in an arena: the value it holds, if any, and the generation
/// of the id that names it.
#[derive(Fork, PartialEq, Eq, Hash)]
struct Slot<T> {
    generation: u32,
    value: Option<T>,
}

impl<T, const N: usize> Arena<T, N> {
    /// An arena with nothing in it.
    pub const fn new() -> Arena<T, N> {
        Arena {
            slots: Seq::new(),
            free: Seq::new(),
            live: 0,
        }
    }

    /// An arena with nothing in it and room for `capacity` values before
    /// it allocates again.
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
    pub fn insert(&mut self, value: T) -> Id<T> {
        let index = match self.free.pop() {
            Some(index) => index,
            None => {
                let index = u32::try_from(self.slots.len())
                    .ok()
                    .filter(|&index| index < u32::MAX)
                    .expect("an arena has at most u32::MAX slots");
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
        self.live += 1;
        Id::new(index, slot.generation)
    }

    /// The value `id` names, if it is still here.
    pub fn get(&self, id: Id<T>) -> Option<&T> {
        let slot = self.slots.get(id.index as usize)?;
        if slot.generation == id.generation {
            slot.value.as_ref()
        } else {
            None
        }
    }

    /// The value `id` names, if it is still here, to change.
    pub fn get_mut(&mut self, id: Id<T>) -> Option<&mut T> {
        let slot = self.slots.get_mut(id.index as usize)?;
        if slot.generation == id.generation {
            slot.value.as_mut()
        } else {
            None
        }
    }

    /// Takes out the value `id` names, if it is still here. The slot's
    /// generation moves on, so `id` and every copy of it resolve to
    /// nothing from now on, and the slot is free for the next value.
    pub fn remove(&mut self, id: Id<T>) -> Option<T> {
        let slot = self.slots.get_mut(id.index as usize)?;
        if slot.generation != id.generation {
            return None;
        }
        let value = slot.value.take()?;
        self.live -= 1;
        if let Some(next) = slot.generation.checked_add(1) {
            slot.generation = next;
            let at = self.free.partition_point(|&free| free > id.index);
            self.free.insert(at, id.index);
        }
        Some(value)
    }

    /// Every value here, with its id, in index order.
    pub fn iter(&self) -> impl Iterator<Item = (Id<T>, &T)> {
        self.slots.iter().zip(0u32..).filter_map(|(slot, index)| {
            let value = slot.value.as_ref()?;
            Some((Id::new(index, slot.generation), value))
        })
    }

    /// How many values are here.
    pub fn len(&self) -> usize {
        self.live as usize
    }

    /// Whether no value is here.
    pub fn is_empty(&self) -> bool {
        self.live == 0
    }

    /// The generation of the value in slot `index`, if a value is there:
    /// an id names it when its generation is this one.
    pub fn live_generation(&self, index: usize) -> Option<u32> {
        let slot = self.slots.get(index)?;
        slot.value.as_ref().map(|_| slot.generation)
    }

    /// Sets every slot's generation to zero, so that two arenas that hold
    /// the same values in the same slots are equal whatever they held
    /// before. For a checker that keys states on what they hold: it
    /// renumbers every id into the arena with it, the ids of values here
    /// to generation zero, through [`Id::renumbered`]. After it, ids taken
    /// before no longer name what they named, and a slot's generations
    /// may repeat, so it is not an arena to go on with.
    pub fn renumber(&mut self) {
        for at in 0..self.slots.len() {
            self.slots
                .get_mut(at)
                .expect("within the length")
                .generation = 0;
        }
    }
}

impl<T, const N: usize> Default for Arena<T, N> {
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
