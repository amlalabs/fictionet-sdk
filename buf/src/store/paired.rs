//! [`PairedArena`]: an arena of values in two parts, a keyed part found by
//! the keys it names and a rest that changes in place.

use std::fmt;
use std::hash::{Hash, Hasher};

use super::{FIXED_PLACES, IndexedArena, Keys};
use crate::{Arena, Audit, Fork, Held, Id};

/// An arena whose values come in two parts: a keyed part, kept in an
/// [`IndexedArena`] and found by the keys it names, and a rest, kept in a
/// plain [`Arena`], which names no key. Both parts of a value sit at the
/// same id.
///
/// The rest changes in place through [`rest_mut`](Self::rest_mut), with no
/// index work, and the keyed part changes only through
/// [`replace`](Self::replace). A value goes in and comes out through one
/// call that puts in, or takes out, both parts, so the two arenas take the
/// same calls in the same order and hold the same ids.
pub struct PairedArena<K: Keys, R, const N: usize = FIXED_PLACES> {
    keyed: IndexedArena<K, N>,
    rest: Arena<R, N>,
}

/// The id of the rest of the value `id` names: the same slot and
/// generation, in the other arena.
fn rest_of<K, R>(id: Id<K>) -> Id<R> {
    Id::new(id.index() as u32, id.generation())
}

impl<K: Keys, R, const N: usize> PairedArena<K, R, N> {
    /// An arena with nothing in it.
    pub const fn new() -> Self {
        PairedArena {
            keyed: IndexedArena::new(),
            rest: Arena::new(),
        }
    }

    /// Puts in a value of two parts, and returns its id.
    pub fn insert(&mut self, keyed: K, rest: R) -> Id<K> {
        let id = self.keyed.insert(keyed);
        let other = self.rest.insert(rest);
        debug_assert!(
            other == rest_of(id),
            "the two parts of a paired arena sit at the same id"
        );
        id
    }

    /// Takes out both parts of the value `id` names, if it is still here.
    pub fn remove(&mut self, id: Id<K>) -> Option<(K, R)> {
        let keyed = self.keyed.remove(id)?;
        let rest = self
            .rest
            .remove(rest_of(id))
            .expect("the two parts of a paired arena sit at the same id");
        Some((keyed, rest))
    }

    /// The keyed part of the value `id` names, if it is still here.
    pub fn get(&self, id: Id<K>) -> Option<&K> {
        self.keyed.get(id)
    }

    /// The rest of the value `id` names, if it is still here.
    pub fn rest(&self, id: Id<K>) -> Option<&R> {
        self.rest.get(rest_of(id))
    }

    /// The rest of the value `id` names, to change in place.
    pub fn rest_mut(&mut self, id: Id<K>) -> Option<&mut R> {
        self.rest.get_mut(rest_of(id))
    }

    /// Both parts of the value `id` names, the rest to change in place.
    pub fn parts_mut(&mut self, id: Id<K>) -> Option<(&K, &mut R)> {
        let keyed = self.keyed.get(id)?;
        let rest = self.rest.get_mut(rest_of(id))?;
        Some((keyed, rest))
    }

    /// Puts `keyed` in place of the keyed part of the value `id` names,
    /// as [`IndexedArena::replace`] does, and returns the old keyed part.
    pub fn replace(&mut self, id: Id<K>, keyed: K) -> Option<K> {
        self.keyed.replace(id, keyed)
    }

    /// Every value here, with its id, in index order.
    pub fn iter(&self) -> impl Iterator<Item = (Id<K>, &K, &R)> {
        let rest = &self.rest;
        self.keyed.iter().map(move |(id, keyed)| {
            let other = rest
                .get(rest_of(id))
                .expect("the two parts of a paired arena sit at the same id");
            (id, keyed, other)
        })
    }

    /// Every value whose keyed part names `key`, in id order.
    pub fn matching(&self, key: K::Key) -> impl Iterator<Item = (Id<K>, &K)> {
        self.keyed.matching(key)
    }

    /// The least key any keyed part names, with the value of least id
    /// that names it, as [`IndexedArena::first`] gives it.
    pub fn first(&self) -> Option<(K::Key, Id<K>, &K)> {
        self.keyed.first()
    }

    /// How many values are here.
    pub fn len(&self) -> usize {
        self.keyed.len()
    }

    /// Whether no value is here.
    pub fn is_empty(&self) -> bool {
        self.keyed.is_empty()
    }

    /// The generation of the value in slot `index`, as
    /// [`Arena::live_generation`] gives it.
    pub fn live_generation(&self, index: usize) -> Option<u32> {
        self.keyed.live_generation(index)
    }

    /// Sets every generation to zero in both parts, as
    /// [`Arena::renumber`] does.
    pub fn renumber(&mut self) {
        self.keyed.renumber();
        self.rest.renumber();
    }
}

impl<K: Keys, R, const N: usize> Default for PairedArena<K, R, N> {
    fn default() -> Self {
        Self::new()
    }
}

impl<K: Keys + PartialEq, R: PartialEq, const N: usize> PartialEq for PairedArena<K, R, N> {
    fn eq(&self, other: &Self) -> bool {
        self.keyed == other.keyed && self.rest == other.rest
    }
}

impl<K: Keys + Eq, R: Eq, const N: usize> Eq for PairedArena<K, R, N> {}

impl<K: Keys + Hash, R: Hash, const N: usize> Hash for PairedArena<K, R, N> {
    fn hash<H: Hasher>(&self, state: &mut H) {
        self.keyed.hash(state);
        self.rest.hash(state);
    }
}

impl<K: Keys + fmt::Debug, R: fmt::Debug, const N: usize> fmt::Debug for PairedArena<K, R, N> {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.debug_struct("PairedArena")
            .field("keyed", &self.keyed)
            .field("rest", &self.rest)
            .finish()
    }
}

/// A fork forks both parts, at the same ids.
impl<K: Keys + Fork, R: Fork, const N: usize> Fork for PairedArena<K, R, N> {
    fn fork(&self) -> Self {
        PairedArena {
            keyed: self.keyed.fork(),
            rest: self.rest.fork(),
        }
    }
}

/// It holds what both parts hold.
impl<K: Keys + Audit, R: Audit, const N: usize> Audit for PairedArena<K, R, N> {
    fn audit(&self, held: &mut Held) {
        self.keyed.audit(held);
        self.rest.audit(held);
    }
}

#[cfg(test)]
mod tests;
