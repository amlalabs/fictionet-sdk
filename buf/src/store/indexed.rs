//! What the indexed containers share in both forms: [`Keys`], by which a
//! value says the keys it is found under. An
//! [`IndexedArena`](super::IndexedArena) or
//! [`IndexedTable`](super::IndexedTable) answers which values name a key,
//! and which pair of key and value comes first, from those keys alone, so
//! code that uses one keeps each fact once, in the value, and never keeps
//! a second table in step with it.
//!
//! The tree form, in `grown/indexed.rs`, keeps a set of (key, id) pairs
//! beside the values and puts it right on every insert, remove, change,
//! fork and renumbering. The scan form, in `fixed/indexed.rs`, keeps the
//! values alone and finds each answer by a scan of them. `store.rs` picks
//! one, by the switch it uses for the other containers.

use std::ops::Bound;
#[cfg(verus_keep_ghost)]
use vstd::prelude::*;

/// The keys a value is found under in an indexed container. They are read
/// from the value alone, so they change only when the value does. A value
/// may name no key, or several; a key it names twice finds it once.
///
/// For Verus, each implementation also states its keys as a specification
/// (`spec_keys`), and Verus checks `keys` against it.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait Keys {
    /// What a value is found by, in order.
    type Key: Ord + Copy;

    /// The places a value's keys sit in, each holding a key or none: an
    /// array of options. It is plain data, so the tree form holds the keys
    /// from before a change and compares them with after it at the cost of
    /// a comparison of the array.
    type Keys: Copy + Eq + Places<Self::Key>;

    #[cfg(verus_keep_ghost)]
    verus! {
        /// The keys the value names, as a specification.
        spec fn spec_keys(&self) -> Self::Keys;
    }

    /// The keys the value names now.
    #[cfg_attr(verus_keep_ghost, verus_spec(result =>
        ensures result == self.spec_keys()
    ))]
    fn keys(&self) -> Self::Keys;
}

/// A fixed number of places, each holding a key or none, read by place.
/// The indexed containers walk a value's keys with it in a plain loop.
#[cfg_attr(verus_keep_ghost, verus_verify)]
pub trait Places<K> {
    #[cfg(verus_keep_ghost)]
    verus! {
        /// How many places there are, as a specification.
        spec fn spec_count(&self) -> nat;

        /// The key in place `at`, as a specification.
        spec fn spec_place(&self, at: int) -> Option<K>;
    }

    /// How many places there are.
    #[cfg_attr(verus_keep_ghost, verus_spec(result =>
        ensures result == self.spec_count()
    ))]
    fn count(&self) -> usize;

    /// The key in place `at`, or none if the place is empty or past the
    /// last.
    #[cfg_attr(verus_keep_ghost, verus_spec(result =>
        ensures result == self.spec_place(at as int)
    ))]
    fn place(&self, at: usize) -> Option<K>;
}

#[cfg_attr(verus_keep_ghost, verus_verify)]
impl<K: Copy, const N: usize> Places<K> for [Option<K>; N] {
    #[cfg(verus_keep_ghost)]
    verus! {
        open spec fn spec_count(&self) -> nat {
            N as nat
        }

        open spec fn spec_place(&self, at: int) -> Option<K> {
            if 0 <= at < N { self[at] } else { None }
        }
    }

    fn count(&self) -> usize {
        N
    }

    fn place(&self, at: usize) -> Option<K> {
        if at < N { self[at] } else { None }
    }
}

/// A bound on a key, holding the key itself: what `Bound::cloned` gives,
/// written out so that Verus reads it.
#[cfg_attr(all(verus_keep_ghost, verus_arena), verus_verify)]
#[cfg_attr(all(verus_keep_ghost, verus_arena), verus_spec(result =>
    ensures result == verus_proofs::owned(bound)
))]
pub(super) fn owned<K: Copy>(bound: Bound<&K>) -> Bound<K> {
    match bound {
        Bound::Included(key) => Bound::Included(*key),
        Bound::Excluded(key) => Bound::Excluded(*key),
        Bound::Unbounded => Bound::Unbounded,
    }
}

#[cfg(test)]
mod tests;

#[cfg(all(verus_keep_ghost, verus_arena))]
#[path = "../../../verification/verus/buf/store/indexed.rs"]
pub(crate) mod verus_proofs;
