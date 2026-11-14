//! The Verus view of the scan form of `IndexedArena`, the form Verus sees:
//! its values, as the arena that holds them, and what `matching` yields,
//! the values that name a key, in id order. The contracts sit on the
//! methods in `buf/src/store/fixed/indexed.rs`.

use vstd::prelude::*;

use super::super::super::indexed::{Keys, Places};
use super::{IndexedArena, Matching};
use crate::{Arena, Id};

verus! {
    /// Keys of type `K` compare equal as their equality specification says.
    pub open spec fn equal_keys<K: PartialEq>() -> bool {
        <K as vstd::std_specs::cmp::PartialEqSpec>::obeys_eq_spec()
    }

    /// Place `place` of `keys` holds a key equal to `key`.
    pub open spec fn names_at<K: PartialEq, P: Places<K>>(keys: P, key: K, place: int) -> bool {
        &&& 0 <= place < keys.spec_count()
        &&& keys.spec_place(place).is_some()
        &&& vstd::std_specs::cmp::PartialEqSpec::eq_spec(&keys.spec_place(place).unwrap(), &key)
    }

    /// One of `keys` places holds a key equal to `key`.
    pub open spec fn names_key<K: PartialEq, P: Places<K>>(keys: P, key: K) -> bool {
        exists|place: int| names_at(keys, key, place)
    }

    /// The entries of `items` whose value names `key`, in their order.
    pub open spec fn named_in<'a, T: Keys>(items: Seq<(Id<T>, &'a T)>, key: T::Key) -> Seq<(Id<T>, &'a T)>
        decreases items.len(),
    {
        if items.len() == 0 {
            items
        } else {
            let rest = named_in(items.drop_first(), key);
            if names_key(items[0].1.spec_keys(), key) { seq![items[0]] + rest } else { rest }
        }
    }

    impl<T: Keys, const N: usize> IndexedArena<T, N> {
        /// The values, held as an arena.
        pub open(super) spec fn arena(&self) -> Arena<T, N> {
            self.values
        }
    }

    impl<'a, T: Keys, const N: usize> Matching<'a, T, N> {
        /// The key the pass looks for.
        pub open(super) spec fn key(&self) -> T::Key {
            self.key
        }

        /// The pass over the arena keeps its iteration laws.
        pub open(super) spec fn inner_laws(&self) -> bool {
            self.values.in_bounds()
        }

        /// The entries of the arena the pass has still to look at.
        pub open(super) spec fn scanned(&self) -> Seq<(Id<T>, &'a T)> {
            self.values.entries_left()
        }

        /// How many entries the pass has still to look at.
        pub open(super) spec fn left(&self) -> nat {
            self.scanned().len()
        }

        /// Since `start`, the pass has looked only at entries that do not
        /// name the key, so the same matches remain.
        pub open(super) spec fn passed_over(&self, start: Self) -> bool {
            &&& self.key() == start.key()
            &&& self.inner_laws() == start.inner_laws()
            &&& equal_keys::<T::Key>() ==>
                named_in(self.scanned(), self.key()) == named_in(start.scanned(), start.key())
        }

        /// What the pass has still to look at is what its iteration over
        /// the arena has still to give.
        pub(super) proof fn inner_is_remaining(&self)
            ensures self.scanned() == vstd::std_specs::iter::IteratorSpec::remaining(&self.values),
                self.inner_laws() == vstd::std_specs::iter::IteratorSpec::obeys_prophetic_iter_laws(&self.values),
        {
            self.values.entries_are_remaining();
        }

        /// The pass took `item` off the front of the entries and it names
        /// the key: it is the first match, and the rest follow.
        pub(super) proof fn found_first(&self, after: Self, item: (Id<T>, &'a T))
            requires after.values.moved_on(self.values, Some(item)), after.key == self.key,
            ensures equal_keys::<T::Key>() && names_key(item.1.spec_keys(), self.key()) ==>
                named_in(self.scanned(), self.key())
                    == seq![item] + named_in(after.scanned(), after.key()),
        {
        }

        /// The pass took `item` off the front and it does not name the
        /// key: the matches are as they were.
        pub(super) proof fn skipped(&self, after: Self, item: (Id<T>, &'a T))
            requires after.values.moved_on(self.values, Some(item)), after.key == self.key,
            ensures equal_keys::<T::Key>() && !names_key(item.1.spec_keys(), self.key()) ==>
                named_in(self.scanned(), self.key()) == named_in(after.scanned(), after.key()),
        {
        }

        /// The pass has looked at nothing that names the key and has
        /// nothing left: there was no match.
        pub proof fn ran_out(&self)
            ensures self.scanned().len() == 0 ==> named_in(self.scanned(), self.key()).len() == 0,
        {
        }
    }

    impl<'a, T: Keys, const N: usize> vstd::std_specs::iter::IteratorSpecImpl for Matching<'a, T, N> {
        open spec fn obeys_prophetic_iter_laws(&self) -> bool {
            self.inner_laws() && equal_keys::<T::Key>()
        }

        open spec fn remaining(&self) -> Seq<Self::Item> {
            named_in(self.scanned(), self.key())
        }

        open spec fn produces(&self) -> Seq<bool> {
            Seq::new(named_in(self.scanned(), self.key()).len(), |i: int| true)
        }

        open spec fn decrease(&self) -> Option<nat> {
            Some(self.left())
        }

        open spec fn peek(&self, index: int) -> Option<Self::Item> {
            let remaining = named_in(self.scanned(), self.key());
            if 0 <= index < remaining.len() { Some(remaining[index]) } else { None }
        }
    }
}
