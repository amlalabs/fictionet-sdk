//! Verus views of the growing containers, and the standard-library
//! contracts their proofs trust. The contracts themselves sit on the
//! methods in `buf/src/store/grown.rs`.

use std::collections::{BTreeMap, VecDeque};

use vstd::prelude::*;

use super::{Fifo, Seq, Table};

verus! {
    /// This trusted standard library contract exchanges a value with its destination.
    #[verifier::external_fn_specification]
    pub fn replace_value<T>(destination: &mut T, value: T) -> (previous: T)
        ensures previous == *old(destination), *final(destination) == value,
    {
        std::mem::replace(destination, value)
    }

    /// The standard vector's allocated capacity is an exact observation.
    pub uninterp spec fn vec_capacity<T, A: std::alloc::Allocator>(vec: Vec<T, A>) -> usize;

    #[verifier::external_fn_specification]
    pub fn std_vec_capacity<T, A: std::alloc::Allocator>(vec: &Vec<T, A>) -> (result: usize)
        ensures result == vec_capacity(*vec), result >= vec@.len(),
    {
        vec.capacity()
    }

    impl<T, const N: usize> Seq<T, N> {
        pub open(super) spec fn capacity_spec(&self) -> usize {
            vec_capacity(self.0)
        }
    }

    impl<T, const N: usize> View for Seq<T, N> {
        type V = vstd::seq::Seq<T>;

        open(super) spec fn view(&self) -> Self::V {
            self.0@
        }
    }

    impl<T, const N: usize> View for Fifo<T, N> {
        type V = vstd::seq::Seq<T>;

        open(super) spec fn view(&self) -> Self::V {
            self.0@
        }
    }

    /// This trusted standard library contract relates emptiness to the sequence view.
    #[verifier::external_fn_specification]
    pub fn deque_is_empty<T, A: std::alloc::Allocator>(queue: &VecDeque<T, A>) -> (result: bool)
        ensures result == (queue@.len() == 0)
    {
        queue.is_empty()
    }

    /// This trusted standard library contract identifies the first item, when one exists.
    #[verifier::external_fn_specification]
    pub fn deque_front<T, A: std::alloc::Allocator>(queue: &VecDeque<T, A>) -> (result: Option<&T>)
        ensures result == if queue@.len() == 0 { None } else { Some(&queue@[0]) }
    {
        queue.front()
    }

    impl<K, V, const N: usize> View for Table<K, V, N> {
        type V = vstd::map::Map<K, V>;

        open(super) spec fn view(&self) -> Self::V {
            self.0@
        }
    }

    /// This trusted standard library contract identifies the least key and its value.
    #[verifier::external_fn_specification]
    pub fn map_first<K: Ord, V, A: std::alloc::Allocator + Clone>(
        table: &BTreeMap<K, V, A>,
    ) -> (result: Option<(&K, &V)>)
        requires vstd::laws_cmp::obeys_cmp::<K>(), vstd::laws_eq::obeys_concrete_eq::<K>(),
        ensures match result {
            Some((key, value)) => table@.contains_key(*key) && table@[*key] == *value
                && forall|other: K| #[trigger] table@.contains_key(other) ==>
                    !(vstd::std_specs::cmp::OrdSpec::cmp_spec(key, &other) is Greater),
            None => table@.is_empty(),
        }
    {
        table.first_key_value()
    }

    /// This trusted standard library contract removes exactly the least key and returns its entry.
    #[verifier::external_fn_specification]
    pub fn map_pop_first<K: Ord, V, A: std::alloc::Allocator + Clone>(
        table: &mut BTreeMap<K, V, A>,
    ) -> (result: Option<(K, V)>)
        requires vstd::laws_cmp::obeys_cmp::<K>(), vstd::laws_eq::obeys_concrete_eq::<K>(),
        ensures match result {
            Some((key, value)) => old(table)@.contains_key(key) && old(table)@[key] == value
                && final(table)@ == old(table)@.remove(key)
                && forall|other: K| #[trigger] old(table)@.contains_key(other) ==>
                    !(vstd::std_specs::cmp::OrdSpec::cmp_spec(&key, &other) is Greater),
            None => old(table)@.is_empty() && final(table)@ == old(table)@,
        }
    {
        table.pop_first()
    }
}
