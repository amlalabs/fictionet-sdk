//! What both forms of the indexed containers are proved against: the pairs
//! of key and id an arena's values name (`pairs_of`), and the one listing
//! of a finite set of them in order. A form that yields a strictly
//! increasing sequence of exactly a set's elements yields that set's
//! listing, so two forms proved against the same set give the same
//! sequence.

use vstd::laws_cmp::obeys_cmp;
use vstd::laws_eq::obeys_concrete_eq;
use vstd::prelude::*;
use vstd::std_specs::cmp::{OrdSpec, PartialOrdSpec};

use core::cmp::Ordering;
use core::ops::Bound;

use super::{Keys, Places};
use crate::arena::{id_of, id_of_names};
use crate::{Arena, Id, Table};

verus! {
    broadcast use crate::arena::valid_fits;

    /// Values of `E` compare as their order says, and compare equal only
    /// when they are the same value.
    pub open spec fn ordered<E: Ord>() -> bool {
        obeys_cmp::<E>() && obeys_concrete_eq::<E>()
    }

    /// `first` comes before `second`.
    pub open spec fn below<E: Ord>(first: E, second: E) -> bool {
        first.cmp_spec(&second) == Ordering::Less
    }

    /// Each element of `items` comes before every later one.
    pub open spec fn increasing<E: Ord>(items: Seq<E>) -> bool {
        forall|i: int, j: int| 0 <= i < j < items.len() ==> below(items[i], items[j])
    }

    /// An element of `set` that comes before every other.
    pub open spec fn least<E: Ord>(set: Set<E>) -> E {
        choose|least: E| set.contains(least)
            && forall|other: E| set.contains(other) && other != least ==> below(least, other)
    }

    /// The elements of a finite set, least first.
    pub open spec fn sorted<E: Ord>(set: Set<E>) -> Seq<E>
        decreases set.len(),
    {
        if set.len() > 0 && set.contains(least(set)) {
            seq![least(set)] + sorted(set.remove(least(set)))
        } else {
            Seq::empty()
        }
    }

    /// `key` is within `low` and `high`.
    pub open spec fn within<K: Ord>(low: Bound<K>, high: Bound<K>, key: K) -> bool {
        &&& match low {
            Bound::Included(low) => key.cmp_spec(&low) != Ordering::Less,
            Bound::Excluded(low) => key.cmp_spec(&low) == Ordering::Greater,
            Bound::Unbounded => true,
        }
        &&& match high {
            Bound::Included(high) => key.cmp_spec(&high) != Ordering::Greater,
            Bound::Excluded(high) => key.cmp_spec(&high) == Ordering::Less,
            Bound::Unbounded => true,
        }
    }

    /// A bound on a key, holding the key itself.
    pub open spec fn owned<K>(bound: Bound<&K>) -> Bound<K> {
        match bound {
            Bound::Included(key) => Bound::Included(*key),
            Bound::Excluded(key) => Bound::Excluded(*key),
            Bound::Unbounded => Bound::Unbounded,
        }
    }

    /// The elements of `set` whose key, the first of the pair, is within
    /// `low` and `high`.
    pub open spec fn keyed_within<K: Ord, I>(set: Set<(K, I)>, low: Bound<K>, high: Bound<K>) -> Set<(K, I)> {
        set.filter(|pair: (K, I)| within(low, high, pair.0))
    }

    /// The least element of a set, if it has one.
    pub open spec fn first_of<E: Ord>(set: Set<E>) -> Option<E> {
        if set.len() == 0 { None } else { Some(least(set)) }
    }

    /// Bounds that cross: no key is within them. What the containers
    /// test before they look at a range.
    pub open spec fn crossed<K: Ord>(low: Bound<K>, high: Bound<K>) -> bool {
        match (low, high) {
            (Bound::Included(low), Bound::Included(high)) => low.cmp_spec(&high) == Ordering::Greater,
            (Bound::Included(low), Bound::Excluded(high)) => low.cmp_spec(&high) != Ordering::Less,
            (Bound::Excluded(low), Bound::Included(high)) => low.cmp_spec(&high) != Ordering::Less,
            (Bound::Excluded(low), Bound::Excluded(high)) => low.cmp_spec(&high) != Ordering::Less,
            _ => false,
        }
    }

    /// The order laws the proofs use, read out of `obeys_cmp`.
    pub proof fn order_laws<E: Ord>()
        requires ordered::<E>(),
        ensures
            forall|a: E, b: E| #[trigger] a.cmp_spec(&b) == Ordering::Equal <==> a == b,
            forall|a: E, b: E| #[trigger] a.cmp_spec(&b) == Ordering::Less
                <==> b.cmp_spec(&a) == Ordering::Greater,
            forall|a: E, b: E, c: E| below(a, b) && #[trigger] below(b, c) ==> #[trigger] below(a, c),
    {
        reveal(vstd::laws_eq::obeys_concrete_eq);
        reveal(vstd::laws_eq::obeys_eq_spec_properties);
        reveal(vstd::laws_cmp::obeys_partial_cmp_spec_properties);
        reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
        reveal(vstd::laws_cmp::obeys_cmp_ord);
        assert forall|a: E, b: E| #[trigger] a.cmp_spec(&b) == Ordering::Equal <==> a == b by {
            assert(a.partial_cmp_spec(&b) == Some(a.cmp_spec(&b)));
        }
        assert forall|a: E, b: E| #[trigger] a.cmp_spec(&b) == Ordering::Less
            <==> b.cmp_spec(&a) == Ordering::Greater by {
            assert(a.partial_cmp_spec(&b) == Some(a.cmp_spec(&b)));
            assert(b.partial_cmp_spec(&a) == Some(b.cmp_spec(&a)));
        }
        assert forall|a: E, b: E, c: E| below(a, b) && #[trigger] below(b, c) implies #[trigger] below(a, c) by {
            assert(a.partial_cmp_spec(&b) == Some(a.cmp_spec(&b)));
            assert(b.partial_cmp_spec(&c) == Some(b.cmp_spec(&c)));
            assert(a.partial_cmp_spec(&c) == Some(a.cmp_spec(&c)));
        }
    }

    /// Two different elements: one comes before the other.
    pub proof fn total<E: Ord>(a: E, b: E)
        requires ordered::<E>(), a != b,
        ensures below(a, b) || below(b, a),
    {
        order_laws::<E>();
        if !below(a, b) {
            assert(a.cmp_spec(&b) == Ordering::Greater);
        }
    }

    /// A finite set with an element has a least one.
    pub proof fn least_is_least<E: Ord>(set: Set<E>)
        requires ordered::<E>(), set.len() > 0,
        ensures set.contains(least(set)),
            forall|other: E| set.contains(other) && other != least(set) ==> below(least(set), other),
        decreases set.len(),
    {
        order_laws::<E>();
        let x = set.choose();
        assert(set.contains(x));
        let rest = set.remove(x);
        if rest.len() == 0 {
            assert forall|other: E| set.contains(other) && other != x implies below(x, other) by {
                assert(rest.contains(other));
            }
        } else {
            least_is_least(rest);
            let m = least(rest);
            if below(x, m) {
                assert forall|other: E| set.contains(other) && other != x implies below(x, other) by {
                    if other != m {
                        assert(rest.contains(other));
                    }
                }
            } else {
                total(x, m);
                assert forall|other: E| set.contains(other) && other != m implies below(m, other) by {
                    if other != x {
                        assert(rest.contains(other));
                    }
                }
            }
        }
    }

    /// The least element is the only one before every other.
    pub proof fn least_unique<E: Ord>(set: Set<E>, first: E)
        requires ordered::<E>(), set.contains(first),
            forall|other: E| set.contains(other) && other != first ==> below(first, other),
        ensures least(set) == first,
    {
        order_laws::<E>();
        least_is_least(set);
        if least(set) != first {
            assert(below(least(set), first));
            assert(below(first, least(set)));
        }
    }

    /// The listing of a finite set is increasing and holds exactly its
    /// elements.
    #[verifier::spinoff_prover]
    pub proof fn sorted_lists<E: Ord>(set: Set<E>)
        requires ordered::<E>(),
        ensures increasing(sorted(set)), sorted(set).to_set() == set,
            sorted(set).len() == set.len(),
        decreases set.len(),
    {
        if set.len() == 0 {
            assert(set =~= Set::empty());
            assert(sorted(set).to_set() =~= set);
        } else {
            least_is_least(set);
            let m = least(set);
            let rest = set.remove(m);
            sorted_lists(rest);
            let listed = sorted(set);
            assert(listed == seq![m] + sorted(rest));
            assert forall|i: int, j: int| 0 <= i < j < listed.len() implies below(listed[i], listed[j]) by {
                if i == 0 {
                    assert(listed[j] == sorted(rest)[j - 1]);
                    assert(rest.contains(sorted(rest)[j - 1]));
                }
            }
            assert forall|e: E| listed.to_set().contains(e) <==> set.contains(e) by {
                if set.contains(e) {
                    if e == m {
                        assert(listed[0] == e);
                        assert(listed.contains(e));
                    } else {
                        assert(rest.contains(e));
                        assert(sorted(rest).to_set().contains(e));
                        let k = choose|k: int| 0 <= k < sorted(rest).len() && sorted(rest)[k] == e;
                        assert(listed[k + 1] == e);
                        assert(listed.contains(e));
                    }
                }
                if listed.to_set().contains(e) {
                    assert(listed.contains(e));
                    let k = choose|k: int| 0 <= k < listed.len() && listed[k] == e;
                    if k > 0 {
                        assert(sorted(rest)[k - 1] == e);
                        assert(sorted(rest).contains(e));
                        assert(sorted(rest).to_set().contains(e));
                    }
                }
            }
            assert(listed.to_set() =~= set);
        }
    }

    /// An increasing sequence of exactly a set's elements is the set's
    /// listing: there is one way to list a set in order.
    pub proof fn sorted_unique<E: Ord>(set: Set<E>, items: Seq<E>)
        requires ordered::<E>(), increasing(items), items.to_set() == set,
        ensures items == sorted(set),
        decreases items.len(),
    {
        order_laws::<E>();
        if items.len() == 0 {
            assert(set =~= Set::empty());
        } else {
            let first = items[0];
            let rest = items.drop_first();
            assert(set.contains(first));
            assert forall|other: E| set.contains(other) && other != first implies below(first, other) by {
                let k = choose|k: int| 0 <= k < items.len() && items[k] == other;
                assert(k != 0);
            }
            least_unique(set, first);
            assert(increasing(rest));
            assert forall|e: E| rest.to_set().contains(e) <==> set.remove(first).contains(e) by {
                if rest.to_set().contains(e) {
                    let k = choose|k: int| 0 <= k < rest.len() && rest[k] == e;
                    assert(items[k + 1] == e);
                    assert(below(first, e));
                }
                if set.remove(first).contains(e) {
                    let k = choose|k: int| 0 <= k < items.len() && items[k] == e;
                    assert(rest[k - 1] == e);
                }
            }
            assert(rest.to_set() =~= set.remove(first));
            sorted_unique(set.remove(first), rest);
            assert(items =~= seq![first] + rest);
        }
    }

    /// No key is within crossed bounds.
    pub proof fn nothing_within<K: Ord>(low: Bound<K>, high: Bound<K>, key: K)
        requires ordered::<K>(), crossed(low, high),
        ensures !within(low, high, key),
    {
        order_laws::<K>();
        if within(low, high, key) {
            let (from, to) = match (low, high) {
                (Bound::Included(from), Bound::Included(to)) => (from, to),
                (Bound::Included(from), Bound::Excluded(to)) => (from, to),
                (Bound::Excluded(from), Bound::Included(to)) => (from, to),
                (Bound::Excluded(from), Bound::Excluded(to)) => (from, to),
                _ => (key, key),
            };
            assert(!(low is Unbounded) && !(high is Unbounded));
            assert(key.cmp_spec(&from) != Ordering::Less);
            assert(key.cmp_spec(&to) != Ordering::Greater);
            if key == from {
                assert(from.cmp_spec(&to) != Ordering::Greater);
            } else if key == to {
                assert(from.cmp_spec(&key) == Ordering::Less);
            } else {
                assert(key.cmp_spec(&from) == Ordering::Greater);
                assert(below(from, key));
                assert(key.cmp_spec(&to) == Ordering::Less);
                assert(below(key, to));
                assert(below(from, to));
            }
        }
    }

    /// The listing of a set starts with its least element, and is empty
    /// only when the set is.
    pub proof fn listing_starts<E: Ord>(set: Set<E>)
        requires ordered::<E>(),
        ensures sorted(set).len() == set.len(),
            set.len() > 0 ==> sorted(set)[0] == least(set),
    {
        sorted_lists(set);
        if set.len() > 0 {
            least_is_least(set);
        }
    }

    /// One of the first `upto` places of `keys` holds `key`.
    pub open spec fn named<K, P: Places<K>>(keys: P, key: K, upto: int) -> bool {
        exists|at: int| 0 <= at < upto && at < keys.spec_count() && keys.spec_place(at) == Some(key)
    }

    /// The pairs of `id` with each key the first `upto` places of `keys`
    /// hold.
    pub open spec fn keyed<K, I, P: Places<K>>(keys: P, id: I, upto: int) -> Set<(K, I)> {
        vstd::set_lib::set_int_range(0, upto)
            .filter(|at: int| at < keys.spec_count() && keys.spec_place(at) is Some)
            .map(|at: int| (place_key(keys, at), id))
    }

    /// The key in place `at` of `keys`, when there is one.
    pub open spec fn place_key<K, P: Places<K>>(keys: P, at: int) -> K {
        match keys.spec_place(at) {
            Some(key) => key,
            None => arbitrary(),
        }
    }

    /// The pairs of `id` with the keys `keys` names are those of its keys.
    pub broadcast proof fn keyed_contains<K, I, P: Places<K>>(keys: P, id: I, upto: int, pair: (K, I))
        ensures #[trigger] keyed(keys, id, upto).contains(pair) <==> pair.1 == id && named(keys, pair.0, upto),
    {
        let places = vstd::set_lib::set_int_range(0, upto)
            .filter(|at: int| at < keys.spec_count() && keys.spec_place(at) is Some);
        let key_of = |at: int| (place_key(keys, at), id);
        places.lemma_map_contains(key_of, pair);
        if pair.1 == id && named(keys, pair.0, upto) {
            let at = choose|at: int| 0 <= at < upto && at < keys.spec_count() && keys.spec_place(at) == Some(pair.0);
            assert(places.contains(at));
            assert(pair == key_of(at));
        }
    }

    /// The first pair a walk of the whole set gives is the least one held.
    pub proof fn first_listed<K: Ord, I: Ord>(held: Set<(K, I)>)
        requires ordered::<(K, I)>(),
        ensures sorted(keyed_within(held, Bound::Unbounded, Bound::Unbounded)).len() == held.len(),
            held.len() > 0 ==> sorted(keyed_within(held, Bound::Unbounded, Bound::Unbounded))[0] == least(held),
    {
        assert(keyed_within(held, Bound::<K>::Unbounded, Bound::<K>::Unbounded) =~= held);
        listing_starts(held);
    }

    /// The pairs of `id` with each key `value` names.
    pub open spec fn keys_at<T: Keys>(value: Option<T>, id: Id<T>) -> Set<(T::Key, Id<T>)> {
        match value {
            Some(value) => keyed(value.spec_keys(), id, value.spec_keys().spec_count() as int),
            None => Set::empty(),
        }
    }

    /// The pairs of key and id the live values of an arena name.
    pub open spec fn pairs_of<T: Keys, const N: usize>(arena: Arena<T, N>) -> Set<(T::Key, Id<T>)> {
        arena.values().dom().map(|slot: (usize, u32)| keys_at(Some(arena.values()[slot]), id_of::<T>(slot))).flatten()
    }

    /// A pair is named by the live values exactly when its id resolves to
    /// a value that names its key.
    pub proof fn pairs_of_contains<T: Keys, const N: usize>(arena: Arena<T, N>, pair: (T::Key, Id<T>))
        requires arena.fits(),
        ensures pairs_of(arena).contains(pair) <==> keys_at(arena.resolve(pair.1), pair.1).contains(pair),
    {
        broadcast use keyed_contains, id_of_names;
        let slots = arena.values().dom();
        let sets = |slot: (usize, u32)| keys_at(Some(arena.values()[slot]), id_of::<T>(slot));
        let id = pair.1;
        let slot = (id.slot_index(), id.slot_generation());
        arena.values_resolve(id);
        slots.map(sets).lemma_flatten_contains(pair);
        slots.lemma_map_contains(sets, keys_at(Some(arena.values()[slot]), id));
        if pairs_of(arena).contains(pair) {
            let part = choose|part: Set<(T::Key, Id<T>)>| slots.map(sets).contains(part) && part.contains(pair);
            let from = choose|from: (usize, u32)| slots.contains(from) && part == sets(from);
            assert(arena.values().contains_key(from));
            arena.values_id(from);
            assert(from.0 <= u32::MAX);
            assert(pair.1 == id_of::<T>(from));
            assert(from == slot);
        }
        if keys_at(arena.resolve(id), id).contains(pair) {
            assert(slots.contains(slot));
            assert(slots.map(sets).contains(sets(slot)));
        }
    }

    /// Every pair listed within bounds names a value here.
    pub proof fn listed_here<T: Keys, const N: usize>(arena: Arena<T, N>, low: Bound<T::Key>, high: Bound<T::Key>)
        requires arena.valid(), ordered::<(T::Key, Id<T>)>(),
        ensures forall|k: int| 0 <= k < sorted(keyed_within(pairs_of(arena), low, high)).len() ==>
            arena.resolve((#[trigger] sorted(keyed_within(pairs_of(arena), low, high))[k]).1) is Some,
    {
        broadcast use keyed_contains;
        let listed = sorted(keyed_within(pairs_of(arena), low, high));
        sorted_lists(keyed_within(pairs_of(arena), low, high));
        assert forall|k: int| 0 <= k < listed.len() implies arena.resolve((#[trigger] listed[k]).1) is Some by {
            assert(listed.to_set().contains(listed[k]));
            pairs_of_contains(arena, listed[k]);
        }
    }

    /// The pairs of key and id a walk gives, without the values.
    pub open spec fn found_pairs<'a, T: Keys>(items: Seq<(T::Key, Id<T>, &'a T)>) -> Seq<(T::Key, Id<T>)> {
        items.map_values(|item: (T::Key, Id<T>, &'a T)| (item.0, item.1))
    }

    /// Each value a walk gives is the one its id names.
    pub open spec fn resolved_found<'a, T: Keys, const N: usize>(
        arena: Arena<T, N>, items: Seq<(T::Key, Id<T>, &'a T)>,
    ) -> bool {
        forall|k: int| 0 <= k < items.len() ==> arena.resolve((#[trigger] items[k]).1) == Some(*items[k].2)
    }

    /// The ids a walk of matching values gives.
    pub open spec fn found_ids<'a, T>(items: Seq<(Id<T>, &'a T)>) -> Seq<Id<T>> {
        items.map_values(|item: (Id<T>, &'a T)| item.0)
    }

    /// The ids of the values that name `key`, in order.
    pub open spec fn named_ids<T: Keys, const N: usize>(arena: Arena<T, N>, key: T::Key) -> Seq<Id<T>> {
        sorted(keyed_within(pairs_of(arena), Bound::Included(key), Bound::Included(key)))
            .map_values(|pair: (T::Key, Id<T>)| pair.1)
    }

    /// The keys `value` names, as its `Keys` implementation specifies them,
    /// for code outside this crate, which cannot name the trait's
    /// specification itself.
    pub open spec fn keys_of<T: Keys>(value: T) -> T::Keys {
        value.spec_keys()
    }

    /// A valid arena's slots fit an id's index.
    pub proof fn arena_fits<T, const N: usize>(arena: Arena<T, N>)
        requires arena.valid(),
        ensures arena.fits(),
    {
    }

    /// One of `value`'s places holds `key`.
    pub open spec fn names<T: Keys>(value: T, key: T::Key) -> bool {
        named(value.spec_keys(), key, value.spec_keys().spec_count() as int)
    }

    /// An array of places holds `key` exactly when one of its entries is
    /// `key`.
    pub proof fn named_in_array<K: Copy, const N: usize>(keys: [Option<K>; N], key: K)
        ensures named(keys, key, keys.spec_count() as int)
            <==> exists|at: int| 0 <= at < N && #[trigger] keys[at] == Some(key),
    {
        if exists|at: int| 0 <= at < N && #[trigger] keys[at] == Some(key) {
            let at = choose|at: int| 0 <= at < N && #[trigger] keys[at] == Some(key);
            assert(keys.spec_place(at) == Some(key));
        }
    }

    /// `named_ids` lists each id once, and lists exactly the ids of the
    /// live values that name `key`.
    pub proof fn named_ids_live<T: Keys, const N: usize>(arena: Arena<T, N>, key: T::Key)
        requires arena.valid(), ordered::<T::Key>(),
        ensures named_ids(arena, key).no_duplicates(),
            forall|id: Id<T>| #[trigger] named_ids(arena, key).contains(id) <==> match arena.resolve(id) {
                Some(value) => names(value, key),
                None => false,
            },
    {
        broadcast use keyed_contains;
        keys_and_ids_ordered::<T>();
        order_laws::<T::Key>();
        order_laws::<(T::Key, Id<T>)>();
        let low = Bound::Included(key);
        let held = keyed_within(pairs_of(arena), low, low);
        let listed = sorted(held);
        let ids = named_ids(arena, key);
        sorted_lists(held);
        assert(key.cmp_spec(&key) == Ordering::Equal);
        // Every pair listed is under `key` itself.
        assert forall|k: int| 0 <= k < listed.len() implies (#[trigger] listed[k]).0 == key by {
            assert(listed.to_set().contains(listed[k]));
        }
        assert forall|i: int, j: int| 0 <= i < j < ids.len() implies ids[i] != ids[j] by {
            assert(below(listed[i], listed[j]));
            assert(listed[i].0 == key && listed[j].0 == key);
        }
        assert forall|id: Id<T>| #[trigger] ids.contains(id) <==> match arena.resolve(id) {
            Some(value) => names(value, key),
            None => false,
        } by {
            pairs_of_contains(arena, (key, id));
            if ids.contains(id) {
                let k = choose|k: int| 0 <= k < ids.len() && ids[k] == id;
                assert(listed[k].0 == key);
                assert(listed[k] == (key, id));
                assert(listed.to_set().contains(listed[k]));
            }
            if pairs_of(arena).contains((key, id)) {
                assert(held.contains((key, id)));
                assert(listed.to_set().contains((key, id)));
                let k = choose|k: int| 0 <= k < listed.len() && listed[k] == (key, id);
                assert(ids[k] == id);
            }
        }
    }

    /// Each value a walk of matching values gives is the one its id names.
    pub open spec fn resolved<'a, T, const N: usize>(arena: Arena<T, N>, items: Seq<(Id<T>, &'a T)>) -> bool {
        forall|k: int| 0 <= k < items.len() ==> arena.resolve((#[trigger] items[k]).0) == Some(*items[k].1)
    }

    /// `first` gave the least pair the values name, with its value, or
    /// nothing when they name none.
    pub open spec fn first_found<'a, T: Keys, const N: usize>(
        arena: Arena<T, N>, result: Option<(T::Key, Id<T>, &'a T)>,
    ) -> bool {
        match (first_of(pairs_of(arena)), result) {
            (None, None) => true,
            (Some(pair), Some(found)) => found.0 == pair.0 && found.1 == pair.1 && arena.resolve(pair.1) == Some(*found.2),
            _ => false,
        }
    }

    /// The pairs among `pairs` whose ids name a value of `values`, each with
    /// that value, in order.
    pub open spec fn here<'a, T: Keys, const N: usize>(
        values: &'a Arena<T, N>, pairs: Seq<(T::Key, Id<T>)>,
    ) -> Seq<(T::Key, Id<T>, &'a T)>
        decreases pairs.len(),
    {
        if pairs.len() == 0 {
            Seq::empty()
        } else {
            let rest = here(values, pairs.drop_first());
            match (*values).resolve(pairs[0].1) {
                Some(_) => seq![(pairs[0].0, pairs[0].1, &(*values).resolve(pairs[0].1)->Some_0)] + rest,
                None => rest,
            }
        }
    }

    /// What `here` gives for a sequence, from its first pair and the rest.
    pub proof fn here_front<'a, T: Keys, const N: usize>(values: &'a Arena<T, N>, pairs: Seq<(T::Key, Id<T>)>)
        ensures pairs.len() == 0 ==> here(values, pairs) == Seq::<(T::Key, Id<T>, &'a T)>::empty(),
            pairs.len() > 0 ==> here(values, pairs) == match (*values).resolve(pairs[0].1) {
                Some(_) => seq![(pairs[0].0, pairs[0].1, &(*values).resolve(pairs[0].1)->Some_0)]
                    + here(values, pairs.drop_first()),
                None => here(values, pairs.drop_first()),
            },
    {
    }

    /// When every id among `pairs` names a value, `here` keeps every pair,
    /// and each value it gives is the one its id names.
    pub proof fn here_all<'a, T: Keys, const N: usize>(values: &'a Arena<T, N>, pairs: Seq<(T::Key, Id<T>)>)
        ensures resolved_found(*values, here(values, pairs)),
            (forall|k: int| 0 <= k < pairs.len() ==> (*values).resolve((#[trigger] pairs[k]).1) is Some)
                ==> found_pairs(here(values, pairs)) == pairs,
        decreases pairs.len(),
    {
        if pairs.len() > 0 {
            let rest = pairs.drop_first();
            here_all(values, rest);
            here_front(values, pairs);
            let found = here(values, pairs);
            let after = here(values, rest);
            if (*values).resolve(pairs[0].1) is Some {
                assert forall|k: int| 0 <= k < found.len() implies
                    (*values).resolve((#[trigger] found[k]).1) == Some(*found[k].2) by {
                    if k > 0 {
                        assert(found[k] == after[k - 1]);
                    }
                }
            } else {
                assert(found == after);
            }
            if forall|k: int| 0 <= k < pairs.len() ==> (*values).resolve((#[trigger] pairs[k]).1) is Some {
                assert forall|k: int| 0 <= k < rest.len() implies (*values).resolve((#[trigger] rest[k]).1) is Some by {
                    assert(rest[k] == pairs[k + 1]);
                }
                assert((*values).resolve(pairs[0].1) is Some);
                assert(found_pairs(after) == rest);
                assert forall|k: int| 0 <= k < pairs.len() implies #[trigger] found_pairs(found)[k] == pairs[k] by {
                    if k > 0 {
                        assert(found[k] == after[k - 1]);
                        assert(rest[k - 1] == pairs[k]);
                    }
                }
                assert(found_pairs(found) =~= pairs);
            }
        } else {
            assert(found_pairs(here(values, pairs)) =~= pairs);
        }
    }

    /// One more place names a key when the earlier places or that place do.
    pub proof fn named_next<K, P: Places<K>>(keys: P, key: K, at: int)
        requires 0 <= at < keys.spec_count(),
        ensures named(keys, key, at + 1) <==> named(keys, key, at) || keys.spec_place(at) == Some(key),
    {
        if named(keys, key, at + 1) && keys.spec_place(at) != Some(key) {
            let place = choose|place: int| 0 <= place < at + 1 && place < keys.spec_count()
                && keys.spec_place(place) == Some(key);
            assert(named(keys, key, at));
        }
        if named(keys, key, at) {
            let place = choose|place: int| 0 <= place < at && place < keys.spec_count()
                && keys.spec_place(place) == Some(key);
            assert(named(keys, key, at + 1));
        }
        if keys.spec_place(at) == Some(key) {
            assert(named(keys, key, at + 1));
        }
    }

    /// Exec comparisons of keys give their order.
    pub proof fn compares<K: Ord>()
        requires ordered::<K>(),
        ensures K::obeys_partial_cmp_spec(),
            forall|a: K, b: K| #[trigger] a.partial_cmp_spec(&b) == Some(a.cmp_spec(&b)),
    {
        reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
        reveal(vstd::laws_cmp::obeys_cmp_ord);
    }

    /// `found` is the least element of `set`, or none when `set` is empty.
    pub open spec fn least_of<E: Ord>(found: Option<E>, set: Set<E>) -> bool {
        match found {
            None => set == Set::<E>::empty(),
            Some(found) => set.contains(found)
                && forall|other: E| set.contains(other) && other != found ==> below(found, other),
        }
    }

    /// Adding `item` to a set whose least element is known: `item` is the
    /// new least when it comes before the old one, and the old one stays
    /// least when not.
    pub proof fn least_with<E: Ord>(found: Option<E>, set: Set<E>, item: E)
        requires ordered::<E>(), least_of(found, set),
        ensures found is None || below(item, found->Some_0) ==> least_of(Some(item), set.insert(item)),
            found is Some && !below(item, found->Some_0) ==> least_of(found, set.insert(item)),
    {
        order_laws::<E>();
        match found {
            None => {
                assert forall|other: E| set.insert(item).contains(other) && other != item implies below(item, other) by {
                    assert(!set.contains(other));
                }
            },
            Some(best) => {
                if below(item, best) {
                    assert forall|other: E| set.insert(item).contains(other) && other != item implies below(item, other) by {
                        if other != best {
                            assert(below(best, other));
                        }
                    }
                } else if item != best {
                    total(item, best);
                }
            },
        }
    }

    /// Ids obey their order laws.
    pub proof fn ids_in_order<T>()
        ensures ordered::<Id<T>>(),
    {
        crate::arena::ids_concrete::<T>();
        crate::arena::ids_ordered::<T>();
    }

    /// Ids, and pairs of key and id, obey their order laws when the keys
    /// do.
    pub proof fn keys_and_ids_ordered<T: Keys>()
        requires ordered::<T::Key>(),
        ensures ordered::<Id<T>>(), ordered::<(T::Key, Id<T>)>(),
    {
        crate::arena::ids_concrete::<T>();
        crate::arena::ids_ordered::<T>();
        reveal(vstd::laws_eq::obeys_concrete_eq);
        assert(vstd::laws_cmp::obeys_cmp::<(T::Key, Id<T>)>());
        assert forall|x: (T::Key, Id<T>), y: (T::Key, Id<T>)|
            vstd::std_specs::cmp::PartialEqSpec::eq_spec(&x, &y) <==> x == y by {}
    }

    /// The keys of the entries of `map` whose value names `key`.
    pub open spec fn naming<K, V: Keys>(map: Map<K, V>, key: V::Key) -> Set<K> {
        map.dom().filter(|at: K| named(map[at].spec_keys(), key, map[at].spec_keys().spec_count() as int))
    }

    /// The keys of the entries whose value names `key`, in order.
    pub open spec fn named_keys<K: Ord, V: Keys>(map: Map<K, V>, key: V::Key) -> Seq<K> {
        sorted(naming(map, key))
    }

    /// The keys a walk of matching entries gives.
    pub open spec fn found_keys<'a, K, V>(items: Seq<(K, &'a V)>) -> Seq<K> {
        items.map_values(|item: (K, &'a V)| item.0)
    }

    /// Each value a walk of matching entries gives is the one under its
    /// key.
    pub open spec fn stored<'a, K, V>(map: Map<K, V>, items: Seq<(K, &'a V)>) -> bool {
        forall|k: int| 0 <= k < items.len() ==>
            map.contains_key((#[trigger] items[k]).0) && map[items[k].0] == *items[k].1
    }

    /// The keys among `keys` that the table holds, each with its value, in
    /// order.
    pub open spec fn kept<'a, K, V, const N: usize>(entries: &'a Table<K, V, N>, keys: Seq<K>) -> Seq<(K, &'a V)>
        decreases keys.len(),
    {
        if keys.len() == 0 {
            Seq::empty()
        } else {
            let rest = kept(entries, keys.drop_first());
            if (*entries)@.contains_key(keys[0]) {
                seq![(keys[0], &(*entries)@[keys[0]])] + rest
            } else {
                rest
            }
        }
    }

    /// What `kept` gives for a sequence, from its first key and the rest.
    pub proof fn kept_front<'a, K, V, const N: usize>(entries: &'a Table<K, V, N>, keys: Seq<K>)
        ensures keys.len() == 0 ==> kept(entries, keys) == Seq::<(K, &'a V)>::empty(),
            keys.len() > 0 ==> kept(entries, keys) == if (*entries)@.contains_key(keys[0]) {
                seq![(keys[0], &(*entries)@[keys[0]])] + kept(entries, keys.drop_first())
            } else {
                kept(entries, keys.drop_first())
            },
    {
    }

    /// When the table holds every key among `keys`, `kept` keeps every
    /// key; and each value it gives is the one under its key.
    pub proof fn kept_all<'a, K, V, const N: usize>(entries: &'a Table<K, V, N>, keys: Seq<K>)
        ensures stored((*entries)@, kept(entries, keys)),
            (forall|k: int| 0 <= k < keys.len() ==> (*entries)@.contains_key(#[trigger] keys[k]))
                ==> found_keys(kept(entries, keys)) == keys,
        decreases keys.len(),
    {
        if keys.len() > 0 {
            let rest = keys.drop_first();
            kept_all(entries, rest);
            let found = kept(entries, keys);
            let after = kept(entries, rest);
            if (*entries)@.contains_key(keys[0]) {
                assert forall|k: int| 0 <= k < found.len() implies
                    (*entries)@.contains_key((#[trigger] found[k]).0) && (*entries)@[found[k].0] == *found[k].1 by {
                    if k > 0 {
                        assert(found[k] == after[k - 1]);
                    }
                }
            } else {
                assert(found == after);
            }
            if forall|k: int| 0 <= k < keys.len() ==> (*entries)@.contains_key(#[trigger] keys[k]) {
                assert forall|k: int| 0 <= k < rest.len() implies (*entries)@.contains_key(#[trigger] rest[k]) by {
                    assert(rest[k] == keys[k + 1]);
                }
                assert((*entries)@.contains_key(keys[0]));
                assert forall|k: int| 0 <= k < keys.len() implies #[trigger] found_keys(found)[k] == keys[k] by {
                    if k > 0 {
                        assert(found[k] == after[k - 1]);
                        assert(rest[k - 1] == keys[k]);
                    }
                }
                assert(found_keys(found) =~= keys);
            }
        } else {
            assert(found_keys(kept(entries, keys)) =~= keys);
        }
    }

    /// The first item of a walk that lists every pair the values name,
    /// each with its value, is what `first` is to give.
    pub proof fn first_in_listing<'a, T: Keys, const N: usize>(arena: Arena<T, N>, items: Seq<(T::Key, Id<T>, &'a T)>)
        requires ordered::<(T::Key, Id<T>)>(), resolved_found(arena, items),
            found_pairs(items) == sorted(keyed_within(pairs_of(arena), Bound::Unbounded, Bound::Unbounded)),
        ensures first_found(arena, if items.len() > 0 { Some(items[0]) } else { None }),
    {
        first_listed(pairs_of(arena));
        if items.len() > 0 {
            assert(found_pairs(items)[0] == (items[0].0, items[0].1));
        }
    }
}
