//! What both forms of the indexed containers are proved against: the pairs
//! of key and id a container holds, and the one listing of a finite set of
//! them in order. A form that yields a strictly increasing sequence of
//! exactly a set's elements yields that set's listing, so two forms proved
//! against the same set give the same sequence.

use vstd::laws_cmp::obeys_cmp;
use vstd::laws_eq::obeys_concrete_eq;
use vstd::prelude::*;
use vstd::std_specs::cmp::{OrdSpec, PartialOrdSpec};

use core::cmp::Ordering;
use core::ops::Bound;

verus! {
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
}
