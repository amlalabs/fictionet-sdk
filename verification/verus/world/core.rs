//! Verus specifications and lemmas for the core in `src/world/core.rs`:
//! the order of proc ids and of the keys procs are found by, which the
//! procs' arena needs to obey the order laws, the order of the keys the
//! posts table is kept by, and what every call on the core keeps.

use std::cmp::Ordering;
#[cfg(verus_world)]
use std::ops::{Bound, RangeInclusive};

#[cfg(verus_world)]
use fictionet_buf::Id;
#[cfg(verus_world)]
use fictionet_buf::indexed_specs::bounds_cross;
use fictionet_buf::indexed_specs::{first_of, ordered, pairs_of};
use vstd::prelude::*;
#[cfg(verus_world)]
use vstd::std_specs::cmp::PartialOrdIs;
use vstd::std_specs::cmp::{OrdSpec, PartialEqSpec};
#[cfg(verus_world)]
use vstd::std_specs::range::{RangeBoundsSpec, RangeInclusiveView};

#[cfg(verus_world)]
use super::{Asked, Core, Link, PostKey};
use super::{ProcId, ProcKey, ProcKeyed};
use crate::time::Instant;

verus! {
    impl vstd::std_specs::cmp::PartialEqSpecImpl for ProcId {
        open spec fn obeys_eq_spec() -> bool { true }
        open(super) spec fn eq_spec(&self, other: &Self) -> bool {
            PartialEqSpec::eq_spec(&self.0, &other.0)
        }
    }

    impl vstd::std_specs::cmp::PartialOrdSpecImpl for ProcId {
        open spec fn obeys_partial_cmp_spec() -> bool { true }
        open(super) spec fn partial_cmp_spec(&self, other: &Self) -> Option<Ordering> {
            Some(OrdSpec::cmp_spec(&self.0, &other.0))
        }
    }

    impl vstd::std_specs::cmp::OrdSpecImpl for ProcId {
        open spec fn obeys_cmp_spec() -> bool { true }
        open(super) spec fn cmp_spec(&self, other: &Self) -> Ordering {
            OrdSpec::cmp_spec(&self.0, &other.0)
        }
    }

    /// The order of two keys: every wake before every parent, wakes by
    /// time and then arming, parents by proc id.
    pub open(super) spec fn key_order(first: ProcKey, second: ProcKey) -> Ordering {
        match (first, second) {
            (ProcKey::Wake(at, arming), ProcKey::Wake(other_at, other_arming)) =>
                match OrdSpec::cmp_spec(&at, &other_at) {
                    Ordering::Equal => OrdSpec::cmp_spec(&arming, &other_arming),
                    order => order,
                },
            (ProcKey::Wake(..), ProcKey::Parent(_)) => Ordering::Less,
            (ProcKey::Parent(_), ProcKey::Wake(..)) => Ordering::Greater,
            (ProcKey::Parent(parent), ProcKey::Parent(other_parent)) =>
                OrdSpec::cmp_spec(&parent.0, &other_parent.0),
        }
    }

    impl vstd::std_specs::cmp::PartialEqSpecImpl for ProcKey {
        open spec fn obeys_eq_spec() -> bool { true }
        open(super) spec fn eq_spec(&self, other: &Self) -> bool {
            match (*self, *other) {
                (ProcKey::Wake(at, arming), ProcKey::Wake(other_at, other_arming)) =>
                    PartialEqSpec::eq_spec(&at, &other_at) && arming == other_arming,
                (ProcKey::Parent(parent), ProcKey::Parent(other_parent)) =>
                    PartialEqSpec::eq_spec(&parent, &other_parent),
                _ => false,
            }
        }
    }

    impl vstd::std_specs::cmp::PartialOrdSpecImpl for ProcKey {
        open spec fn obeys_partial_cmp_spec() -> bool { true }
        open(super) spec fn partial_cmp_spec(&self, other: &Self) -> Option<Ordering> {
            Some(key_order(*self, *other))
        }
    }

    impl vstd::std_specs::cmp::OrdSpecImpl for ProcKey {
        open spec fn obeys_cmp_spec() -> bool { true }
        open(super) spec fn cmp_spec(&self, other: &Self) -> Ordering {
            key_order(*self, *other)
        }
    }

    impl ProcKey {
        /// Proc ids and the keys procs are found by obey the order laws, as
        /// the arena ids and instants in them do.
        pub(in crate::world) proof fn ordered()
            ensures ordered::<ProcId>(), ordered::<ProcKey>(),
        {
            fictionet_buf::indexed_specs::ids_in_order::<ProcKeyed>();
            Instant::ordered();
            broadcast use vstd::laws_cmp::group_laws_cmp;
            reveal(vstd::laws_eq::obeys_concrete_eq);
            reveal(vstd::laws_eq::obeys_eq_spec_properties);
            reveal(vstd::laws_cmp::obeys_partial_cmp_spec_properties);
            reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
            reveal(vstd::laws_cmp::obeys_cmp_ord);
            assert(vstd::laws_cmp::obeys_cmp::<u64>());
        }
    }

    impl ProcKeyed {
        /// Two procs' keys compare equal exactly when they are the same.
        pub(in crate::world) proof fn keys_compare()
            ensures vstd::laws_eq::obeys_concrete_eq::<[Option<ProcKey>; 2]>(),
        {
            ProcKey::ordered();
            reveal(vstd::laws_eq::obeys_concrete_eq);
            broadcast use vstd::laws_eq::group_laws_eq;
            assert(vstd::laws_eq::obeys_concrete_eq::<Option<ProcKey>>());
            assert forall|x: [Option<ProcKey>; 2], y: [Option<ProcKey>; 2]|
                vstd::std_specs::cmp::PartialEqSpec::eq_spec(&x, &y) <==> x == y by {
                assert(x =~= y <==> x[0] == y[0] && x[1] == y[1]);
            }
        }
    }

    /// The order of two post keys: by inbox, and then by arming.
    #[cfg(verus_world)]
    pub open(super) spec fn post_order(first: PostKey, second: PostKey) -> Ordering {
        match OrdSpec::cmp_spec(&first.link, &second.link) {
            Ordering::Equal => OrdSpec::cmp_spec(&first.armed, &second.armed),
            order => order,
        }
    }

    #[cfg(verus_world)]
    impl vstd::std_specs::cmp::PartialEqSpecImpl for PostKey {
        open spec fn obeys_eq_spec() -> bool { true }
        open(super) spec fn eq_spec(&self, other: &Self) -> bool {
            PartialEqSpec::eq_spec(&self.link, &other.link) && self.armed == other.armed
        }
    }

    #[cfg(verus_world)]
    impl vstd::std_specs::cmp::PartialOrdSpecImpl for PostKey {
        open spec fn obeys_partial_cmp_spec() -> bool { true }
        open(super) spec fn partial_cmp_spec(&self, other: &Self) -> Option<Ordering> {
            Some(post_order(*self, *other))
        }
    }

    #[cfg(verus_world)]
    impl vstd::std_specs::cmp::OrdSpecImpl for PostKey {
        open spec fn obeys_cmp_spec() -> bool { true }
        open(super) spec fn cmp_spec(&self, other: &Self) -> Ordering {
            post_order(*self, *other)
        }
    }

    #[cfg(verus_world)]
    impl PostKey {
        /// Post keys obey the order laws, as the link ids and armings in
        /// them do.
        pub(in crate::world) proof fn ordered()
            ensures ordered::<PostKey>(),
        {
            fictionet_buf::indexed_specs::ids_in_order::<Link>();
            broadcast use vstd::laws_cmp::group_laws_cmp;
            reveal(vstd::laws_eq::obeys_concrete_eq);
            reveal(vstd::laws_eq::obeys_eq_spec_properties);
            reveal(vstd::laws_cmp::obeys_partial_cmp_spec_properties);
            reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
            reveal(vstd::laws_cmp::obeys_cmp_ord);
            assert(vstd::laws_cmp::obeys_cmp::<u64>());
        }
    }

    #[cfg(verus_world)]
    impl Asked {
        /// Two asks' keys compare equal exactly when they are the same.
        pub(in crate::world) proof fn keys_compare()
            ensures vstd::laws_eq::obeys_concrete_eq::<[Option<ProcId>; 1]>(),
        {
            ProcKey::ordered();
            reveal(vstd::laws_eq::obeys_concrete_eq);
            broadcast use vstd::laws_eq::group_laws_eq;
            assert(vstd::laws_eq::obeys_concrete_eq::<Option<ProcId>>());
            assert forall|x: [Option<ProcId>; 1], y: [Option<ProcId>; 1]|
                vstd::std_specs::cmp::PartialEqSpec::eq_spec(&x, &y) <==> x == y by {
                assert(x =~= y <==> x[0] == y[0]);
            }
        }
    }

    /// `range` holds every post key under the inbox `link`, from the
    /// first arming to the last, and its bounds do not cross.
    #[cfg(verus_world)]
    pub open(super) spec fn all_of(link: Id<Link>, range: RangeInclusive<PostKey>) -> bool {
        &&& range.spec_start_bound() == Bound::Included(&PostKey { link, armed: 0 })
        &&& range.spec_end_bound() == Bound::Included(&PostKey { link, armed: u64::MAX })
        &&& !bounds_cross(range.spec_start_bound(), range.spec_end_bound())
    }

    /// The range from an inbox's first arming to its last is in order, so
    /// its bounds are those two keys, included.
    #[cfg(verus_world)]
    pub(super) proof fn all_of_bounds(link: Id<Link>, range: RangeInclusive<PostKey>)
        requires range@ == (RangeInclusiveView {
            start: PostKey { link, armed: 0 }, end: PostKey { link, armed: u64::MAX }, exhausted: false }),
        ensures all_of(link, range),
    {
        PostKey::ordered();
        broadcast use vstd::std_specs::range::axiom_range_inclusive_out_of_order;
        reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
        reveal(vstd::laws_cmp::obeys_cmp_ord);
        let (low, high) = (PostKey { link, armed: 0 }, PostKey { link, armed: u64::MAX });
        assert(OrdSpec::cmp_spec(&link, &link) == Ordering::Equal);
        assert(post_order(low, high) == Ordering::Less);
        assert(low.is_le(&high));
    }

    #[cfg(verus_world)]
    impl Core {
        /// What every call on the core keeps: the procs' and links' paired
        /// arenas, the asks' arena and the posts table each keep their
        /// own invariant.
        pub open(in crate::world) spec fn kept(&self) -> bool {
            &&& self.procs.paired()
            &&& self.links.paired()
            &&& self.asks.arena().valid()
            &&& self.asks.indexed()
            &&& self.posts.indexed()
        }

        /// Whether `id` names a proc that has not retired.
        pub open(in crate::world) spec fn has_proc(&self, id: ProcId) -> bool {
            self.procs.rest_at(id.0).is_some()
        }

        /// The earliest wake time of any proc: the time of the least key
        /// the procs name, if that key is a wake.
        pub open(in crate::world) spec fn first_wake_spec(&self) -> Option<Instant> {
            match first_of(pairs_of(self.procs.keyed_arena())) {
                Some((ProcKey::Wake(at, _), _)) => Some(at),
                _ => None,
            }
        }
    }
}
