//! Verus specifications for links in `src/world/link.rs`: where each side
//! of a link sits, and the order of the keys links are found by, which the
//! links' arena needs to obey the order laws.

use std::cmp::Ordering;

use vstd::prelude::*;
use vstd::std_specs::cmp::{OrdSpec, PartialEqSpec};

use super::super::budget::Node;
use super::super::core::{ProcKey, ProcKeyed};
use super::{BudgetId, End, Ends, Link, LinkKey, ProcId, Queued, Side};

verus! {
    /// Where the end at `side` sits in a link's two places: the inside
    /// end first.
    pub open(in crate::world) spec fn place(side: Side) -> int {
        match side {
            Side::Inside => 0,
            Side::Outside => 1,
        }
    }

    impl Ends {
        /// The end at `side`.
        pub open(super) spec fn end_at(&self, side: Side) -> End {
            self.ends[place(side)]
        }

        /// Both ends are open and hold nothing.
        pub open(in crate::world) spec fn hold_nothing(&self) -> bool {
            &&& self.end_at(Side::Inside).inbox@ == Seq::<Queued>::empty()
            &&& self.end_at(Side::Inside).held == 0
            &&& self.end_at(Side::Inside).open
            &&& self.end_at(Side::Outside).inbox@ == Seq::<Queued>::empty()
            &&& self.end_at(Side::Outside).held == 0
            &&& self.end_at(Side::Outside).open
        }
    }

    impl Link {
        /// The proc the end at `side` belongs to, if any.
        pub open(in crate::world) spec fn owner_at(&self, side: Side) -> Option<ProcId> {
            self.owners[place(side)]
        }
    }

    /// The order of two keys: every owner before every payer, owners by
    /// proc id, payers by budget id.
    pub open(in crate::world) spec fn link_key_order(first: LinkKey, second: LinkKey) -> Ordering {
        match (first, second) {
            (LinkKey::Owner(owner), LinkKey::Owner(other_owner)) =>
                OrdSpec::cmp_spec(&owner.0, &other_owner.0),
            (LinkKey::Owner(_), LinkKey::Payer(_)) => Ordering::Less,
            (LinkKey::Payer(_), LinkKey::Owner(_)) => Ordering::Greater,
            (LinkKey::Payer(payer), LinkKey::Payer(other_payer)) =>
                OrdSpec::cmp_spec(&payer.0, &other_payer.0),
        }
    }

    impl vstd::std_specs::cmp::PartialEqSpecImpl for LinkKey {
        open spec fn obeys_eq_spec() -> bool { true }
        open(in crate::world) spec fn eq_spec(&self, other: &Self) -> bool {
            match (*self, *other) {
                (LinkKey::Owner(owner), LinkKey::Owner(other_owner)) =>
                    PartialEqSpec::eq_spec(&owner, &other_owner),
                (LinkKey::Payer(payer), LinkKey::Payer(other_payer)) =>
                    PartialEqSpec::eq_spec(&payer, &other_payer),
                _ => false,
            }
        }
    }

    impl vstd::std_specs::cmp::PartialOrdSpecImpl for LinkKey {
        open spec fn obeys_partial_cmp_spec() -> bool { true }
        open(in crate::world) spec fn partial_cmp_spec(&self, other: &Self) -> Option<Ordering> {
            Some(link_key_order(*self, *other))
        }
    }

    impl vstd::std_specs::cmp::OrdSpecImpl for LinkKey {
        open spec fn obeys_cmp_spec() -> bool { true }
        open(in crate::world) spec fn cmp_spec(&self, other: &Self) -> Ordering {
            link_key_order(*self, *other)
        }
    }

    impl Link {
        /// Two links' keys compare equal exactly when they are the same.
        pub(in crate::world) proof fn keys_compare()
            ensures vstd::laws_eq::obeys_concrete_eq::<[Option<LinkKey>; 3]>(),
        {
            LinkKey::ordered();
            reveal(vstd::laws_eq::obeys_concrete_eq);
            broadcast use vstd::laws_eq::group_laws_eq;
            assert(vstd::laws_eq::obeys_concrete_eq::<Option<LinkKey>>());
            assert forall|x: [Option<LinkKey>; 3], y: [Option<LinkKey>; 3]|
                PartialEqSpec::eq_spec(&x, &y) <==> x == y by {
                assert(x =~= y <==> x[0] == y[0] && x[1] == y[1] && x[2] == y[2]);
            }
        }
    }

    impl LinkKey {
        /// The keys links are found by obey the order laws, as the proc
        /// ids and budget ids in them do.
        pub(in crate::world) proof fn ordered()
            ensures fictionet_buf::indexed_specs::ordered::<LinkKey>(),
        {
            ProcKey::ordered();
            fictionet_buf::indexed_specs::ids_in_order::<ProcKeyed>();
            fictionet_buf::indexed_specs::ids_in_order::<Node>();
            BudgetId::ordered();
            broadcast use vstd::laws_cmp::group_laws_cmp;
            reveal(vstd::laws_eq::obeys_concrete_eq);
            reveal(vstd::laws_eq::obeys_eq_spec_properties);
            reveal(vstd::laws_cmp::obeys_partial_cmp_spec_properties);
            reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
            reveal(vstd::laws_cmp::obeys_cmp_ord);
            assert(fictionet_buf::indexed_specs::ordered::<ProcId>());
            assert forall|x: LinkKey, y: LinkKey| PartialEqSpec::eq_spec(&x, &y) <==> x == y by {
                match (x, y) {
                    (LinkKey::Owner(a), LinkKey::Owner(b)) =>
                        assert(PartialEqSpec::eq_spec(&a, &b) <==> a == b),
                    (LinkKey::Payer(a), LinkKey::Payer(b)) =>
                        assert(PartialEqSpec::eq_spec(&a, &b) <==> a == b),
                    _ => {},
                }
            }
            assert(vstd::laws_eq::obeys_concrete_eq::<LinkKey>());
            assert(vstd::laws_cmp::obeys_cmp::<LinkKey>());
        }
    }

    impl Link {
        /// The keys a link names, as a specification.
        pub(super) open spec fn key_places(&self) -> [Option<LinkKey>; 3] {
            [
                match self.owners[0] {
                    Some(owner) => Some(LinkKey::Owner(owner)),
                    None => None,
                },
                match self.owners[1] {
                    Some(owner) => Some(LinkKey::Owner(owner)),
                    None => None,
                },
                Some(LinkKey::Payer(self.payer)),
            ]
        }
    }
}
