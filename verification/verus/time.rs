//! The specification of `Instant` in `src/time.rs`: an instant is its
//! time since the start, a natural number of nanoseconds, and instants
//! compare as those numbers. Verus checks the comparisons written in
//! `src/time.rs` against it. Two standard-library contracts are trusted:
//! that `Duration` compares, for equality and for order, as its length.

use std::cmp::Ordering;
use std::time::Duration;

use vstd::prelude::*;

use super::Instant;

verus! {
    /// The length of a duration in nanoseconds. The standard library keeps
    /// it as seconds and nanoseconds; only its order matters here.
    pub uninterp spec fn nanos(duration: Duration) -> nat;

    /// The order of two lengths, as `Ord::cmp` returns it.
    pub open spec fn order(a: nat, b: nat) -> Ordering {
        if a < b {
            Ordering::Less
        } else if a == b {
            Ordering::Equal
        } else {
            Ordering::Greater
        }
    }

    /// Trusted standard library contract: `Duration` is equal exactly when
    /// its length is.
    #[verifier::external_fn_specification]
    pub fn duration_eq(a: &Duration, b: &Duration) -> (equal: bool)
        ensures equal == (nanos(*a) == nanos(*b)),
    {
        <Duration as PartialEq>::eq(a, b)
    }

    /// Trusted standard library contract: `Duration` orders as its length.
    #[verifier::external_fn_specification]
    pub fn duration_cmp(a: &Duration, b: &Duration) -> (ordering: Ordering)
        ensures ordering == order(nanos(*a), nanos(*b)),
    {
        <Duration as Ord>::cmp(a, b)
    }

    /// Trusted fact: two durations of the same length are the same
    /// duration. The standard library keeps a duration as whole seconds
    /// and the nanoseconds under one second, so its length fixes both.
    /// `Instant`'s equality needs it to be the values' own equality
    /// (`Instant::ordered`), and the world's wake keys need that to obey
    /// their order laws.
    pub axiom fn one_duration(a: Duration, b: Duration)
        requires nanos(a) == nanos(b),
        ensures a == b;

    impl Instant {
        /// The time since the start, in nanoseconds.
        pub open(super) spec fn at(self) -> nat {
            nanos(self.since_start)
        }

        /// Instants obey the order laws, and are equal, by `==`, exactly
        /// when they are the same value.
        pub(crate) proof fn ordered()
            ensures fictionet_buf::indexed_specs::ordered::<Instant>(),
        {
            reveal(vstd::laws_eq::obeys_concrete_eq);
            reveal(vstd::laws_eq::obeys_eq_spec_properties);
            reveal(vstd::laws_cmp::obeys_partial_cmp_spec_properties);
            reveal(vstd::laws_cmp::obeys_cmp_partial_ord);
            reveal(vstd::laws_cmp::obeys_cmp_ord);
            assert forall|x: Instant, y: Instant|
                vstd::std_specs::cmp::PartialEqSpec::eq_spec(&x, &y) <==> x == y by {
                if x.at() == y.at() {
                    one_duration(x.since_start, y.since_start);
                }
            }
        }
    }

    impl vstd::std_specs::cmp::PartialEqSpecImpl for Instant {
        open spec fn obeys_eq_spec() -> bool {
            true
        }

        open spec fn eq_spec(&self, other: &Instant) -> bool {
            self.at() == other.at()
        }
    }

    impl vstd::std_specs::cmp::PartialOrdSpecImpl for Instant {
        open spec fn obeys_partial_cmp_spec() -> bool {
            true
        }

        open spec fn partial_cmp_spec(&self, other: &Instant) -> Option<Ordering> {
            Some(order(self.at(), other.at()))
        }
    }

    impl vstd::std_specs::cmp::OrdSpecImpl for Instant {
        open spec fn obeys_cmp_spec() -> bool {
            true
        }

        open spec fn cmp_spec(&self, other: &Instant) -> Ordering {
            order(self.at(), other.at())
        }
    }
}
