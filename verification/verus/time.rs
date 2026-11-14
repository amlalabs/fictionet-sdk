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

    impl Instant {
        /// The time since the start, in nanoseconds.
        pub open(super) spec fn at(self) -> nat {
            nanos(self.since_start)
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

    impl SpecOrd for Instant {
        open spec fn spec_lt(self, rhs: Instant) -> bool {
            self.at() < rhs.at()
        }

        open spec fn spec_le(self, rhs: Instant) -> bool {
            self.at() <= rhs.at()
        }

        open spec fn spec_gt(self, rhs: Instant) -> bool {
            self.at() > rhs.at()
        }

        open spec fn spec_ge(self, rhs: Instant) -> bool {
            self.at() >= rhs.at()
        }
    }
}
