//! Growing a container of descriptors only within a charge
//!
//! The reassembly heap and the send queue keep one descriptor per piece of
//! a stream. Each grows like a vector: a larger allocation is made, the
//! descriptors move into it and the old one is freed. Before that, its
//! charge grows to the new capacity, and the old allocation, alive beside
//! the new one until the move ends, is charged too until it is freed. Only
//! the current capacity stays charged, and it is kept for reuse.

use std::collections::{BinaryHeap, VecDeque};

use fictionet_buf::Charge;

/// A container of descriptors that grows by reallocating
pub(super) trait Places {
    /// A descriptor
    type Item;
    /// The descriptors it holds
    fn len(&self) -> usize;
    /// The descriptors its allocation has room for
    fn capacity(&self) -> usize;
    /// Make room for `additional` more descriptors than it holds
    fn reserve_exact(&mut self, additional: usize);
}

impl<T: Ord> Places for BinaryHeap<T> {
    type Item = T;
    fn len(&self) -> usize {
        self.len()
    }
    fn capacity(&self) -> usize {
        self.capacity()
    }
    fn reserve_exact(&mut self, additional: usize) {
        self.reserve_exact(additional)
    }
}

impl<T> Places for VecDeque<T> {
    type Item = T;
    fn len(&self) -> usize {
        self.len()
    }
    fn capacity(&self) -> usize {
        self.capacity()
    }
    fn reserve_exact(&mut self, additional: usize) {
        self.reserve_exact(additional)
    }
}

/// Room for one more descriptor in `places`, whose allocation `charge`
/// pays for: doubled when full, four places at first. Returns false,
/// changing nothing, when the budget refuses.
pub(super) fn make_room<P: Places>(places: &mut P, charge: &mut Charge) -> bool {
    let place = size_of::<P::Item>();
    if places.len() < places.capacity() {
        return true;
    }
    let Some(capacity) = places.capacity().checked_mul(2).map(|n| n.max(4)) else {
        return false;
    };
    let Some(bytes) = capacity.checked_mul(place) else {
        return false;
    };
    let Some(moving) = charge.grow_to_moving(bytes, places.capacity() * place) else {
        return false;
    };
    places.reserve_exact(capacity - places.len());
    debug_assert_eq!(
        places.capacity(),
        capacity,
        "the allocation is what was charged"
    );
    drop(moving);
    true
}

#[cfg(kani)]
#[path = "../../../verification/quic/kani/places.rs"]
mod proofs;
