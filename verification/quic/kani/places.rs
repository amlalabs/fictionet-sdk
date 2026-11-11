//! Descriptor growth within its charge
//!
//! Compiled into `connection/places.rs` under `cfg(kani)`. `make_room` is
//! the growth of both the reassembly heap and the send queue; these
//! harnesses run it on a full heap of four `u64` descriptors, so the
//! solver sees one growth and its charge without the descriptors' own
//! contents. Filling the heap through `make_room`, or growing a `VecDeque`,
//! ran CBMC out of 10 GiB.

use std::collections::BinaryHeap;

use fictionet_buf::Budget;

use super::*;
use crate::counting::{counted_proof, measure};

const PLACE: usize = size_of::<u64>();

/// Four descriptors, filling an allocation `charge` pays for
fn full(budget: &Budget) -> (BinaryHeap<u64>, Charge) {
    let charge = budget.charge(4 * PLACE).unwrap();
    let mut places = Vec::with_capacity(4);
    places.extend([3, 2, 1, 0]);
    (BinaryHeap::from(places), charge)
}

counted_proof! {
    /// Growing from four places to eight, the old allocation alive beside
    /// the new one while the descriptors move, stays within twelve places'
    /// charge and asks for eight; afterwards only the eight are charged.
    #[kani::unwind(6)]
    fn descriptor_growth_charges_the_old_places_while_they_move() {
        let budget = Budget::new(12 * PLACE);
        let (mut places, mut charge) = full(&budget);
        let (grown, cost) = measure(|| make_room(&mut places, &mut charge));
        assert!(grown);
        assert_eq!(places.capacity(), 8);
        assert_eq!(places.iter().copied().sum::<u64>(), 6);
        assert!(cost.peak <= 12 * PLACE);
        let per = 0;
        let fixed = 8 * PLACE;
        assert!(cost.requested <= per * 0 + fixed);
        assert_eq!(charge.bytes(), 8 * PLACE);
        assert_eq!(budget.used(), 8 * PLACE);
        std::mem::forget((places, charge, budget));
    }
}

counted_proof! {
    /// A budget with room for the eight new places but not for the four
    /// old ones beside them refuses the growth, which allocates nothing.
    #[kani::unwind(6)]
    fn descriptor_growth_without_room_for_the_move_allocates_nothing() {
        let budget = Budget::new(11 * PLACE);
        let (mut places, mut charge) = full(&budget);
        let (grown, cost) = measure(|| make_room(&mut places, &mut charge));
        assert!(!grown);
        assert_eq!(places.capacity(), 4);
        assert_eq!(charge.bytes(), 4 * PLACE);
        assert!(cost.peak <= 0);
        assert!(cost.requested <= 0);
        std::mem::forget((places, charge, budget));
    }
}
