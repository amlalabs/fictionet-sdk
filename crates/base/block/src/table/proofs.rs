//! Kani proofs of the `clone` of a table and of a block.

use crate::room::proofs::Moving;
use crate::{Filling, Table};

/// The most places tried.
const MOST: usize = 3;

/// The clone of a table has its values and its places, in a block of its own:
/// what then happens to the one is not seen in the other.
#[kani::proof]
#[kani::unwind(8)]
fn a_cloned_table_is_its_own() {
    let allocator = Moving::granting();
    let places = kani::any_where(|&places| places <= MOST);
    let len = kani::any_where(|&len| len <= places);
    let given: [u16; MOST] = kani::any();
    let mut filling = Filling::new(places, &allocator).expect("granted");
    for &value in &given[..len] {
        assert!(filling.push(value).is_ok());
    }
    let mut table = Table::from(filling);
    let mut copy = table.clone();
    assert!(copy.as_ref() == &given[..len] && copy.0.places() == places);
    if let Some(first) = table.as_mut().first_mut() {
        *first = kani::any();
    }
    assert!(table.push(kani::any()).is_ok() == (len < places));
    assert!(copy.as_ref() == &given[..len]);
    drop(table);
    assert!(copy.push(kani::any()).is_ok() == (len < places));
    assert!(copy.as_ref()[..len] == given[..len]);
    drop(copy);
    assert!(allocator.none_out());
}

/// The same for a block, which is full.
#[kani::proof]
#[kani::unwind(8)]
fn a_cloned_block_is_its_own() {
    let allocator = Moving::granting();
    let places = kani::any_where(|&places| places <= MOST);
    let given: [u16; MOST] = kani::any();
    let mut filling = Filling::new(places, &allocator).expect("granted");
    for &value in &given[..places] {
        assert!(filling.push(value).is_ok());
    }
    let mut block = filling.full().expect("each place has a value");
    let copy = block.clone();
    if let Some(first) = block.first_mut() {
        *first = kani::any();
    }
    drop(block);
    assert!(copy.as_ref() == &given[..places]);
    drop(copy);
    assert!(allocator.none_out());
}
