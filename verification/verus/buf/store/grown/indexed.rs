//! The Verus view of the tree form of `IndexedArena`: its values, as the
//! arena that holds them. The contracts sit on the methods in
//! `buf/src/store/grown/indexed.rs` and are the arena's own, restated over
//! this view. The set of pairs beside the values is not part of the view:
//! the methods that change it are checked to be free of panics, and the
//! answers it gives by key are not specified here.

use vstd::prelude::*;

use super::super::super::indexed::Keys;
use super::IndexedArena;
use crate::Arena;

verus! {
    impl<T: Keys, const N: usize> IndexedArena<T, N> {
        /// The values, held as an arena.
        pub open(super) spec fn arena(&self) -> Arena<T, N> {
            self.values
        }
    }
}
