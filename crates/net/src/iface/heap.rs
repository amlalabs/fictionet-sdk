//! Where the memory of a set on memory it owns comes from.

use core::alloc::Allocator;

use fictionet_block::{Block, Filling};

/// Gives blocks of memory, or refuses, and takes them back.
///
/// The construction of a set asks for its memory through this trait only, so
/// that it is the same code for every allocator.
pub trait Heap<A: Allocator> {
    /// `n` places of `value`, or `None` when they are refused.
    fn places<T: Clone>(&mut self, n: usize, value: T) -> Option<Block<T, A>>;

    /// Room for `n` values, or `None` when it is refused.
    fn room<T>(&mut self, n: usize) -> Option<Filling<T, A>>;

    /// Takes back every block that `held` holds.
    fn give_back<T>(&mut self, held: T);
}

/// The heap of an allocator. Each block holds a clone of it, to go back to.
pub struct HeapOf<A>(pub A);

impl<A: Allocator + Clone> Heap<A> for HeapOf<A> {
    fn places<T: Clone>(&mut self, n: usize, value: T) -> Option<Block<T, A>> {
        Block::repeat(value, n, self.0.clone()).ok()
    }

    fn room<T>(&mut self, n: usize) -> Option<Filling<T, A>> {
        Filling::new(n, self.0.clone()).ok()
    }

    fn give_back<T>(&mut self, held: T) {
        drop(held);
    }
}

/// `first` with `second`. When `second` was refused, `first` goes back.
pub fn with<A: Allocator, H: Heap<A>, X, Y>(
    heap: &mut H,
    first: X,
    second: Option<Y>,
) -> Option<(X, Y)> {
    if let Some(second) = second {
        Some((first, second))
    } else {
        heap.give_back(first);
        None
    }
}
