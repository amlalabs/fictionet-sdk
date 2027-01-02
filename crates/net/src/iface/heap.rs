//! Where the memory of a set on memory it owns comes from.

use core::alloc::Allocator;

use fictionet_block::{Block, Boxed, Filling, Table};
use fictionet_layer_ip::MessageOctets;

/// Gives blocks of memory, or refuses, and takes them back.
///
/// A set asks for its memory through this trait only, when it is made, when a
/// table grows, a connection's table of sent packets among them, and when a socket
/// is opened, so that it is the same code for
/// every allocator.
pub trait Heap<A: Allocator> {
    /// Whether it has memory to give after the set is made.
    const LATER: bool;

    /// `n` places of `value`, or `None` when they are refused.
    fn places<T: Clone>(&mut self, n: usize, value: T) -> Option<Block<T, A>>;

    /// Room for `n` values, or `None` when it is refused.
    fn room<T>(&mut self, n: usize) -> Option<Filling<T, A>>;

    /// Room for `places` values in `table`, or `false` when it is refused: the
    /// table is then as it was. The values in it stay.
    fn grow<T>(&mut self, table: &mut Table<T, A>, places: usize) -> bool;

    /// Takes back every block that `held` holds.
    fn give_back<T>(&mut self, held: T);
}

/// The heap of an allocator. Each block holds a clone of it, to go back to.
#[derive(Clone)]
pub struct HeapOf<A>(pub A);

impl<A: Allocator + Clone> Heap<A> for HeapOf<A> {
    const LATER: bool = true;

    fn places<T: Clone>(&mut self, n: usize, value: T) -> Option<Block<T, A>> {
        Block::repeat(value, n, self.0.clone()).ok()
    }

    fn room<T>(&mut self, n: usize) -> Option<Filling<T, A>> {
        Filling::new(n, self.0.clone()).ok()
    }

    fn grow<T>(&mut self, table: &mut Table<T, A>, places: usize) -> bool {
        table.grow(places).is_ok()
    }

    fn give_back<T>(&mut self, held: T) {
        drop(held);
    }
}

/// In place of a heap for tables that are not to grow: it refuses every request.
#[derive(Clone)]
pub struct NoHeap;

impl<A: Allocator> Heap<A> for NoHeap {
    const LATER: bool = false;

    fn places<T: Clone>(&mut self, _: usize, _: T) -> Option<Block<T, A>> {
        None
    }

    fn room<T>(&mut self, _: usize) -> Option<Filling<T, A>> {
        None
    }

    fn grow<T>(&mut self, _: &mut Table<T, A>, _: usize) -> bool {
        false
    }

    fn give_back<T>(&mut self, _: T) {}
}

/// A table that grows, and the heap its memory comes from.
#[cfg_attr(feature = "alloc", derive(Clone))]
pub struct OnHeap<T, A: Allocator, H> {
    pub table: Table<T, A>,
    pub heap: H,
}

impl<T, A: Allocator, H> AsRef<[T]> for OnHeap<T, A, H> {
    fn as_ref(&self) -> &[T] {
        self.table.as_ref()
    }
}

impl<T, A: Allocator, H> AsMut<[T]> for OnHeap<T, A, H> {
    fn as_mut(&mut self) -> &mut [T] {
        self.table.as_mut()
    }
}

/// The octets of the ICMP messages owed. Those that come are zero, and none come
/// when the heap refuses them.
impl<A: Allocator, H: Heap<A>> MessageOctets for OnHeap<u8, A, H> {
    const GROW: bool = H::LATER;

    fn more(&mut self, len: usize) {
        if self.heap.grow(&mut self.table, len) {
            while self.table.len() < len && self.table.push(0).is_ok() {}
        }
    }
}

/// Room for one more value in `table`, or `false` when it is refused: the table
/// is then as it was. A full table asks for twice its places, and when the heap
/// has not so much, for one place more.
pub fn more<T, A: Allocator, H: Heap<A>>(heap: &mut H, table: &mut Table<T, A>) -> bool {
    if !table.is_full() {
        return true;
    }
    let Some(one_more) = table.len().checked_add(1) else {
        return false;
    };
    heap.grow(table, table.more_places()) || heap.grow(table, one_more)
}

/// `value` in memory of its own, or `None` when that is refused.
pub fn boxed<T, A: Allocator, H: Heap<A>>(heap: &mut H, value: T) -> Option<Boxed<T, A>> {
    let room = heap.room(1);
    boxed_in(room, value)
}

/// `boxed`, once there is room for it.
fn boxed_in<T, A: Allocator>(room: Option<Filling<T, A>>, value: T) -> Option<Boxed<T, A>> {
    match room {
        Some(room) => room.boxed(value),
        None => None,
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
