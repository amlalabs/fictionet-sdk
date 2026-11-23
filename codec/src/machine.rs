//! Machines that pull only what they can take, for the parsers that take
//! their input a byte at a time: a machine takes `T`s from a [`Source`]
//! with [`SM::step`], and gives what it made from a [`Source`] of its own.

use fictionet_core::{Piece, Time};

/// Something a `T` can be pulled from. `None` means nothing now.
pub trait Source<T> {
    /// Takes the next item, or `None` when there is none now.
    fn next(&mut self) -> Option<T>;

    /// The next items in order, when held contiguously: the items that
    /// calls of `next` would give, one each.
    fn ready(&self) -> &[T] {
        &[]
    }

    /// Takes the first `n` items of `ready`, leaving the source exactly as
    /// `n` calls of `next` would.
    fn skip(&mut self, n: usize) {
        let _ = n;
    }

    /// The item `next` would give, read where it sits. The default shows
    /// nothing: a source shows its items in place only when it defines
    /// `front` and `discard` together.
    fn front(&self) -> Option<&T> {
        None
    }

    /// Drops the item `front` shows, leaving the source exactly as `next`
    /// would. With nothing shown, it does nothing.
    fn discard(&mut self) {}

    /// The octets that go with the item `front` shows, read where they
    /// sit. They come in two pieces because a ring of octets can wrap; the
    /// second piece is empty when they lie in one run. The default shows
    /// none.
    fn octets(&self) -> (&[u8], &[u8]) {
        (&[], &[])
    }
}

/// Something that takes `T`s.
pub trait SM<T> {
    /// Brings the machine to `now`. Pulls from `inputs` only what it has
    /// room for. Returns `Some(now)` if it took or made anything, else when
    /// it next wants a step.
    fn step<I: Source<T>>(&mut self, now: Time, inputs: &mut I) -> Option<Time>;
}

/// A source that says, without giving anything, whether it holds a `T`.
pub trait Holds<T> {
    /// Whether `next` gives an item now.
    fn holds(&self) -> bool;
}

/// A machine that says, without stepping, whether it has room for a `T`.
///
/// A neighbor that shows its next item asks `room_for` with that item, so a
/// machine whose room depends on the item (a demux, whose routes fill
/// separately) is asked about the item it would be given. `room` is the
/// answer for any item, for a neighbor that cannot show its next one.
pub trait Room<T> {
    /// Whether a step now takes an item when its inputs hold one, whatever
    /// that item is.
    fn room(&self) -> bool;

    /// Whether a step now takes `item` when its inputs show it next. A
    /// machine whose room does not depend on the item answers as `room`
    /// does.
    fn room_for(&self, item: &T) -> bool {
        let _ = item;
        self.room()
    }
}

/// A machine that says when it next has work.
pub trait Wake {
    /// The earliest moment at which a step does something with no new
    /// input. `None` is never. A moment that has passed means the work is
    /// waiting for a step. A step that takes no input does something only
    /// once this moment has come.
    fn wake(&self) -> Option<Time>;
}

/// A standard iterator used as a source.
pub struct FromIter<I>(pub I);

impl<I: Iterator> Source<I::Item> for FromIter<I> {
    fn next(&mut self) -> Option<I::Item> {
        self.0.next()
    }
}

/// A source of at most one item: how a caller hands one input to the
/// machine that owns it. The item stays when the machine does not take it.
/// It shows the item where it sits.
pub struct One<T>(pub Option<T>);

impl<T> Source<T> for One<T> {
    fn next(&mut self) -> Option<T> {
        self.0.take()
    }

    fn front(&self) -> Option<&T> {
        match &self.0 {
            Some(item) => Some(item),
            None => None,
        }
    }

    fn discard(&mut self) {
        self.0 = None;
    }
}

/// An item on its way up, for a machine with an item each way.
pub struct Up<T>(pub T);

/// An item on its way down, for a machine with an item each way.
pub struct Down<T>(pub T);

/// A piece gives the bytes of its range, in order.
impl<B: AsRef<[u8]>> Source<u8> for Piece<B> {
    fn next(&mut self) -> Option<u8> {
        self.take_byte()
    }

    fn ready(&self) -> &[u8] {
        self.as_ref()
    }

    fn skip(&mut self, n: usize) {
        Self::skip(self, n);
    }
}
