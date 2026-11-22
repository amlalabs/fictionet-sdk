#![no_std]
//! Machines pull only what they can take. A world connects them by calls.
// The lints whose fix Aeneas cannot translate (CONTRIBUTING.md, "Lints").
#![allow(
    clippy::question_mark,
    reason = "`?` on an Option translates to the Try axioms of Aeneas's library"
)]
#![allow(
    clippy::option_if_let_else,
    reason = "Option::map_or and map_or_else are axioms in Aeneas's library"
)]
#![allow(
    clippy::manual_abs_diff,
    reason = "abs_diff is an axiom in Aeneas's library"
)]
#![allow(
    clippy::cast_possible_truncation,
    clippy::cast_possible_wrap,
    clippy::cast_sign_loss,
    reason = "the checked conversion, TryFrom between integers, is an axiom in Aeneas's library"
)]
#![allow(
    clippy::needless_bitwise_bool,
    reason = "with `&&` or `||` before an early return, Aeneas copies the rest of the \
              function once per operand; `&` and `|` keep one copy"
)]

#[cfg(test)]
extern crate alloc;

mod addresses;
pub mod byte_stream;
mod deque;
pub mod endpoints;
mod entropy;
pub mod layer;
mod piece;
pub mod pool;
mod queue;
pub mod rtt;
pub mod serial;
mod stack;
mod table;
mod timers;

pub use addresses::{Address, Prefix};
pub use deque::Deque;
pub use entropy::{ChaCha20, Generator, Stream};
pub use layer::Routed;
pub use piece::Piece;
pub use queue::{Queue, Ring};
pub use stack::{
    Adapter, Ascend, At, Convert, Crossed, Crossing, Demux, Descend, Down, Downward, Face, Fork,
    Number, Of, On, Outgoing, Over, Part, Pass, Routes, Stack, Up,
};
pub use table::{Fold, Matches, Table};
pub use timers::{TimerArmError, TimerTable};

/// A moment on the world's clock.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Time(pub u64);

/// How wakes combine. A wake is `Some` moment, or `None` for never.
impl Time {
    /// The earlier of two wakes; `None` is never.
    #[must_use]
    pub const fn earliest(a: Option<Self>, b: Option<Self>) -> Option<Self> {
        let Some(x) = a else {
            return b;
        };
        let Some(y) = b else {
            return a;
        };
        if x.0 <= y.0 { a } else { b }
    }

    /// Whether `wake` has come at `now`: it is `now` or an earlier moment.
    #[must_use]
    pub const fn due(wake: Option<Self>, now: Self) -> bool {
        match wake {
            Some(at) => at.0 <= now.0,
            None => false,
        }
    }
}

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
