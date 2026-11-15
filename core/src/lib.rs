#![no_std]
//! Machines pull only what they can take. A world connects them by calls.

extern crate alloc;

mod entropy;
mod kind;
mod piece;
mod timers;

pub use entropy::{Label, Stream};
pub use kind::Bytes;
pub use piece::{Piece, take};
pub use timers::{TimerHeap, TimerList, Timers};

/// A moment on the world's clock.
#[derive(Clone, Copy, Debug, PartialEq, Eq, PartialOrd, Ord, Hash)]
pub struct Time(pub u64);

/// Something a `T` can be pulled from. `None` means nothing now.
pub trait Source<T> {
    fn next(&mut self) -> Option<T>;
}

/// Something that takes `T`s.
pub trait SM<T> {
    /// Brings the machine to `now`. Pulls from `inputs` only what it has
    /// room for. Returns `Some(now)` if it took or made anything, else when
    /// it next wants a step.
    fn step<I: Source<T>>(&mut self, now: Time, inputs: &mut I) -> Option<Time>;
}

/// A standard iterator used as a source.
pub struct FromIter<I>(pub I);

impl<I: Iterator> Source<I::Item> for FromIter<I> {
    fn next(&mut self) -> Option<I::Item> {
        self.0.next()
    }
}
