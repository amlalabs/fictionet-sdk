#![no_std]
//! State machines, the four ways to compose them, and the memory they share.
//!
//! A [`Machine`] is a struct and one function, [`Machine::step`]. It has a
//! lower side and an upper side, each of a kind ([`frames`], [`datagrams`],
//! [`stream`], [`messages`], or one of those [`keyed`]), and it is written
//! against the kind below it, never against a particular machine.
//!
//! Machines compose in four ways, and each composition is a machine again:
//! [`Over`] puts one on top of another, [`Each`] keeps one per key,
//! [`Either`] is one of two, and [`Then`] is one and then another.
//!
//! Nothing is pushed. A machine keeps what it has not yet handed out in its
//! own state and gives one thing when the machine that contains it pulls.
//! With every step it says which sides it takes from, and it is offered an
//! input only on a side it said yes to. A machine that is full takes
//! nothing, the machine feeding it keeps its output, and the stop travels
//! one machine at a time to something that can act on it.
//!
//! What crosses a side is handed over. The taker owns it, and a taker that
//! uses part of a buffer keeps the rest.
//!
//! One step is a bounded amount of work. A machine with more to do at the
//! same time says so and is stepped again, and the [`Driver`] steps the
//! world until nothing at that time is left to do. Nothing is counted.
//!
//! Memory comes from one allocator, [`Mem`], passed into every step. A
//! [`Driver`] holds the outermost machine and the memory and steps them.
//!
//! A world is copied by cloning its [`Driver`]: [`Mem::fork`] copies the
//! memory and, with [`Fork`], every machine, whose buffers keep their ids.
//! A [`Buffer`] is not `Clone`. A machine that wants a second buffer with
//! the same bytes calls [`Buffer::copy`].

extern crate alloc;
// The allocator's own tests, inside the crate, use the standard library.
#[cfg(test)]
extern crate std;

// The Fork derive names this crate by its own name, as it does everywhere.
extern crate self as fictionet_core;

mod driver;
mod each;
mod either;
mod entropy;
mod fork;
mod kind;
mod machine;
mod mem;
mod over;
mod then;

pub use driver::{Driver, lab};
pub use each::Each;
pub use either::{Choose, Chosen, Either};
pub use entropy::{Label, Stream};
pub use fictionet_derive::Fork;
pub use fork::{Fork, Forking};
pub use kind::{Bytes, Datagram, Lossy, Rise, Told, datagrams, frames, keyed, messages, stream};
pub use machine::{
    Cx, Gave, Gives, In, Input, Machine, Never, Next, NextOf, Out, Output, Side, Takes, Time, pull,
};
pub use mem::{AccountId, Buffer, Fault, Mem, Packet, Path, Refused, Size, Table, View};
pub use over::Over;
pub use then::Then;
