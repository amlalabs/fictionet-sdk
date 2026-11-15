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
//! Memory comes from one allocator, [`Mem`], passed into every step. A
//! [`Driver`] holds the outermost machine and the memory and steps them.
//!
//! A world is copied with [`Fork`]: every machine forks its fields, a
//! [`Buffer`] forks to the same id, and [`Mem::fork`] copies the memory
//! those ids name.

mod driver;
mod each;
mod either;
mod kind;
mod machine;
mod mem;
mod over;
mod then;

pub use driver::{Driver, lab};
pub use each::{Among, By, Each, Keys, Maker};
pub use either::{Arm, Choose, Chosen, Either, Open};
pub use fictionet_buf::Fork;
pub use kind::{
    Bytes, Datagram, Held, Lossy, Rise, Tells, Told, datagrams, frames, keyed, messages, stream,
};
pub use machine::{
    Cx, Gave, Gives, In, Input, Machine, Never, Next, NextOf, Out, Output, Side, TURN, Takes, Time,
    pull,
};
pub use mem::{AccountId, Buffer, CHAIN, Fault, Mem, Packet, Path, Size, Table, View};
pub use over::Over;
pub use then::Then;
