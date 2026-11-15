#![no_std]
//! State machines with concrete types on each side.
//!
//! Values move between machines. Each machine owns what it keeps and
//! chooses its own storage. Byte inputs need only implement `AsRef<[u8]>`.
//! Machines compose with [`Over`], [`Either`] and [`Then`].

#[cfg(test)]
extern crate std;

mod driver;
mod either;
mod entropy;
mod kind;
mod machine;
mod over;
mod then;

pub use driver::Driver;
pub use either::Either;
pub use entropy::{Label, Stream};
pub use kind::{Bytes, Rise};
pub use machine::{Cx, Gave, Gives, In, Input, Machine, Next, Out, Output, Side, Takes, Time};
pub use over::Over;
pub use then::Then;
