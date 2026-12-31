//! Memory from an allocator, whose refusal is an answer.
//!
//! A [`Block`] holds a number of values fixed when it is made, in memory of
//! any [`Allocator`](core::alloc::Allocator). It never grows. A [`Filling`] is a block on its way:
//! room for the values, which are put in one by one. A [`Table`] is for a
//! number of values not known before: it takes more memory when it is asked to. A
//! [`Boxed`] is one value with memory of its own.
//!
//! Without an allocator, [`Filling::cut`] takes the memory from octets the
//! program lends, a [`Region`].
//!
//! When the allocator refuses, the call says so and nothing is left behind.
//! A block goes back to its allocator when it is dropped, with the size and
//! the alignment it was asked for. The one call that can end the program for
//! lack of memory is `clone`, as with a `Vec`.
//!
//! This crate needs `core` and an allocator only. The feature `alloc` adds
//! the global allocator ([`DefaultAllocator`]) and `clone`, whose way to end
//! the program is in the `alloc` crate. All unsafe code is in the module
//! `room`.
//!
//! ```
//! use std::alloc::Global;
//! use fictionet_block::{Block, Filling};
//!
//! let mut octets = Block::repeat(0u8, 1500, Global)?;
//! octets[0] = 0x45;
//! assert_eq!(octets.len(), 1500);
//!
//! let mut names = Filling::new(2, Global)?;
//! for name in ["one", "two"] {
//!     names.push(name).expect("there is room for two");
//! }
//! let names = names.full().expect("two of two are in");
//! assert_eq!(*names, ["one", "two"]);
//! # Ok::<(), std::alloc::AllocError>(())
//! ```
#![no_std]
#![cfg_attr(fictionet_model, feature(allocator_api))]

#[cfg(feature = "alloc")]
extern crate alloc;
#[cfg(kani)]
extern crate std;

mod allocator;
mod block;
mod boxed;
mod region;
mod room;
mod table;

pub use allocator::{DEFAULT_ALLOCATOR, DefaultAllocator};
pub use block::{Block, Filling};
pub use boxed::Boxed;
pub use region::{Borrowed, Region};
pub use table::Table;
