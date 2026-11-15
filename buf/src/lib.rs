#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene, allocator_api))]
//! The stores a Fictionet world keeps its state in, and forking them.
//!
//! An [`Arena`] keeps values that one part of a world names by [`Id`]
//! from another, and [`Fork`] copies a value into a fork of its world.
//! [`Seq`], [`Fifo`] and [`Table`] are the containers a world keeps its
//! state in: the standard ones in a normal build, and small arrays under
//! Kani, so a proof checks the world's logic and not the standard library.
//! [`IndexedArena`] and [`IndexedTable`] also find values by the [`Keys`]
//! the values name, with the same switch, so a world keeps each fact once.
//!
//! Its containers depend only on the standard library and their own
//! derives. The optional `entropy` feature adds the shared ChaCha20
//! stream. In the browser it also depends on `web-time`, so that the
//! clocks code reads there are plain data like the standard ones.

// The derives name this crate by its own name, as they do everywhere.
extern crate self as fictionet_buf;

mod arena;
#[cfg(feature = "entropy")]
mod entropy;
mod fork;
mod plain;
mod store;

pub use arena::{Arena, Id};
#[cfg(feature = "entropy")]
pub use entropy::{Label, Stream};
pub use fictionet_derive::Fork;
pub use fork::Fork;
#[doc(hidden)]
pub use fork::share as __fork_share;
#[cfg(all(verus_keep_ghost, verus_arena))]
pub use store::indexed_specs;
pub use store::{
    FIXED_PLACES, Fifo, IndexedArena, IndexedTable, Keys, PairedArena, Places, Seq, Table,
};
