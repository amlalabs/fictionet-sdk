#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene, allocator_api))]
//! The stores a Fictionet world keeps its state in.
//!
//! An [`Arena`] keeps values that one part of a world names by [`Id`]
//! from another. A clone of a store is a copy for a fork of its world.
//! [`Seq`], [`Fifo`] and [`Table`] are the containers a world keeps its
//! state in: the standard ones in a normal build, and small arrays under
//! Kani, so a proof checks the world's logic and not the standard library.
//! [`IndexedArena`] and [`IndexedTable`] also find values by the [`Keys`]
//! the values name, with the same switch, so a world keeps each fact once.
//!
//! Its containers depend only on the standard library. The optional
//! `entropy` feature adds the shared ChaCha20 stream.

mod arena;
#[cfg(feature = "entropy")]
mod entropy;
mod store;

pub use arena::{Arena, Id};
#[cfg(feature = "entropy")]
pub use entropy::{Label, Stream};
#[cfg(all(verus_keep_ghost, verus_arena))]
pub use store::indexed_specs;
pub use store::{
    FIXED_PLACES, Fifo, IndexedArena, IndexedTable, Keys, PairedArena, Places, Seq, Table,
};
