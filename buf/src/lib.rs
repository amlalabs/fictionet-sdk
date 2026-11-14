#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene, allocator_api))]
//! Bytes on their way through a Fictionet world, and what pays for them.
//!
//! One buffer type carries a packet from the wire to the code that reads
//! it: a [`Chunk`], a view of a backing that pieces share without copying.
//! A [`Budget`] limits the bytes a connection or a sandbox may hold, a
//! [`Charge`] holds part of it, and a chunk carries the charge that pays
//! for its backing. A [`Pool`] keeps backings of one size for reuse, whole,
//! so a steady exchange allocates nothing. [`Audit`] finds what a value
//! holds of each budget, so a test can check that a budget counts exactly
//! what its holders hold.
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
//! derives, so the TCP stack Fictionet vendors can hold chunks too. The
//! optional `entropy` feature adds the shared ChaCha20 stream. In the
//! browser it also depends on `web-time`, so that the clocks code reads
//! there are plain data like the standard ones.
//! Fictionet re-exports it as `fictionet::buf` and at
//! `fictionet::stdlib::layer`.

// The derives name this crate by its own name, as they do everywhere.
extern crate self as fictionet_buf;

mod arena;
mod audit;
mod budget;
mod budgets;
mod chunk;
#[cfg(feature = "explore")]
mod explore;
#[cfg(feature = "entropy")]
mod entropy;
mod fork;
mod kept;
mod plain;
mod pool;
mod retry;
mod store;
mod sync;
mod wake;

pub use arena::{Arena, Id};
pub use audit::{Audit, Held, Unaccounted};
#[cfg(feature = "explore")]
pub use budget::BudgetSnapshot;
/// The changes a budget makes to its counts, for the explorer to step.
#[cfg(feature = "explore")]
pub use budget::changes as budget_changes;
/// The wake protocol over its shared counts, for the explorer to step.
#[cfg(feature = "explore")]
pub use budget::protocol as budget_protocol;
pub use budget::{Budget, Charge, Refusals, Waiter};
pub use budgets::{Budgets, Counting, StillCharged};
pub use chunk::{Chunk, Lease};
#[cfg(feature = "explore")]
pub use explore::{BudgetKey, ChargeKey, ChunkKey, CounterKey, Exploration, PoolKey, StorageKey};
#[cfg(feature = "entropy")]
pub use entropy::{Label, Stream};
pub use fictionet_derive::{Audit, Fork};
pub use fork::Fork;
pub use kept::{Buffer, BufferId, Bytes, Kept};
#[doc(hidden)]
pub use fork::share as __fork_share;
pub use pool::Pool;
#[cfg(all(feature = "explore", not(kani)))]
pub use retry::{Count, Retry};
#[cfg(all(verus_keep_ghost, verus_arena))]
pub use store::indexed_specs;
pub use store::{
    FIXED_PLACES, Fifo, IndexedArena, IndexedTable, Keys, PairedArena, Places, Seq, Table,
};
pub use wake::{ChildWake, MAX_DEPTH, StackWake, TaskHold, TaskWake, Visit, Visits, WakeTarget};

#[cfg(test)]
mod tests;

#[cfg(kani)]
#[path = "../../verification/buf/kani/mod.rs"]
mod proofs;
