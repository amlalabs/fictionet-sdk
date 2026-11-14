#![cfg_attr(verus_keep_ghost, feature(proc_macro_hygiene))]
//! The Fictionet world core, and the plain data every proc of a world
//! uses.
//!
//! - [`world`]: a [`World`](world::World) holds its state and its procs,
//!   each a [`Step`](world::Step) that waits by telling its
//!   [`Env`](world::Env) what it waits for, with the budget tree, the
//!   links and the loops that run it.
//! - [`blocks`]: [`Blocks`](blocks::Blocks), the allocator a proc owns.
//!   It is the one thing in a proc that allocates, and the one caller of
//!   the core for the proc's memory.
//! - [`Packet`]: one IP packet as plain bytes.
//! - [`time`]: a world's clock readings.
//!
//! Nothing here names a layer, a protocol or a network. Those are built
//! on this crate, as state machines a proc owns.

#![warn(missing_docs)]
#![deny(unsafe_code, unsafe_op_in_unsafe_fn)]

// `steps!` writes code that names `::fictionet_world::world`.
extern crate self as fictionet_world;

mod attach;
pub mod blocks;
mod observe;
mod packet;
pub mod sync;
#[allow(unsafe_code, reason = "operating system entropy")]
mod sys;
pub mod time;
pub mod world;

pub use attach::AttachError;
pub use observe::{Discard, Observe};
pub use packet::{Checksums, PACKET_COST, Packet, cost};
pub use sys::random_bytes;
