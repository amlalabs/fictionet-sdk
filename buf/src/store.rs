//! The containers a world keeps its state in: a sequence ([`Seq`]), a
//! queue ([`Fifo`]) and a table by key ([`Table`]), each with a short list
//! of calls.
//!
//! In a normal build each is a thin wrapper around `Vec`, `VecDeque` or
//! `BTreeMap`. Under Kani each is an array of places with a length, and
//! every call is a plain scan of the array. A proof over code that keeps
//! its state in these then checks the code's own logic over a container
//! that answers as the standard one does, without also proving the
//! standard one, which is where a proof over `Vec` spends its time and
//! memory. The array form panics when it is full, so a proof covers up to
//! its number of places of each thing and fails loudly past that, rather
//! than passing by never getting there.
//!
//! How many places is the container's last type parameter, its proof
//! size, chosen where the container is declared: [`FIXED_PLACES`] unless
//! the declaration says otherwise. A normal build ignores it. Code that
//! holds few of a thing in its proofs declares a small size there, so a
//! proof does not pay for places it never fills.
//!
//! The switch between the two forms is in this module and nowhere else:
//! code that uses the containers is the same text in both builds. Both
//! forms are built for the tests, and a test in each pair checks, at two
//! sizes, that every sequence of a bounded number of calls gives the same
//! answers from the two.
//!
//! Two more, [`IndexedArena`] and [`IndexedTable`], also find values by
//! keys the values name ([`Keys`]), with the same switch: in a normal
//! build each keeps a tree of key and id beside its values, and under Kani
//! it keeps the values alone and scans them, with no standard container
//! in it. Their comparison test runs the two forms side by side.
//!
//! What only the standard form has is room: [`Seq::capacity`] is the
//! `Vec`'s, and a fork keeps it. Claims about when storage grows are about
//! the standard form, and are checked on it, not under Kani.

#[cfg(all(verus_keep_ghost, any(verus_store, verus_arena)))]
use vstd::prelude::*;

#[cfg(not(kani))]
pub use grown::indexed::Changing;
#[cfg(not(kani))]
pub use grown::{Fifo, IndexedArena, IndexedTable, Seq, Table};

#[cfg(kani)]
pub use fixed::indexed::Changing;
#[cfg(kani)]
pub use fixed::{Fifo, IndexedArena, IndexedTable, Seq, Table};

pub use indexed::{Keys, Places};

/// How many items a container holds under Kani when its declaration names
/// no other proof size. The arena's harnesses need five slots, so this is
/// five.
#[cfg_attr(
    all(verus_keep_ghost, any(verus_store, verus_arena)),
    vstd::prelude::verus_verify
)]
pub const FIXED_PLACES: usize = 5;

#[cfg(not(kani))]
mod grown;

#[cfg(any(kani, test, all(verus_keep_ghost, verus_fixed)))]
mod fixed;

mod indexed;

#[cfg(test)]
mod tests;
