//! What can be wrong with a socket set's memory.

use fictionet_stack::sockets::LayoutError;

/// Why a socket set was not made.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum InitError {
    /// The configuration has no layout.
    Layout(LayoutError),
    /// A request for memory was refused.
    Allocation,
    /// A layer refused its arenas.
    Refused,
}
