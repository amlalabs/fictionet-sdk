//! Explicit TCP context and socket scheduling.

mod context;
mod socket_set;
pub use context::{Config, Context, InitialSeq};
pub use socket_set::{SocketHandle, SocketSet};
