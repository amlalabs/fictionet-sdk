//! UDP sockets and datagram encoding. Each bound socket runs as its own proc.

mod facade;
mod proc;
mod queue;
mod wire;

pub use facade::{Endpoint, Prepared, Socket, endpoint, prepare_endpoint};
pub use proc::SocketProc;
pub use proc::{Parts, open};
#[cfg(feature = "explore")]
pub use proc::{SocketMutation, exploration};
pub use queue::Dropped;
pub use wire::{Datagram, Error, encode, encoded_len};

/// Choices for a machine's UDP that a world passes in with
/// [`Endpoint::settings`]. The default is what the standards say.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Settings {
    /// What a datagram to destination port 0 gets.
    pub port_zero: PortZero,
}

/// What a datagram to destination port 0 gets: [`Settings::port_zero`]. No
/// socket is ever bound there, since [`Endpoint::bind`] takes 0 to mean a
/// free port, so the choice is between the answer any other port with no
/// socket gets and none.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum PortZero {
    /// ICMP port unreachable, as for any other port with no socket
    /// (RFC 1122 section 4.1.3.1). The default.
    #[default]
    Unreachable,
    /// Nothing. The datagram is dropped.
    Silent,
}
