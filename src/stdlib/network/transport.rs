//! Connection opening metadata, transport lifetime control and the passive TCP observer port.

use core::any::Any;
use fictionet::stdlib::layer::{Direction, Mux, ObservedStream, Top};
use fictionet::stdlib::network::packet::Scope;
use fictionet::stdlib::network::tcp::Handshake;
use fictionet::time::Duration;
use std::net::SocketAddr;
use std::task::Poll;

/// One child byte stream for each passively observed TCP connection.
pub type TcpObserver = Mux<ObservedStream, Top, ObservedConnection>;

/// Control of a connection independently of its application child.
///
/// A replacement transport implements this boundary for world admission and
/// service limits. Closing an application must not release held items while
/// its transport still waits for the peer to finish closing. Retirement
/// releases them. Reset wakes watches; transport cleanup releases any
/// items still held by the reset connection.
pub trait Retirement: Send + Sync {
    /// Ready once the transport has retired or reset this connection.
    fn poll_gone(&self, cx: &mut Context<'_>) -> Poll<()>;

    /// Reset this connection, including while its transport is closing.
    fn reset(&self);

    /// Keep an item until transport retirement; release it immediately if
    /// retirement already happened. Each call retains one more item.
    fn hold_until_gone(&self, item: Box<dyn Any + Send>);

    /// Set the interval for transport keepalives, or disable them.
    fn set_keep_alive(&self, interval: Option<Duration>);
}

/// What a TCP connection is, given when its child opens.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TcpOpening {
    /// This side's address and port.
    pub local: SocketAddr,
    /// The peer's address and port.
    pub remote: SocketAddr,
    /// How it was opened.
    pub origin: TcpOrigin,
}

/// How a TCP connection was opened.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum TcpOrigin {
    /// The listener on the local port accepted it, after this handshake.
    Accepted(Handshake),
}

impl fictionet_buf::Audit for TcpOpening {
    fn audit(&self, _: &mut fictionet_buf::Held) {}
}

/// What an observed TCP connection is, given when its child opens.
///
/// A connection is one generation of one pair of endpoints in one scope, so
/// the same tuple inside a tunnel and outside it, or before and after a new
/// SYN, are different connections.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct ObservedConnection {
    /// The network the connection belongs to.
    pub scope: Scope,
    /// The sender of the first packet the observer saw of it.
    /// [`Direction::Forward`] runs from here to `second`.
    pub first: SocketAddr,
    /// The other endpoint.
    pub second: SocketAddr,
    /// Which connection on this scope and pair of endpoints it is, counting
    /// from zero in the order the observer saw them start.
    pub generation: u64,
    /// The direction its SYN went, when the observer saw it: that side
    /// opened the connection. `None` when the capture started later.
    pub opened: Option<Direction>,
}

impl ObservedConnection {
    /// The endpoints in a fixed order, the lower first, with the scope and
    /// generation: the same for both directions. The order says nothing
    /// about which side is client or server.
    pub fn key(&self) -> (Scope, SocketAddr, SocketAddr, u64) {
        let (a, b) = if self.first <= self.second {
            (self.first, self.second)
        } else {
            (self.second, self.first)
        };
        (self.scope, a, b, self.generation)
    }
}

