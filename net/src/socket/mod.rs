//! TCP and UDP sockets, as smoltcp's `socket` module has them.

pub mod tcp;
pub mod udp;

use crate::iface::{SocketHandle, SocketSet};

/// A socket of either kind, as a socket set gives one back.
#[derive(Debug)]
pub enum Socket<'a> {
    /// A TCP socket.
    Tcp(Box<tcp::Socket<'a>>),
    /// A UDP socket.
    Udp(Box<udp::Socket<'a>>),
}

impl core::fmt::Debug for udp::Socket<'_> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.debug_struct("Socket")
            .field("endpoint", &self.endpoint())
            .finish_non_exhaustive()
    }
}

/// A kind of socket a set holds.
pub trait AnySocket<'a>: Sized {
    /// Adds the socket to `set`.
    fn add_to(self, set: &mut SocketSet<'a>) -> SocketHandle;
    /// The socket of this kind at `handle` in `set`.
    fn downcast<'s>(set: &'s SocketSet<'a>, handle: SocketHandle) -> Option<&'s Self>;
    /// The same, to change.
    fn downcast_mut<'s>(set: &'s mut SocketSet<'a>, handle: SocketHandle) -> Option<&'s mut Self>;
}

impl<'a> AnySocket<'a> for tcp::Socket<'a> {
    fn add_to(self, set: &mut SocketSet<'a>) -> SocketHandle {
        set.add_tcp(self)
    }
    fn downcast<'s>(set: &'s SocketSet<'a>, handle: SocketHandle) -> Option<&'s Self> {
        set.tcp(handle)
    }
    fn downcast_mut<'s>(set: &'s mut SocketSet<'a>, handle: SocketHandle) -> Option<&'s mut Self> {
        set.tcp_mut(handle)
    }
}

impl<'a> AnySocket<'a> for udp::Socket<'a> {
    fn add_to(self, set: &mut SocketSet<'a>) -> SocketHandle {
        set.add_udp(self)
    }
    fn downcast<'s>(set: &'s SocketSet<'a>, handle: SocketHandle) -> Option<&'s Self> {
        set.udp(handle)
    }
    fn downcast_mut<'s>(set: &'s mut SocketSet<'a>, handle: SocketHandle) -> Option<&'s mut Self> {
        set.udp_mut(handle)
    }
}
