//! TCP, UDP, `DHCPv4`, and DNS sockets, as smoltcp's `socket` module has them.

pub mod byte_stream;
#[cfg(feature = "socket-dhcpv4")]
pub mod dhcpv4;
#[cfg(feature = "socket-dhcpv4")]
pub mod dhcpv4_server;
#[cfg(feature = "socket-dns")]
pub mod dns;
#[cfg(feature = "socket-dns")]
pub mod dns_server;
pub mod tcp;
pub mod udp;
#[cfg(feature = "async")]
mod waker;

#[cfg(feature = "async")]
pub use waker::WakerRegistration;

/// A socket of any kind held in a [`crate::iface::SocketSet`].
#[derive(Debug)]
#[expect(
    clippy::large_enum_variant,
    reason = "smoltcp's `Socket` holds its sockets in place; the set's rows are read on every frame"
)]
#[repr(u8)]
pub enum Socket<'a> {
    /// A TCP socket.
    Tcp(tcp::Socket<'a>),
    /// A UDP socket.
    Udp(udp::Socket<'a>),
    /// A `DHCPv4` client socket.
    #[cfg(feature = "socket-dhcpv4")]
    Dhcpv4(dhcpv4::Socket<'a>),
    /// A DNS client socket.
    #[cfg(feature = "socket-dns")]
    Dns(dns::Socket<'a>),
}

/// A kind of socket a set holds.
pub trait AnySocket<'a>: Sized {
    /// The socket as one of any kind.
    fn upcast(self) -> Socket<'a>;
    /// The socket of this kind `socket` is, if it is one.
    fn downcast<'c>(socket: &'c Socket<'a>) -> Option<&'c Self>;
    /// The same, to change.
    fn downcast_mut<'c>(socket: &'c mut Socket<'a>) -> Option<&'c mut Self>;
}

impl<'a> AnySocket<'a> for tcp::Socket<'a> {
    #[inline]
    fn upcast(self) -> Socket<'a> {
        Socket::Tcp(self)
    }
    #[inline]
    fn downcast<'c>(socket: &'c Socket<'a>) -> Option<&'c Self> {
        if let Socket::Tcp(s) = socket {
            Some(s)
        } else {
            None
        }
    }
    #[inline]
    fn downcast_mut<'c>(socket: &'c mut Socket<'a>) -> Option<&'c mut Self> {
        if let Socket::Tcp(s) = socket {
            Some(s)
        } else {
            None
        }
    }
}

impl<'a> AnySocket<'a> for udp::Socket<'a> {
    #[inline]
    fn upcast(self) -> Socket<'a> {
        Socket::Udp(self)
    }
    #[inline]
    fn downcast<'c>(socket: &'c Socket<'a>) -> Option<&'c Self> {
        if let Socket::Udp(s) = socket {
            Some(s)
        } else {
            None
        }
    }
    #[inline]
    fn downcast_mut<'c>(socket: &'c mut Socket<'a>) -> Option<&'c mut Self> {
        if let Socket::Udp(s) = socket {
            Some(s)
        } else {
            None
        }
    }
}

#[cfg(feature = "socket-dhcpv4")]
impl<'a> AnySocket<'a> for dhcpv4::Socket<'a> {
    #[inline]
    fn upcast(self) -> Socket<'a> {
        Socket::Dhcpv4(self)
    }
    #[inline]
    fn downcast<'c>(socket: &'c Socket<'a>) -> Option<&'c Self> {
        if let Socket::Dhcpv4(s) = socket {
            Some(s)
        } else {
            None
        }
    }
    #[inline]
    fn downcast_mut<'c>(socket: &'c mut Socket<'a>) -> Option<&'c mut Self> {
        if let Socket::Dhcpv4(s) = socket {
            Some(s)
        } else {
            None
        }
    }
}

#[cfg(feature = "socket-dns")]
impl<'a> AnySocket<'a> for dns::Socket<'a> {
    #[inline]
    fn upcast(self) -> Socket<'a> {
        Socket::Dns(self)
    }
    #[inline]
    fn downcast<'c>(socket: &'c Socket<'a>) -> Option<&'c Self> {
        if let Socket::Dns(s) = socket {
            Some(s)
        } else {
            None
        }
    }
    #[inline]
    fn downcast_mut<'c>(socket: &'c mut Socket<'a>) -> Option<&'c mut Self> {
        if let Socket::Dns(s) = socket {
            Some(s)
        } else {
            None
        }
    }
}
