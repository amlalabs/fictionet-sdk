//! TCP, UDP, `DHCPv4`, and DNS sockets, as smoltcp's `socket` module has them.

#[cfg(feature = "socket-dhcpv4")]
pub mod dhcpv4;
#[cfg(feature = "socket-dhcpv4")]
pub mod dhcpv4_server;
pub mod dns;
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
    fn upcast(self) -> Socket<'a> {
        Socket::Tcp(self)
    }
    fn downcast<'c>(socket: &'c Socket<'a>) -> Option<&'c Self> {
        match socket {
            Socket::Tcp(s) => Some(s),
            #[cfg(feature = "socket-dhcpv4")]
            Socket::Dhcpv4(_) => None,
            Socket::Udp(_) | Socket::Dns(_) => None,
        }
    }
    fn downcast_mut<'c>(socket: &'c mut Socket<'a>) -> Option<&'c mut Self> {
        match socket {
            Socket::Tcp(s) => Some(s),
            #[cfg(feature = "socket-dhcpv4")]
            Socket::Dhcpv4(_) => None,
            Socket::Udp(_) | Socket::Dns(_) => None,
        }
    }
}

impl<'a> AnySocket<'a> for udp::Socket<'a> {
    fn upcast(self) -> Socket<'a> {
        Socket::Udp(self)
    }
    fn downcast<'c>(socket: &'c Socket<'a>) -> Option<&'c Self> {
        match socket {
            Socket::Udp(s) => Some(s),
            #[cfg(feature = "socket-dhcpv4")]
            Socket::Dhcpv4(_) => None,
            Socket::Tcp(_) | Socket::Dns(_) => None,
        }
    }
    fn downcast_mut<'c>(socket: &'c mut Socket<'a>) -> Option<&'c mut Self> {
        match socket {
            Socket::Udp(s) => Some(s),
            #[cfg(feature = "socket-dhcpv4")]
            Socket::Dhcpv4(_) => None,
            Socket::Tcp(_) | Socket::Dns(_) => None,
        }
    }
}

#[cfg(feature = "socket-dhcpv4")]
impl<'a> AnySocket<'a> for dhcpv4::Socket<'a> {
    fn upcast(self) -> Socket<'a> {
        Socket::Dhcpv4(self)
    }
    fn downcast<'c>(socket: &'c Socket<'a>) -> Option<&'c Self> {
        match socket {
            Socket::Dhcpv4(s) => Some(s),
            Socket::Tcp(_) | Socket::Udp(_) | Socket::Dns(_) => None,
        }
    }
    fn downcast_mut<'c>(socket: &'c mut Socket<'a>) -> Option<&'c mut Self> {
        match socket {
            Socket::Dhcpv4(s) => Some(s),
            Socket::Tcp(_) | Socket::Udp(_) | Socket::Dns(_) => None,
        }
    }
}

impl<'a> AnySocket<'a> for dns::Socket<'a> {
    fn upcast(self) -> Socket<'a> {
        Socket::Dns(self)
    }
    fn downcast<'c>(socket: &'c Socket<'a>) -> Option<&'c Self> {
        match socket {
            Socket::Dns(s) => Some(s),
            #[cfg(feature = "socket-dhcpv4")]
            Socket::Dhcpv4(_) => None,
            Socket::Tcp(_) | Socket::Udp(_) => None,
        }
    }
    fn downcast_mut<'c>(socket: &'c mut Socket<'a>) -> Option<&'c mut Self> {
        match socket {
            Socket::Dns(s) => Some(s),
            #[cfg(feature = "socket-dhcpv4")]
            Socket::Dhcpv4(_) => None,
            Socket::Tcp(_) | Socket::Udp(_) => None,
        }
    }
}
