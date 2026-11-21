//! Sockets: TCP and UDP, each on buffers the caller hands in.

pub mod tcp;
pub mod udp;

/// A socket of any kind, as a [`crate::iface::SocketSet`] holds it.
#[derive(Debug)]
#[allow(
    clippy::large_enum_variant,
    reason = "sockets are held by value, as smoltcp holds them; each is made once, at setup"
)]
pub enum Socket<'a> {
    /// A TCP socket.
    Tcp(tcp::Socket<'a>),
    /// A UDP socket.
    Udp(udp::Socket<'a>),
}

impl<'a> Socket<'a> {
    /// Joins the socket to its set's stack, as the set's `handle`.
    pub(crate) fn attach(
        &mut self,
        link: crate::iface::Link<'a>,
        handle: crate::iface::SocketHandle,
    ) {
        match self {
            Self::Tcp(s) => s.attach(link, handle),
            Self::Udp(s) => s.attach(link, handle),
        }
    }

    /// Ends what the socket has open on the stack and leaves it.
    pub(crate) fn detach(&mut self) {
        match self {
            Self::Tcp(s) => s.detach(),
            Self::Udp(s) => s.detach(),
        }
    }

    /// Carries out the calls that waited for the stack. Whether some still
    /// wait.
    pub(crate) fn start(&mut self, net: &mut crate::stack::Net<'a>) -> bool {
        match self {
            Self::Tcp(s) => s.start(net),
            Self::Udp(s) => s.start(net),
        }
    }
}

/// A socket type a [`Socket`] can be made from and read back as.
pub trait AnySocket<'a> {
    /// The socket as a [`Socket`].
    fn upcast(self) -> Socket<'a>;
    /// The socket, if `socket` is one of this type.
    fn downcast<'c>(socket: &'c Socket<'a>) -> Option<&'c Self>
    where
        Self: Sized;
    /// The socket, if `socket` is one of this type.
    fn downcast_mut<'c>(socket: &'c mut Socket<'a>) -> Option<&'c mut Self>
    where
        Self: Sized;
}

impl<'a> AnySocket<'a> for tcp::Socket<'a> {
    fn upcast(self) -> Socket<'a> {
        Socket::Tcp(self)
    }
    fn downcast<'c>(socket: &'c Socket<'a>) -> Option<&'c Self> {
        match socket {
            Socket::Tcp(s) => Some(s),
            Socket::Udp(_) => None,
        }
    }
    fn downcast_mut<'c>(socket: &'c mut Socket<'a>) -> Option<&'c mut Self> {
        match socket {
            Socket::Tcp(s) => Some(s),
            Socket::Udp(_) => None,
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
            Socket::Tcp(_) => None,
        }
    }
    fn downcast_mut<'c>(socket: &'c mut Socket<'a>) -> Option<&'c mut Self> {
        match socket {
            Socket::Udp(s) => Some(s),
            Socket::Tcp(_) => None,
        }
    }
}
