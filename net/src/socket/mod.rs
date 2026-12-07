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

use crate::iface::{SocketHandle, SocketSet};

#[cfg(feature = "async")]
pub use waker::WakerRegistration;

/// A socket of any kind held in a [`crate::iface::SocketSet`].
#[derive(Debug)]
#[expect(
    clippy::large_enum_variant,
    reason = "smoltcp's `Socket` holds its sockets in place; the set's rows are read on every frame"
)]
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

/// A socket of a set, to read, as `SocketSet::iter` gives it: a TCP
/// socket is a connection of the set's TCP host, read through its views
/// ([`tcp::View`]); the others are reached by reference.
#[derive(Debug)]
pub enum SocketRef<'s, 'a> {
    /// A TCP socket.
    Tcp(tcp::View<'s, 'a>),
    /// A UDP socket.
    Udp(&'s udp::Socket<'a>),
    /// A `DHCPv4` client socket.
    #[cfg(feature = "socket-dhcpv4")]
    Dhcpv4(&'s dhcpv4::Socket<'a>),
    /// A DNS client socket.
    #[cfg(feature = "socket-dns")]
    Dns(&'s dns::Socket<'a>),
}

/// A kind of socket a set holds.
///
/// What `SocketSet::get` and `get_mut` give for it: a UDP, `DHCPv4` or DNS
/// socket is reached by reference; a TCP socket is a connection of the
/// set's TCP host, read through a [`tcp::View`] and changed through the
/// set's [`tcp::Member`].
pub trait AnySocket<'a>: Sized {
    /// What `SocketSet::get` gives.
    type Ref<'s>
    where
        'a: 's;
    /// What `SocketSet::get_mut` gives.
    type Mut<'s>
    where
        'a: 's;
    /// The socket as one of any kind.
    fn upcast(self) -> Socket<'a>;
    /// The socket of this kind at `handle` in `set`.
    ///
    /// # Panics
    ///
    /// When `handle` names no socket, or one of another kind.
    fn get<'s>(set: &'s SocketSet<'a>, handle: SocketHandle) -> Self::Ref<'s>;
    /// The same, to change.
    ///
    /// # Panics
    ///
    /// When `handle` names no socket, or one of another kind.
    fn get_mut<'s>(set: &'s mut SocketSet<'a>, handle: SocketHandle) -> Self::Mut<'s>;
}

impl<'a> AnySocket<'a> for tcp::Socket<'a> {
    type Ref<'s>
        = tcp::View<'s, 'a>
    where
        'a: 's;
    type Mut<'s>
        = &'s mut tcp::Member<'a>
    where
        'a: 's;
    #[inline]
    fn upcast(self) -> Socket<'a> {
        Socket::Tcp(self)
    }
    #[inline]
    fn get<'s>(set: &'s SocketSet<'a>, handle: SocketHandle) -> tcp::View<'s, 'a> {
        tcp::View::of(&set.tcp_member().host, handle.0)
    }
    #[inline]
    fn get_mut<'s>(set: &'s mut SocketSet<'a>, handle: SocketHandle) -> &'s mut tcp::Member<'a> {
        set.tcp_member_at(handle)
    }
}

/// `AnySocket` for a kind reached by reference.
macro_rules! by_reference {
    ($($(#[$m:meta])* $kind:ident),*) => {$(
        $(#[$m])*
        impl<'a> AnySocket<'a> for $kind::Socket<'a> {
            type Ref<'s>
                = &'s $kind::Socket<'a>
            where
                'a: 's;
            type Mut<'s>
                = &'s mut $kind::Socket<'a>
            where
                'a: 's;
            #[inline]
            fn upcast(self) -> Socket<'a> {
                Socket::from(self)
            }
            #[inline]
            fn get<'s>(set: &'s SocketSet<'a>, handle: SocketHandle) -> &'s $kind::Socket<'a> {
                match Socket::kind_ref(set.socket(handle)) {
                    Some(s) => s,
                    None => panic!("handle refers to a socket of a wrong type"),
                }
            }
            #[inline]
            fn get_mut<'s>(
                set: &'s mut SocketSet<'a>,
                handle: SocketHandle,
            ) -> &'s mut $kind::Socket<'a> {
                match Socket::kind_mut(set.socket_mut(handle)) {
                    Some(s) => s,
                    None => panic!("handle refers to a socket of a wrong type"),
                }
            }
        }
    )*};
}

/// A socket of one kind, out of a socket of any kind.
trait Kind<'a>: Sized {
    fn from_any<'c>(socket: &'c Socket<'a>) -> Option<&'c Self>;
    fn from_any_mut<'c>(socket: &'c mut Socket<'a>) -> Option<&'c mut Self>;
    fn into_any(self) -> Socket<'a>;
}

impl<'a> Socket<'a> {
    fn kind_ref<'c, K: Kind<'a>>(socket: &'c Self) -> Option<&'c K> {
        K::from_any(socket)
    }
    fn kind_mut<'c, K: Kind<'a>>(socket: &'c mut Self) -> Option<&'c mut K> {
        K::from_any_mut(socket)
    }
    fn from<K: Kind<'a>>(socket: K) -> Self {
        socket.into_any()
    }
}

/// `Kind` for the variant `$variant` holding `$kind::Socket`.
macro_rules! kind {
    ($($(#[$m:meta])* $kind:ident => $variant:ident),*) => {$(
        $(#[$m])*
        impl<'a> Kind<'a> for $kind::Socket<'a> {
            #[inline]
            fn from_any<'c>(socket: &'c Socket<'a>) -> Option<&'c Self> {
                if let Socket::$variant(s) = socket { Some(s) } else { None }
            }
            #[inline]
            fn from_any_mut<'c>(socket: &'c mut Socket<'a>) -> Option<&'c mut Self> {
                if let Socket::$variant(s) = socket { Some(s) } else { None }
            }
            #[inline]
            fn into_any(self) -> Socket<'a> {
                Socket::$variant(self)
            }
        }
    )*};
}

kind!(
    udp => Udp,
    #[cfg(feature = "socket-dhcpv4")]
    dhcpv4 => Dhcpv4,
    #[cfg(feature = "socket-dns")]
    dns => Dns
);

by_reference!(
    udp,
    #[cfg(feature = "socket-dhcpv4")]
    dhcpv4,
    #[cfg(feature = "socket-dns")]
    dns
);
