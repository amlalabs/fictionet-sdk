//! TCP and UDP sockets.

pub mod byte_stream;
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
}

/// A kind of socket a set holds.
///
/// What `SocketSet::get` and `get_mut` give for it: a UDP socket is reached
/// by reference; a TCP socket is a connection of the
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

impl<'a> AnySocket<'a> for udp::Socket<'a> {
    type Ref<'s>
        = &'s Self
    where
        'a: 's;
    type Mut<'s>
        = &'s mut Self
    where
        'a: 's;

    #[inline]
    fn upcast(self) -> Socket<'a> {
        Socket::Udp(self)
    }

    #[inline]
    fn get<'s>(set: &'s SocketSet<'a>, handle: SocketHandle) -> &'s Self {
        let Socket::Udp(socket) = set.socket(handle) else {
            panic!("handle refers to a socket of a wrong type");
        };
        socket
    }

    #[inline]
    fn get_mut<'s>(set: &'s mut SocketSet<'a>, handle: SocketHandle) -> &'s mut Self {
        let Socket::Udp(socket) = set.socket_mut(handle) else {
            panic!("handle refers to a socket of a wrong type");
        };
        socket
    }
}
