//! The handles a program holds: each names one socket the network owns.

use fictionet_stack::sockets::{
    InvalidHandle, Listening, SocketSet, TcpHandle, TcpMemory, UdpHandle, UdpMemory,
};

use self::private::Here;
use crate::socket::tcp::State;

pub(super) mod private {
    use fictionet_stack::sockets::{InvalidHandle, SocketSet, TcpMemory, UdpHandle, UdpMemory};

    /// What each call below takes, and only this crate makes: a program's
    /// function over [`BoundUdp`](super::BoundUdp) sees the calls, and
    /// without one cannot make them.
    #[derive(Clone, Copy)]
    pub struct Here(pub(in crate::net) ());

    /// What `Net::close` does with each handle: only this crate's handles
    /// have it.
    pub trait Sealed {
        /// Gives the socket up in `set`.
        fn give_up<TM: TcpMemory, UM: UdpMemory>(
            &self,
            _: Here,
            set: &mut SocketSet<TM, UM>,
        ) -> Result<(), InvalidHandle>;
    }

    /// What `Net::abort` does with each TCP handle.
    pub trait Reset {
        /// Resets the socket in `set`.
        fn reset<TM: TcpMemory, UM: UdpMemory>(
            &self,
            _: Here,
            set: &mut SocketSet<TM, UM>,
        ) -> Result<(), InvalidHandle>;
    }

    /// The UDP handle of a UDP socket of either kind.
    pub trait Udp {
        /// Its handle in the set.
        fn handle(&self, _: Here) -> UdpHandle;
    }
}

/// Any handle: what [`Net::close`](super::Net::close) takes.
pub trait Socket: private::Sealed {}

/// A handle of a TCP socket, [`TcpStream`] or [`TcpListener`]: what
/// [`Net::abort`](super::Net::abort) takes.
pub trait TcpSocket: Socket + private::Reset {}

/// A handle of a UDP socket, [`UdpSocket`] or [`BootstrapSocket`]: what
/// [`Net::udp`](super::Net::udp) and [`Net::udp_mut`](super::Net::udp_mut) take.
pub trait BoundUdp: Socket + private::Udp {}

/// An open port. [`Net::accept`](super::Net::accept) takes the connections that
/// clients make to it.
///
/// You get one from [`Net::listen`](super::Net::listen).
/// [The TCP guide](crate::guide::tcp#a-server-for-many-clients) has a whole
/// server.
///
/// # A handle is only a name
///
/// The network owns the socket. Dropping the handle does not close it:
/// [`Net::close`](super::Net::close) does. Use a handle only with its own
/// network, or with a copy of it. In another network it names whatever socket has
/// the same place there, and nothing checks for that.
///
/// A clone names the same socket. It is there so that each
/// [copy of a network](crate::guide::copies) can have its own handle.
#[must_use = "a socket stays open until net.close(it)"]
#[derive(Clone, Debug)]
pub struct TcpListener {
    /// Its row, where it listens, and the settings each row takes.
    pub(super) listening: Listening,
}

/// A TCP connection. Name it in [`Net::tcp_mut`](super::Net::tcp_mut) to send and
/// receive.
///
/// You get one from [`Net::connect`](super::Net::connect) or
/// [`Net::accept`](super::Net::accept).
///
/// It is only a name: dropping it does not close the connection, and it is for
/// its own network. See [`TcpListener`](TcpListener#a-handle-is-only-a-name).
#[must_use = "a socket stays open until net.close(it)"]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TcpStream {
    pub(super) h: TcpHandle,
}

/// A UDP socket. Name it in [`Net::udp_mut`](super::Net::udp_mut) to send and
/// receive.
///
/// You get one from [`Net::bind_udp`](super::Net::bind_udp).
///
/// It is only a name: dropping it does not close the socket, and it is for its
/// own network. See [`TcpListener`](TcpListener#a-handle-is-only-a-name).
#[must_use = "a socket stays open until net.close(it)"]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UdpSocket {
    pub(super) h: UdpHandle,
}

/// A UDP socket that asks for the network's own IPv4 address, as a DHCP client
/// does.
///
/// It can send while the network has no address, to every machine on the cable
/// ([`Net::send_broadcast`](super::Net::send_broadcast)), and receive answers to
/// an address that the network does not have yet.
///
/// You get one from [`Net::start_bootstrap`](super::Net::start_bootstrap), and
/// [`Net::end_bootstrap`](super::Net::end_bootstrap) turns it back into a
/// [`UdpSocket`].
///
/// It is only a name: dropping it does not close the socket, and it is for its
/// own network. See [`TcpListener`](TcpListener#a-handle-is-only-a-name).
#[must_use = "a socket stays open until net.close(it)"]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct BootstrapSocket {
    pub(super) h: UdpHandle,
}

impl private::Sealed for TcpListener {
    fn give_up<TM: TcpMemory, UM: UdpMemory>(
        &self,
        _: Here,
        set: &mut SocketSet<TM, UM>,
    ) -> Result<(), InvalidHandle> {
        match self.listening.row {
            // A connection it was taking (in SYN-RECEIVED) closes as a
            // stream does; a row only listening goes at once.
            Some(h) if set.tcp().status(h)?.state == State::SynReceived => set.release_tcp(h),
            Some(h) => set.remove_tcp(h),
            None => Ok(()),
        }
    }
}

impl private::Reset for TcpListener {
    fn reset<TM: TcpMemory, UM: UdpMemory>(
        &self,
        _: Here,
        set: &mut SocketSet<TM, UM>,
    ) -> Result<(), InvalidHandle> {
        match self.listening.row {
            // A connection it was taking (in SYN-RECEIVED) is reset.
            Some(h) => set.remove_tcp(h),
            None => Ok(()),
        }
    }
}

impl private::Reset for TcpStream {
    fn reset<TM: TcpMemory, UM: UdpMemory>(
        &self,
        _: Here,
        set: &mut SocketSet<TM, UM>,
    ) -> Result<(), InvalidHandle> {
        set.remove_tcp(self.h)
    }
}

impl private::Sealed for TcpStream {
    fn give_up<TM: TcpMemory, UM: UdpMemory>(
        &self,
        _: Here,
        set: &mut SocketSet<TM, UM>,
    ) -> Result<(), InvalidHandle> {
        set.release_tcp(self.h)
    }
}

impl private::Sealed for UdpSocket {
    fn give_up<TM: TcpMemory, UM: UdpMemory>(
        &self,
        _: Here,
        set: &mut SocketSet<TM, UM>,
    ) -> Result<(), InvalidHandle> {
        set.remove_udp(self.h)
    }
}

impl private::Sealed for BootstrapSocket {
    fn give_up<TM: TcpMemory, UM: UdpMemory>(
        &self,
        _: Here,
        set: &mut SocketSet<TM, UM>,
    ) -> Result<(), InvalidHandle> {
        // Removal ends the permission with the binding.
        set.remove_udp(self.h)
    }
}

impl private::Udp for UdpSocket {
    fn handle(&self, _: Here) -> UdpHandle {
        self.h
    }
}

impl private::Udp for BootstrapSocket {
    fn handle(&self, _: Here) -> UdpHandle {
        self.h
    }
}

impl Socket for TcpListener {}
impl Socket for TcpStream {}
impl Socket for UdpSocket {}
impl Socket for BootstrapSocket {}
impl TcpSocket for TcpListener {}
impl TcpSocket for TcpStream {}
impl BoundUdp for UdpSocket {}
impl BoundUdp for BootstrapSocket {}
