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

/// A handle of any kind: what `Net::close` takes.
pub trait Socket: private::Sealed {}

/// A TCP socket of either kind, [`TcpStream`] or [`TcpListener`]: what
/// `Net::abort` takes.
pub trait TcpSocket: Socket + private::Reset {}

/// A UDP socket of either kind, [`UdpSocket`] or [`BootstrapSocket`]: what
/// `Net::udp` takes.
pub trait BoundUdp: Socket + private::Udp {}

/// A TCP socket listening on a port: [`Net::accept`](super::Net::accept)
/// gives each connection it takes. It holds one TCP row while it listens.
///
/// A handle is a place in its own network's table: using it on another
/// network is the program's mistake, and nothing checks for it.
///
/// A handle names a socket the network owns. It carries no lifetime, and
/// dropping it does not close the socket: give it to `net.close(..)`.
///
/// A `clone` names the same socket. It is there so that each copy of a
/// network has its own handle. Two clones of one listener used on the same
/// network can both accept the same connection.
#[must_use = "a socket stays open until net.close(it)"]
#[derive(Clone, Debug)]
pub struct TcpListener {
    /// Its row, where it listens, and the settings each row takes.
    pub(super) listening: Listening,
}

/// A TCP connection, made by `Net::connect` or `Net::accept`: its calls
/// are on [`Net::tcp`](super::Net::tcp). It holds one TCP row.
///
/// A handle is a place in its own network's table: using it on another
/// network is the program's mistake, and nothing checks for it.
///
/// Dropping it does not close the connection: give it to
/// `net.close(..)` or `net.abort(..)`.
#[must_use = "a socket stays open until net.close(it)"]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct TcpStream {
    pub(super) h: TcpHandle,
}

/// A UDP socket bound to a port: its calls are on
/// [`Net::udp`](super::Net::udp). It holds one UDP row.
///
/// A handle is a place in its own network's table: using it on another
/// network is the program's mistake, and nothing checks for it.
///
/// Dropping it does not close the socket: give it to `net.close(..)`.
#[must_use = "a socket stays open until net.close(it)"]
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct UdpSocket {
    pub(super) h: UdpHandle,
}

/// A UDP socket acquiring an IPv4 address.
///
/// It may send from 0.0.0.0 to the limited broadcast address, and receive
/// replies to an address the interface does not hold yet. Made by
/// `Net::start_bootstrap`, turned back into a [`UdpSocket`] by
/// `Net::end_bootstrap`.
///
/// A handle is a place in its own network's table: using it on another
/// network is the program's mistake, and nothing checks for it.
///
/// Dropping it does not close the socket: give it to `net.close(..)`.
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
