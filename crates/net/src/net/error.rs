//! The sum of every call's error, and the refusal that gives a socket back.

use fictionet_core::PrefixTooLong;

use crate::error::{
    AcceptError, AddressRefused, BindError, BootstrapError, BootstrapRefusal, BuildError,
    CloseError, ConnectError, GroupError, HardwareAddrRefused, InvalidHandle, LayoutError,
    ListenError, OptionsError, RecvError, RouteTableFull, SendError, UdpOptionsError, UdpRecvError,
    UdpSendError,
};
use crate::memory::Arena;

/// Any refusal of a network's calls, for a function that makes several.
///
/// Each call has an error type of its own ([`error`](crate::error)), and `?`
/// takes it into this one. It prints a short sentence with `{}`.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// Every row able to take a socket holds one.
    Full,
    /// The handle names no live socket of this network: its socket was
    /// closed.
    InvalidHandle,
    /// The socket's state does not take the call: a send on a connection
    /// that sends no more, a receive on one this end closed before its
    /// handshake was done, a shutdown with no connection left (Linux's
    /// `ENOTCONN`).
    InvalidState,
    /// An address or port is unspecified or unreachable: port 0, an
    /// unspecified or broadcast remote.
    Unaddressable,
    /// Nothing to receive now, or no room to send now.
    WouldBlock,
    /// The peer closed its side and every octet was read.
    Finished,
    /// The peer reset the connection and every octet received before was
    /// read (Linux's `ECONNRESET`).
    Reset,
    /// The connection was refused: a reset or a hard ICMP error ended it
    /// before its handshake finished (Linux's `ECONNREFUSED`).
    Refused,
    /// The connection gave up and every octet received before was read: the
    /// user timeout, the retransmission limit or unanswered keep-alives
    /// (Linux's `ETIMEDOUT`).
    TimedOut,
    /// A count past the room reserved or the octets available.
    InvalidCount,
    /// The datagram is longer than the buffer given; it stays in the queue.
    Truncated,
    /// The datagram is longer than the interface sends whole.
    TooLarge,
    /// A setting out of range: a hop limit of zero.
    InvalidOption,
    /// IPv4 bootstrap: another socket holds the port.
    PortShared,
    /// A UDP bind to a port another socket holds for the address (Linux's
    /// `EADDRINUSE`).
    InUse,
    /// A UDP bind to an address the interface does not hold (Linux's
    /// `EADDRNOTAVAIL`).
    NotLocal,
    /// IPv4 bootstrap: the socket is not bound.
    NotBound,
    /// IPv4 bootstrap: the socket is bound to an address or a remote.
    NotAnyIpv4,
    /// IPv4 bootstrap: this network's UDP memory may not acquire an
    /// address; build it [`acquiring`](crate::Builder::acquiring).
    NotAcquiring,
    /// The limits have no layout.
    Layout(LayoutError),
    /// An arena is shorter than the limits need: compare its length with
    /// [`Limits::layout`](crate::Limits::layout).
    TooSmall(Arena),
    /// The allocator refused a request for memory. What it had granted for
    /// the network before has gone back to it.
    Allocation,
    /// A layer refused its arenas.
    ArenasRefused,
    /// The stack refused the device: an IP MTU below 68 octets, or on
    /// Ethernet an all-zero or multicast hardware address.
    Device,
    /// A hardware address of another medium, or on Ethernet all-zero or
    /// multicast.
    HardwareAddress,
    /// An address a host may not hold (RFC 1122 section 3.2.1.3, RFC 4291
    /// sections 2.5 and 2.7), an IPv6 address on a link whose IP MTU is
    /// under 1280 octets (RFC 8200 section 5), or more than four addresses
    /// of one family.
    Address,
    /// The route table is full, or a gateway is loopback, multicast, or
    /// the IPv6 unspecified address.
    RouteTableFull,
    /// The interface is not in the multicast group.
    Group,
    /// A prefix longer than its family's addresses.
    PrefixTooLong,
}

impl core::fmt::Display for Error {
    #[cold]
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        f.write_str(match *self {
            Self::InvalidHandle => return InvalidHandle.fmt(f),
            Self::InvalidState => return RecvError::InvalidState.fmt(f),
            Self::WouldBlock => return RecvError::WouldBlock.fmt(f),
            Self::Finished => return RecvError::Finished.fmt(f),
            Self::Reset => return RecvError::Reset.fmt(f),
            Self::Refused => return RecvError::Refused.fmt(f),
            Self::TimedOut => return RecvError::TimedOut.fmt(f),
            Self::InvalidCount => return RecvError::InvalidCount.fmt(f),
            Self::Truncated => return UdpRecvError::Truncated.fmt(f),
            Self::Unaddressable => return UdpSendError::Unaddressable.fmt(f),
            Self::TooLarge => return UdpSendError::TooLarge.fmt(f),
            Self::InvalidOption => return OptionsError::InvalidOption.fmt(f),
            Self::PortShared => {
                return BootstrapError::Refused(BootstrapRefusal::PortShared).fmt(f);
            }
            Self::NotBound => return BootstrapError::Refused(BootstrapRefusal::NotBound).fmt(f),
            Self::NotAnyIpv4 => {
                return BootstrapError::Refused(BootstrapRefusal::NotAnyIpv4).fmt(f);
            }
            Self::NotAcquiring => {
                return BootstrapError::Refused(BootstrapRefusal::NotHere).fmt(f);
            }
            Self::Layout(e) => return e.fmt(f),
            Self::PrefixTooLong => return PrefixTooLong.fmt(f),
            Self::Full => "every socket the limits allow is in use (tcp_sockets, udp_sockets)",
            Self::InUse => "the port is in use",
            Self::NotLocal => "the interface does not hold the address",
            Self::TooSmall(_) => "the memory given is smaller than the limits need",
            Self::Allocation => "the allocator refused a request for memory",
            Self::ArenasRefused => "the stack refused the memory given",
            Self::Device => "the stack refused the device",
            Self::HardwareAddress => "hardware address refused",
            Self::Address => {
                "an address a host may not hold, IPv6 on a link under 1280 octets, or more than four addresses of one family"
            }
            Self::RouteTableFull => "the route table is full",
            Self::Group => "the interface is not in the multicast group",
        })
    }
}

impl core::error::Error for Error {}

/// A call that takes a socket and refused: the socket comes back with the
/// reason, so it is never lost. `?` turns it into [`Error`].
#[derive(Debug)]
pub struct SocketError<S, E> {
    socket: S,
    error: E,
}

impl<S, E: Copy> SocketError<S, E> {
    /// The socket and why the call refused.
    pub(super) const fn new(socket: S, error: E) -> Self {
        Self { socket, error }
    }

    /// Why the call refused.
    #[must_use]
    pub const fn error(&self) -> E {
        self.error
    }

    /// The socket given, back.
    #[must_use = "a socket stays open until net.close(it)"]
    pub fn into_socket(self) -> S {
        self.socket
    }
}

impl<S, E: core::fmt::Display> core::fmt::Display for SocketError<S, E> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        self.error.fmt(f)
    }
}

impl<S: core::fmt::Debug, E: core::fmt::Debug + core::fmt::Display> core::error::Error
    for SocketError<S, E>
{
}

impl<S, E> From<SocketError<S, E>> for Error
where
    Self: From<E>,
{
    fn from(e: SocketError<S, E>) -> Self {
        e.error.into()
    }
}

macro_rules! from_core {
    ($($from:ty { $($variant:ident),* })*) => {$(
        impl From<$from> for Error {
            #[cold]
            fn from(e: $from) -> Self {
                match e { $(<$from>::$variant => Self::$variant),* }
            }
        }
    )*};
}

from_core! {
    ListenError { Full, InvalidOption, Unaddressable }
    AcceptError { InvalidHandle, InvalidState, Unaddressable, InvalidOption }
    ConnectError { Full, InvalidOption, InvalidState, Unaddressable }
    CloseError { InvalidHandle, InvalidState }
    SendError { InvalidHandle, InvalidState, WouldBlock, InvalidCount }
    RecvError { InvalidHandle, InvalidState, WouldBlock, Finished, Reset, Refused, TimedOut, InvalidCount }
    OptionsError { InvalidHandle, InvalidOption }
    BindError { Full, InvalidOption, InUse, NotLocal, Unaddressable }
    UdpSendError { InvalidHandle, Unaddressable, WouldBlock, TooLarge, InvalidCount }
    UdpRecvError { InvalidHandle, WouldBlock, Truncated }
    UdpOptionsError { InvalidHandle, InvalidOption }
}

impl From<BootstrapRefusal> for Error {
    #[cold]
    fn from(e: BootstrapRefusal) -> Self {
        match e {
            BootstrapRefusal::NotBound => Self::NotBound,
            BootstrapRefusal::NotAnyIpv4 => Self::NotAnyIpv4,
            BootstrapRefusal::PortShared => Self::PortShared,
            BootstrapRefusal::NotHere => Self::NotAcquiring,
        }
    }
}

impl From<BootstrapError> for Error {
    #[cold]
    fn from(e: BootstrapError) -> Self {
        match e {
            BootstrapError::InvalidHandle => Self::InvalidHandle,
            BootstrapError::Refused(why) => why.into(),
        }
    }
}

/// Each refusal that has one meaning as the variant it names.
macro_rules! from_unit {
    ($($from:ty => $variant:ident),*) => {$(
        impl From<$from> for Error {
            #[cold]
            fn from(_: $from) -> Self {
                Self::$variant
            }
        }
    )*};
}

from_unit! {
    InvalidHandle => InvalidHandle,
    HardwareAddrRefused => HardwareAddress,
    AddressRefused => Address,
    RouteTableFull => RouteTableFull,
    GroupError => Group,
    PrefixTooLong => PrefixTooLong
}

impl From<LayoutError> for Error {
    #[cold]
    fn from(e: LayoutError) -> Self {
        Self::Layout(e)
    }
}

impl From<BuildError> for Error {
    #[cold]
    fn from(e: BuildError) -> Self {
        match e {
            BuildError::Layout(e) => Self::Layout(e),
            BuildError::TooSmall(arena) => Self::TooSmall(arena),
            BuildError::Allocation => Self::Allocation,
            BuildError::ArenasRefused => Self::ArenasRefused,
            BuildError::Device => Self::Device,
        }
    }
}
