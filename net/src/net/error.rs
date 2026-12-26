//! The one error every call of a [`Net`](super::Net) returns, and the
//! refusal that gives a socket back.
//!
//! `Error` is a few octets, so a call's `Result` comes back as the stack's
//! own does; the conversions from the stack's refusals are cold, off the
//! path a call that succeeds takes.

use fictionet_layer_udp::BootstrapRefusal;
use fictionet_stack::sockets::{AcceptError, BootstrapError, Full, InvalidHandle, LayoutError};

use crate::iface::{
    AddressRefused, Arena, DeviceRefused, HardwareAddrRefused, InitError, RouteTableFull,
};
use crate::socket::tcp::{
    CloseError, ConnectError, ListenError, OptionsError, RecvError, SendError,
};
use crate::socket::udp::{BindError, UdpOptionsError, UdpRecvError, UdpSendError};
use crate::wire::PrefixTooLong;

/// Why a call was refused. It prints a short sentence with `{}`, and is a
/// [`core::error::Error`], so `?` takes it into `Box<dyn Error>` too.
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
    /// An address or port is unspecified or unreachable: port 0 for a
    /// listen, an unspecified or broadcast remote.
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
    /// address; build it [`acquiring`](super::Builder::acquiring).
    NotAcquiring,
    /// The limits have no layout.
    Layout(LayoutError),
    /// An arena is shorter than the limits need: compare its length with
    /// [`Limits::layout`](super::Limits::layout).
    TooSmall(Arena),
    /// A layer refused its arenas, or the allocator gave no room for them.
    ArenasRefused,
    /// The stack refused the device: an IP MTU below 68 octets, or on
    /// Ethernet an all-zero or multicast hardware address.
    Device,
    /// A hardware address of another medium, or on Ethernet all-zero or
    /// multicast.
    HardwareAddress,
    /// An address a host may not hold (RFC 1122 section 3.2.1.3, RFC 4291
    /// sections 2.5 and 2.7), an IPv6 address on a link whose IP MTU is
    /// under 1280 octets (RFC 8200 section 5), more than four addresses
    /// of one family, or an address that would make an IPv6 default gateway local.
    Address,
    /// The route table is full, or a route has an invalid gateway.
    RouteTableFull,
    /// A prefix longer than its family's addresses.
    PrefixTooLong,
    /// The limits hold UDP sockets and no UDP port source was given
    /// (`Config::udp_ports`).
    NoUdpPorts,
}

impl core::fmt::Display for Error {
    #[cold]
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        let what = match self {
            Self::Full => "no free socket row",
            Self::InvalidHandle => "the handle names no live socket of this network",
            Self::InvalidState => "the socket's state does not take the call",
            Self::Unaddressable => "an address or port is unspecified or unreachable",
            Self::WouldBlock => "nothing to do now: no data, or no room",
            Self::Finished => "the peer closed and every octet was read",
            Self::Reset => "the peer reset the connection",
            Self::Refused => "the connection was refused",
            Self::TimedOut => "the connection timed out",
            Self::InvalidCount => "a count past the room or data given",
            Self::Truncated => "the datagram was longer than the buffer",
            Self::TooLarge => "the datagram is longer than the interface sends",
            Self::InvalidOption => "a setting out of range",
            Self::PortShared => "another socket holds the port",
            Self::InUse => "the port is in use",
            Self::NotLocal => "the interface does not hold the address",
            Self::NotBound => "the socket is not bound",
            Self::NotAnyIpv4 => "the socket is bound to an address or a remote",
            Self::NotAcquiring => "this network's UDP sockets may not acquire an address",
            Self::Layout(_) => "no memory size can be computed for these limits",
            Self::TooSmall(_) => "the memory given is smaller than the limits need",
            Self::ArenasRefused => "the stack refused the memory given, or allocation failed",
            Self::Device => "the stack refused the device",
            Self::HardwareAddress => "hardware address refused",
            Self::Address => {
                "an address a host may not hold, IPv6 on a link under 1280 octets, or more than four addresses of one family"
            }
            Self::RouteTableFull => "the route table is full",
            Self::PrefixTooLong => "a prefix longer than its addresses",
            Self::NoUdpPorts => "no UDP port source for the UDP sockets",
        };
        f.write_str(what)
    }
}

impl core::error::Error for Error {}

/// A call that takes a socket and refused: the socket comes back with the
/// reason, so it is never lost. `?` turns it into [`Error`].
#[derive(Debug)]
pub struct SocketError<S> {
    socket: S,
    error: Error,
}

impl<S> SocketError<S> {
    /// The socket and why the call refused.
    pub(super) const fn new(socket: S, error: Error) -> Self {
        Self { socket, error }
    }

    /// Why the call refused.
    #[must_use]
    pub const fn error(&self) -> Error {
        self.error
    }

    /// The socket given, back.
    #[must_use = "a socket stays open until net.close(it)"]
    pub fn into_socket(self) -> S {
        self.socket
    }
}

impl<S> core::fmt::Display for SocketError<S> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.error, f)
    }
}

impl<S: core::fmt::Debug> core::error::Error for SocketError<S> {}

impl<S> From<SocketError<S>> for Error {
    fn from(e: SocketError<S>) -> Self {
        e.error
    }
}

/// Each core refusal as the variant of the same name.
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
    ListenError { InvalidHandle, InvalidState, Unaddressable }
    AcceptError { InvalidHandle, InvalidState, Unaddressable, InvalidOption }
    ConnectError { InvalidHandle, InvalidState, Unaddressable }
    CloseError { InvalidHandle, InvalidState }
    SendError { InvalidHandle, InvalidState, WouldBlock, InvalidCount }
    RecvError { InvalidHandle, InvalidState, WouldBlock, Finished, Reset, Refused, TimedOut, InvalidCount }
    OptionsError { InvalidHandle, InvalidOption }
    BindError { InvalidHandle, InvalidState, Unaddressable, InUse, NotLocal }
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
    Full => Full,
    InvalidHandle => InvalidHandle,
    DeviceRefused => Device,
    HardwareAddrRefused => HardwareAddress,
    AddressRefused => Address,
    RouteTableFull => RouteTableFull,
    PrefixTooLong => PrefixTooLong
}

impl From<InitError> for Error {
    #[cold]
    fn from(e: InitError) -> Self {
        match e {
            InitError::Layout(e) => Self::Layout(e),
            InitError::TooSmall { arena, .. } => Self::TooSmall(arena),
            InitError::Refused => Self::ArenasRefused,
        }
    }
}
