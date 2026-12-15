//! The one error every call of a [`Net`](super::Net) returns, and the
//! refusal that gives a handle back.

use fictionet_layer_udp::BootstrapRefusal;
use fictionet_stack::sockets::{BootstrapError, Full, InvalidHandle};

use crate::iface::{AddressRefused, DeviceRefused, HardwareAddrRefused, InitError, RouteTableFull};
use crate::socket::tcp::{ConnectError, ListenError, OptionsError, RecvError, SendError};
use crate::socket::udp::{BindError, UdpOptionsError, UdpRecvError, UdpSendError};
use crate::wire::PrefixTooLong;

/// Why a call was refused. It prints a short sentence with `{}`, and is a
/// [`core::error::Error`], so `?` takes it into `Box<dyn Error>` too.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[non_exhaustive]
pub enum Error {
    /// Every row able to take a socket holds one.
    Full,
    /// The handle names no live socket of this network: its socket was
    /// closed, or it is another network's.
    InvalidHandle,
    /// The socket's state does not take the call: a send on a connection
    /// that sends no more, a receive with no connection.
    InvalidState,
    /// An address or port is unspecified or unreachable: port 0 for a
    /// listen or bind, an unspecified or broadcast remote.
    Unaddressable,
    /// Nothing to receive now, or no room to send now.
    WouldBlock,
    /// The peer closed its side and every octet was read.
    Finished,
    /// An in-place count past the room or run given.
    InvalidCount,
    /// The datagram is longer than the buffer given; it was taken.
    Truncated,
    /// The datagram is longer than the interface sends whole.
    TooLarge,
    /// A setting out of range: a hop limit of zero.
    InvalidOption,
    /// IPv4 bootstrap: another socket holds the port.
    PortShared,
    /// IPv4 bootstrap: the socket is not bound.
    NotBound,
    /// IPv4 bootstrap: the socket is bound to an address or a remote.
    NotAnyIpv4,
    /// IPv4 bootstrap: this network's UDP memory may not acquire an
    /// address; make it with `Net::owned_acquiring` or
    /// [`Net::borrowed_acquiring`](super::Net::borrowed_acquiring).
    NotAcquiring,
    /// The socket set was not made: limits with no layout, an arena too
    /// short, or a layer refused its memory.
    Init(InitError),
    /// The stack refused the device: an IP MTU below 68 octets, or on
    /// Ethernet an all-zero or multicast hardware address.
    Device,
    /// A hardware address of another medium, or on Ethernet all-zero or
    /// multicast.
    HardwareAddress,
    /// An address a host may not hold (RFC 1122 section 3.2.1.3, RFC 4291
    /// sections 2.5 and 2.7).
    Address,
    /// The route table is full.
    RouteTableFull,
    /// A prefix longer than its family's addresses.
    PrefixTooLong,
    /// The limits hold UDP sockets and no UDP port source was given
    /// (`NetConfig::udp_ports`).
    NoUdpPorts,
    /// The identity given is not below `DRAWN_IDS`.
    InvalidId,
    /// The target has no 32-bit atomics: give the network an identity
    /// (`NetConfig::id`).
    IdRequired,
    /// Every identity this program may draw was drawn.
    IdsExhausted,
}

impl core::fmt::Display for Error {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        let what = match self {
            Self::Full => "no free socket row",
            Self::InvalidHandle => "the handle names no live socket of this network",
            Self::InvalidState => "the socket's state does not take the call",
            Self::Unaddressable => "an address or port is unspecified or unreachable",
            Self::WouldBlock => "nothing to do now: no data, or no room",
            Self::Finished => "the peer closed and every octet was read",
            Self::InvalidCount => "a count past the room or data given",
            Self::Truncated => "the datagram was longer than the buffer",
            Self::TooLarge => "the datagram is longer than the interface sends",
            Self::InvalidOption => "a setting out of range",
            Self::PortShared => "another socket holds the port",
            Self::NotBound => "the socket is not bound",
            Self::NotAnyIpv4 => "the socket is bound to an address or a remote",
            Self::NotAcquiring => "this network's UDP sockets may not acquire an address",
            Self::Init(e) => return write!(f, "the socket set was not made: {e:?}"),
            Self::Device => "the stack refused the device",
            Self::HardwareAddress => "hardware address refused",
            Self::Address => "an address a host may not hold",
            Self::RouteTableFull => "the route table is full",
            Self::PrefixTooLong => "a prefix longer than its addresses",
            Self::NoUdpPorts => "no UDP port source for the UDP sockets",
            Self::InvalidId => "the identity given is not below DRAWN_IDS",
            Self::IdRequired => "no identity given, and none can be drawn here",
            Self::IdsExhausted => "every identity was drawn",
        };
        f.write_str(what)
    }
}

impl core::error::Error for Error {}

/// A call that takes a handle and refused: the handle comes back with the
/// reason, so it is never lost. `?` turns it into [`Error`].
#[derive(Debug)]
pub struct Moved<S> {
    /// The handle given.
    pub socket: S,
    /// Why the call refused.
    pub error: Error,
}

impl<S> core::fmt::Display for Moved<S> {
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        core::fmt::Display::fmt(&self.error, f)
    }
}

impl<S: core::fmt::Debug> core::error::Error for Moved<S> {}

impl<S> From<Moved<S>> for Error {
    fn from(m: Moved<S>) -> Self {
        m.error
    }
}

/// Each core refusal as the variant of the same name.
macro_rules! from_core {
    ($($from:ty { $($variant:ident),* })*) => {$(
        impl From<$from> for Error {
            fn from(e: $from) -> Self {
                match e { $(<$from>::$variant => Self::$variant),* }
            }
        }
    )*};
}

from_core! {
    ListenError { InvalidHandle, InvalidState, Unaddressable }
    ConnectError { InvalidHandle, InvalidState, Unaddressable }
    SendError { InvalidHandle, InvalidState, WouldBlock, InvalidCount }
    RecvError { InvalidHandle, InvalidState, WouldBlock, Finished, InvalidCount }
    OptionsError { InvalidHandle, InvalidOption }
    BindError { InvalidHandle, InvalidState, Unaddressable }
    UdpSendError { InvalidHandle, Unaddressable, WouldBlock, TooLarge, InvalidCount }
    UdpRecvError { InvalidHandle, WouldBlock, Truncated }
    UdpOptionsError { InvalidHandle, InvalidOption }
}

impl From<BootstrapRefusal> for Error {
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
    fn from(e: InitError) -> Self {
        Self::Init(e)
    }
}
