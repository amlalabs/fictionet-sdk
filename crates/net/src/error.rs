//! What each call of a network refuses with: one type for each kind of call,
//! with the cases that call can give and no others.
//!
//! Each prints a short sentence with `{}` and is a [`core::error::Error`].
//! `?` takes any of them into [`Error`], for a function that makes several
//! kinds of call.

pub use fictionet_layer_udp::BootstrapRefusal;
pub use fictionet_stack::sockets::{
    AcceptError, BootstrapError, CloseError, InvalidHandle, LayoutError, OptionsError, RecvError,
    SendError, UdpOptionsError, UdpRecvError, UdpSendError,
};

pub use crate::iface::{AddressRefused, HardwareAddrRefused, RouteTableFull};

use crate::{Error, iface::InitError, memory::Arena};

/// Why [`Builder::build`](crate::Builder::build) or
/// [`Builder::build_in`](crate::Builder::build_in) made no network.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BuildError {
    /// The limits have no layout.
    Layout(LayoutError),
    /// An arena given is shorter than [`Limits::layout`](crate::Limits::layout)
    /// says.
    TooSmall(Arena),
    /// The allocator refused a request for memory. What it had granted for
    /// the network before has gone back to it.
    Allocation,
    /// The stack refused its arenas.
    ArenasRefused,
    /// The device and the hardware address do not make an interface. One of:
    ///
    /// - The device's IP MTU is under 68 octets. On Ethernet it is
    ///   `max_transmission_unit` less the 14 octets of the header: give the
    ///   size of a whole frame there.
    /// - The device's medium is Ethernet and the address is
    ///   [`HardwareAddress::Ip`](crate::wire::HardwareAddress::Ip): give
    ///   [`HardwareAddress::Ethernet`](crate::wire::HardwareAddress::Ethernet).
    /// - The Ethernet address is all zeros, or a multicast one, whose first
    ///   octet is odd: give the address of the device's own port.
    Device,
}

impl From<InitError> for BuildError {
    #[cold]
    fn from(e: InitError) -> Self {
        match e {
            InitError::Layout(e) => Self::Layout(e),
            InitError::TooSmall { arena, .. } => Self::TooSmall(arena),
            InitError::Allocation => Self::Allocation,
            InitError::Refused => Self::ArenasRefused,
        }
    }
}

/// Why [`Net::listen`](crate::Net::listen) made no listener.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ListenError {
    /// Every row able to take a socket holds one.
    Full,
    /// A hop limit of zero.
    InvalidOption,
    /// The port is 0.
    Unaddressable,
}

/// Why [`Net::connect`](crate::Net::connect) made no connection.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ConnectError {
    /// Every row able to take a socket holds one.
    Full,
    /// A hop limit of zero.
    InvalidOption,
    /// There is a connection between these ends already, or the network has
    /// no place for a reset it has to send before this one opens.
    InvalidState,
    /// The remote is unspecified, loopback, broadcast or not reached from an
    /// address of the host, or a port is 0.
    Unaddressable,
}

/// Why [`Net::bind_udp`](crate::Net::bind_udp) made no socket.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BindError {
    /// Every row able to take a socket holds one.
    Full,
    /// A hop limit of zero.
    InvalidOption,
    /// Another socket holds the port for the address.
    InUse,
    /// The interface does not hold the address.
    NotLocal,
    /// The port is 0, or none is free for
    /// [`LocalPort::Any`](crate::socket::LocalPort::Any).
    Unaddressable,
}

/// The interface is not in the multicast group: it could not join it, or was
/// asked to leave one it had not joined.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct GroupError;

macro_rules! prints_as_error {
    ($($error:ty),+ $(,)?) => {$(
        impl core::fmt::Display for $error {
            #[cold]
            fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
                Error::from(*self).fmt(f)
            }
        }

        impl core::error::Error for $error {}
    )+};
}

prints_as_error! {
    BuildError, ListenError, ConnectError, BindError, GroupError, AddressRefused,
    HardwareAddrRefused, RouteTableFull,
}
