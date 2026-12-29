//! Why a call was refused: one type for each kind of call, with only the cases that
//! call can give.
//!
//! All of them print a short sentence with `{}`. In a function that makes several kinds
//! of call, `?` turns any of them into [`Error`], or into a `Box<dyn Error>`.

pub use fictionet_layer_udp::BootstrapRefusal;
pub use fictionet_stack::sockets::{
    AcceptError, BootstrapError, CloseError, InvalidHandle, LayoutError, OptionsError, RecvError,
    SendError, UdpOptionsError, UdpRecvError, UdpSendError,
};

pub use crate::iface::{AddressRefused, HardwareAddrRefused, RouteTableFull};

impl From<LayoutError> for BuildError {
    fn from(e: LayoutError) -> Self {
        Self::Layout(e)
    }
}

use crate::{Error, iface::InitError};

/// Why no network was made.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BuildError {
    /// One of the [`Limits`](crate::Limits) is too small or too large.
    Layout(LayoutError),
    /// The memory given to [`Builder::build_in`](crate::Builder::build_in) is too small for the
    /// [`Limits`](crate::Limits).
    TooSmall {
        /// What [`Limits::memory_bytes`](crate::Limits::memory_bytes) says.
        needed: usize,
    },
    /// There is not enough memory: the allocator refused. What it had granted for this
    /// network has gone back to it.
    Allocation,
    /// There are more sockets than a network can number.
    ArenasRefused,
    /// The device and the hardware address don't make a network. One of:
    ///
    /// - The device takes less than 68 bytes. On Ethernet, the 14 bytes of its header count on
    ///   top.
    /// - The device is an Ethernet one, and the address is
    ///   [`HardwareAddress::Ip`](crate::wire::HardwareAddress::Ip). Give it
    ///   [`HardwareAddress::Ethernet`](crate::wire::HardwareAddress::Ethernet).
    /// - The Ethernet address is all zeros, or a multicast one, whose first byte is odd. Give it
    ///   the address of the network card.
    Device,
}

impl From<InitError> for BuildError {
    #[cold]
    fn from(e: InitError) -> Self {
        match e {
            InitError::Layout(e) => Self::Layout(e),
            InitError::Allocation => Self::Allocation,
            InitError::Refused => Self::ArenasRefused,
        }
    }
}

/// Why [`Net::listen`](crate::Net::listen) opened no port.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ListenError {
    /// All TCP sockets are in use. Close one, or allow more with
    /// [`Limits::tcp_sockets`](crate::Limits::tcp_sockets).
    Full,
    /// A hop limit of zero.
    InvalidOption,
    /// The port is 0.
    Unaddressable,
}

/// Why [`Net::connect`](crate::Net::connect) did not start a connection.
///
/// That the other side refuses or never answers comes later, from
/// [`Tcp::recv`](crate::Tcp::recv).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ConnectError {
    /// All TCP sockets are in use. Close one, or allow more with
    /// [`Limits::tcp_sockets`](crate::Limits::tcp_sockets).
    Full,
    /// A hop limit of zero.
    InvalidOption,
    /// There already is a connection between the same two addresses and ports, or an old one
    /// still has to send its last packet: try again after a poll.
    InvalidState,
    /// One of:
    ///
    /// - A port is 0.
    /// - The other address is not one of a single machine.
    /// - This network has no address of that family.
    /// - It is an IPv6 address, and no route leads there. For IPv4 the connection times out
    ///   instead.
    Unaddressable,
}

/// Why [`Net::bind_udp`](crate::Net::bind_udp) opened no socket.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BindError {
    /// All UDP sockets are in use. Close one, or allow more with
    /// [`Limits::udp_sockets`](crate::Limits::udp_sockets).
    Full,
    /// A hop limit of zero.
    InvalidOption,
    /// Another socket has the port. (Linux: `EADDRINUSE`.)
    InUse,
    /// This network does not have the address. (Linux: `EADDRNOTAVAIL`.)
    NotLocal,
    /// The port is 0, or no port is free for
    /// [`LocalPort::Any`](crate::socket::LocalPort::Any).
    Unaddressable,
}

/// The network is not in the multicast group: it could not join, or was asked to leave one
/// that it had not joined.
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
