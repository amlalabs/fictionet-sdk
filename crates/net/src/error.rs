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

pub use crate::iface::{
    AddressRefused, HardwareAddrRefused, ReassemblyTimeoutRefused, RoutesRefused,
};

impl From<LayoutError> for BuildError {
    fn from(e: LayoutError) -> Self {
        Self::Layout(e)
    }
}

use crate::Error;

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
    ///   [`HardwareAddress::Ip`](crate::address::HardwareAddress::Ip). Give it
    ///   [`HardwareAddress::Ethernet`](crate::address::HardwareAddress::Ethernet).
    /// - The Ethernet address is all zeros, or a multicast one, whose first byte is odd. Give it
    ///   the address of the network card.
    Device,
}

/// Why [`Net::listen`](crate::Net::listen) opened no port.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum ListenError {
    /// There is no memory for one more TCP socket: the allocator refused it, or the
    /// network is in an array of yours and none of its free sockets has buffers as large
    /// as asked. Close one, or begin with more by [`Limits::tcp`](crate::Limits::tcp).
    Full,
    /// The backlog or the hop limit is 0, or a buffer is longer than half of `usize::MAX`.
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
    /// There is no memory for one more TCP socket: the allocator refused it, or the
    /// network is in an array of yours and none of its free sockets has buffers as large
    /// as asked. Close one, or begin with more by [`Limits::tcp`](crate::Limits::tcp).
    Full,
    /// The hop limit is 0, or a buffer is longer than half of `usize::MAX`.
    InvalidOption,
    /// There already is a connection between the same two addresses and ports, or an old one
    /// still has to send its last packet: try again after a poll.
    InvalidState,
    /// One of:
    ///
    /// - A port is 0.
    /// - The other address is not one of a single machine, or is a loopback address such as
    ///   127.0.0.1.
    /// - This network has no address of that family.
    /// - No route leads there.
    Unaddressable,
}

/// Why [`Net::bind_udp`](crate::Net::bind_udp) opened no socket.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum BindError {
    /// There is no memory for one more UDP socket: the allocator refused it, or the
    /// network is in an array of yours and none of its free sockets has buffers as large
    /// as asked. Close one, or begin with more by [`Limits::udp`](crate::Limits::udp).
    Full,
    /// The hop limit is 0, or a size is one that
    /// [`UdpBuffers`](crate::socket::udp::UdpBuffers) does not allow.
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
pub struct GroupRefused;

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
    BuildError, ListenError, ConnectError, BindError, GroupRefused, AddressRefused,
    HardwareAddrRefused, ReassemblyTimeoutRefused, RoutesRefused,
}
