//! The sum of every call's error, and the refusal that gives a socket back.

use fictionet_core::PrefixTooLong;

use crate::error::{
    AcceptError, AddressRefused, BindError, BootstrapError, BootstrapRefusal, BuildError,
    CloseError, ConnectError, GroupRefused, HardwareAddrRefused, InvalidHandle, LayoutError,
    ListenError, OptionsError, ReassemblyTimeoutRefused, RecvError, RoutesRefused, SendError,
    UdpOptionsError, UdpRecvError, UdpSendError,
};

/// Any refusal of a call, for a function that makes several kinds of call.
///
/// Each call has an [error type of its own](crate::error), and `?` turns it into this one.
/// It prints a short sentence with `{}`.
/// ```
/// # include!(concat!(env!("CARGO_MANIFEST_DIR"), "/docs/setup.rs"));
/// # fn main() -> Result<(), Box<dyn std::error::Error>> {
/// # let (mut net, mut device) = network()?;
/// use fictionet_net::error::UdpRecvError;
/// use fictionet_net::{Error, OwnedNet, UdpSocket};
///
/// /// Answers every datagram that has arrived.
/// fn answer(net: &mut OwnedNet, socket: &UdpSocket) -> Result<(), Error> {
///     let mut buffer = [0; 1500];
///     loop {
///         match net.udp_mut(socket).recv_from(&mut buffer) {
///             Ok((n, from)) => net.udp_mut(socket).send_to(&buffer[..n], from)?,
///             Err(UdpRecvError::WouldBlock) => return Ok(()), // nothing more
///             Err(error) => return Err(error.into()),
///         }
///     }
/// }
/// # use fictionet_net::socket::udp::{UdpBuffers, UdpOptions};
/// # let socket = net.bind_udp(9, UdpBuffers::new(), UdpOptions::new())?;
/// # answer(&mut net, &socket)?;
/// # let _ = &mut device;
/// # Ok(())
/// # }
/// ```
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// There is no memory for the socket: the allocator refused it, or, without a heap,
    /// every socket of the [`Limits`](crate::Limits) that is large enough is in use.
    Full,
    /// The handle's socket was closed. A clone of a handle can outlive its socket.
    InvalidHandle,
    /// The connection is not in a state for this call: you closed your side, or it has ended.
    /// (Linux: `ENOTCONN`.)
    InvalidState,
    /// The address or port can't be used here: port 0, an address that names no single
    /// machine, or one that this network can't send to.
    Unaddressable,
    /// Not now: nothing has arrived, or there is no room to send. Try again after a later
    /// poll.
    WouldBlock,
    /// The other side sends no more, and you have read everything.
    Finished,
    /// The other side cut the connection, and you have read everything that arrived before.
    /// (Linux: `ECONNRESET`.)
    Reset,
    /// The other side did not take the connection, most often because the port is not open
    /// there. (Linux: `ECONNREFUSED`.)
    Refused,
    /// The other side stopped answering, and you have read everything that arrived before.
    /// (Linux: `ETIMEDOUT`.)
    TimedOut,
    /// You said you wrote or read more bytes than you were given.
    InvalidCount,
    /// The datagram is longer than your buffer. It is still there: read it with a larger
    /// one.
    Truncated,
    /// The datagram is longer than can be sent whole.
    TooLarge,
    /// A setting out of range: a hop limit, a backlog or a time of zero, or buffers of a size that
    /// no socket can have.
    InvalidOption,
    /// Another socket has the port, so [`start_bootstrap`](crate::Net::start_bootstrap) can't
    /// use it.
    PortShared,
    /// Another UDP socket has this port. (Linux: `EADDRINUSE`.)
    InUse,
    /// This network does not have the address you want to bind to. (Linux: `EADDRNOTAVAIL`.)
    NotLocal,
    /// [`start_bootstrap`](crate::Net::start_bootstrap) needs a socket that has a port.
    NotBound,
    /// [`start_bootstrap`](crate::Net::start_bootstrap) needs a socket bound to a port alone,
    /// with no address.
    NotAnyIpv4,
    /// [`start_bootstrap`](crate::Net::start_bootstrap) needs a network built with
    /// [`acquiring`](crate::Builder::acquiring).
    NotAcquiring,
    /// One of the [`Limits`](crate::Limits), or of the numbers given to the
    /// [`Builder`](crate::Builder), is too small or too large.
    Layout(LayoutError),
    /// The memory given to [`Builder::build_in`](crate::Builder::build_in) is too small for the
    /// [`Limits`](crate::Limits).
    TooSmall {
        /// What [`Limits::memory_bytes`](crate::Limits::memory_bytes) says.
        needed: usize,
    },
    /// There is not enough memory to make the network: the allocator refused. What it had
    /// granted for this network has gone back to it.
    Allocation,
    /// There are more sockets than a network can number.
    ArenasRefused,
    /// The device takes less than 68 bytes, or the hardware address is not one for it: see
    /// [`BuildError::Device`].
    Device,
    /// The hardware address is of the other kind than the device, or on Ethernet it is all
    /// zeros or a multicast one.
    HardwareAddress,
    /// One of the addresses is not one a machine can have, there are more than four of one
    /// family, or it is an IPv6 address and the device takes less than 1280 bytes.
    Address,
    /// The routes are refused, and why.
    Routes(RoutesRefused),
    /// The network is not in the multicast group.
    Group,
    /// The length of a prefix is more than 32 for IPv4 or 128 for IPv6.
    PrefixTooLong,
}

impl core::fmt::Display for Error {
    #[cold]
    fn fmt(&self, f: &mut core::fmt::Formatter<'_>) -> core::fmt::Result {
        match *self {
            Self::InvalidHandle => InvalidHandle.fmt(f),
            Self::InvalidState => RecvError::InvalidState.fmt(f),
            Self::WouldBlock => RecvError::WouldBlock.fmt(f),
            Self::Finished => RecvError::Finished.fmt(f),
            Self::Reset => RecvError::Reset.fmt(f),
            Self::Refused => RecvError::Refused.fmt(f),
            Self::TimedOut => RecvError::TimedOut.fmt(f),
            Self::InvalidCount => RecvError::InvalidCount.fmt(f),
            Self::Truncated => UdpRecvError::Truncated.fmt(f),
            Self::Unaddressable => UdpSendError::Unaddressable.fmt(f),
            Self::TooLarge => UdpSendError::TooLarge.fmt(f),
            Self::InvalidOption => OptionsError::InvalidOption.fmt(f),
            Self::PortShared => BootstrapError::Refused(BootstrapRefusal::PortShared).fmt(f),
            Self::NotBound => BootstrapError::Refused(BootstrapRefusal::NotBound).fmt(f),
            Self::NotAnyIpv4 => BootstrapError::Refused(BootstrapRefusal::NotAnyIpv4).fmt(f),
            Self::NotAcquiring => BootstrapError::Refused(BootstrapRefusal::NotAcquiring).fmt(f),
            Self::Layout(e) => e.fmt(f),
            Self::PrefixTooLong => PrefixTooLong.fmt(f),
            Self::TooSmall { needed } => write!(f, "need {needed} bytes for these limits"),
            Self::Full => f.write_str(
                "there is no memory for the socket: the allocator refused it, or \
                 Limits::tcp or Limits::udp has no free one as large",
            ),
            Self::InUse => f.write_str("the port is in use"),
            Self::NotLocal => f.write_str("the interface does not hold the address"),
            Self::Allocation => f.write_str("the allocator refused a request for memory"),
            Self::ArenasRefused => f.write_str("the stack refused the memory given"),
            Self::Device => f.write_str("the stack refused the device"),
            Self::HardwareAddress => f.write_str("hardware address refused"),
            Self::Address => f.write_str(
                "an address a host may not hold, IPv6 on a link under 1280 octets, or more than \
                 four addresses of one family",
            ),
            Self::Routes(RoutesRefused::TooMany) => f.write_str("more routes than a network holds"),
            Self::Routes(RoutesRefused::Router) => {
                f.write_str("a router at an address that no router can have")
            }
            Self::Group => f.write_str("the interface is not in the multicast group"),
        }
    }
}

impl core::error::Error for Error {}

/// Why a call that takes a handle was refused, with the handle, so that it is not lost.
///
/// If you don't need the handle, `?` turns this into [`Error`]. To get it back:
///
/// ```
/// use fictionet_net::{OwnedNet, TcpStream};
///
/// /// Closes the stream, or gives the handle back when that is refused.
/// fn close(net: &mut OwnedNet, stream: TcpStream) -> Result<(), TcpStream> {
///     net.close(stream).map_err(|refused| refused.into_socket())
/// }
/// ```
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

    /// Why the call was refused.
    #[must_use]
    pub const fn error(&self) -> E {
        self.error
    }

    /// Gives the handle back.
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
    AcceptError { InvalidHandle, InvalidState }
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
            BootstrapRefusal::NotAcquiring => Self::NotAcquiring,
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
    ReassemblyTimeoutRefused => InvalidOption,
    AddressRefused => Address,
    GroupRefused => Group,
    PrefixTooLong => PrefixTooLong
}

impl From<RoutesRefused> for Error {
    #[cold]
    fn from(e: RoutesRefused) -> Self {
        Self::Routes(e)
    }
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
            BuildError::TooSmall { needed } => Self::TooSmall { needed },
            BuildError::Allocation => Self::Allocation,
            BuildError::ArenasRefused => Self::ArenasRefused,
            BuildError::Device => Self::Device,
        }
    }
}
