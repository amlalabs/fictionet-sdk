//! Settings, states and addresses of sockets.
//!
//! The calls themselves are on [`Tcp`](crate::Tcp) and [`Udp`](crate::Udp).

use core::fmt;

use fictionet_core::{Address, Endpoint};
pub use fictionet_stack::sockets::ListenEndpoint;

/// The port on this side of a connection or a UDP socket.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum LocalPort {
    /// Let the network choose a free one. Others can't guess which (RFC 6056).
    Any,
    /// This one. 0 is no port, and is refused as `Unaddressable`.
    Number(u16),
}

impl From<u16> for LocalPort {
    fn from(port: u16) -> Self {
        Self::Number(port)
    }
}

impl fmt::Display for LocalPort {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::Any => f.write_str("*"),
            Self::Number(port) => port.fmt(f),
        }
    }
}

/// This side of a connection or a UDP socket: a port, and an address if it should be a certain
/// one. It is what [`Net::connect`](crate::Net::connect) and
/// [`Net::bind_udp`](crate::Net::bind_udp) take.
///
/// You write a port, or an address and a port, and it turns into one:
///
/// ```
/// use fictionet_core::Address;
/// use fictionet_net::socket::{LocalEndpoint, LocalPort};
///
/// let address = Address::V4([10, 0, 0, 1]);
/// let ends: [LocalEndpoint; 4] = [
///     LocalPort::Any.into(),
///     4000.into(),
///     (address, LocalPort::Any).into(),
///     (address, 4000).into(),
/// ];
/// let printed = ends.map(|end| end.to_string());
/// assert_eq!(printed, ["*:*", "*:4000", "10.0.0.1:*", "10.0.0.1:4000"]);
/// ```
///
/// Without an address, `connect` takes the one that suits the other side, and a UDP socket
/// receives what comes to any address of the network.
#[derive(Clone, Copy, Debug)]
pub struct LocalEndpoint {
    /// The address, or none.
    pub address: Option<Address>,
    /// The port.
    pub port: LocalPort,
}

impl LocalEndpoint {
    /// The end as the stack's calls take it, where port 0 asks for a free
    /// one; `None` for a port given as 0.
    pub(crate) const fn for_stack(self) -> Option<ListenEndpoint> {
        let port = match self.port {
            LocalPort::Any => 0,
            LocalPort::Number(0) => return None,
            LocalPort::Number(port) => port,
        };
        Some(ListenEndpoint {
            address: self.address,
            port,
        })
    }
}

impl From<LocalPort> for LocalEndpoint {
    fn from(port: LocalPort) -> Self {
        Self {
            address: None,
            port,
        }
    }
}

impl From<u16> for LocalEndpoint {
    fn from(port: u16) -> Self {
        LocalPort::Number(port).into()
    }
}

impl<T: Into<Address>> From<(T, LocalPort)> for LocalEndpoint {
    fn from((address, port): (T, LocalPort)) -> Self {
        Self {
            address: Some(address.into()),
            port,
        }
    }
}

impl<T: Into<Address>> From<(T, u16)> for LocalEndpoint {
    fn from((address, port): (T, u16)) -> Self {
        (address, LocalPort::Number(port)).into()
    }
}

impl From<Endpoint> for LocalEndpoint {
    fn from(endpoint: Endpoint) -> Self {
        (endpoint.address, endpoint.port).into()
    }
}

impl fmt::Display for LocalEndpoint {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self.address {
            Some(address @ Address::V6(_)) => write!(f, "[{address}]:{}", self.port),
            Some(address) => write!(f, "{address}:{}", self.port),
            None => write!(f, "*:{}", self.port),
        }
    }
}

/// Settings, buffers and states of TCP sockets.
pub mod tcp {
    pub use fictionet_interface_datagrams::IcmpMessage;
    pub use fictionet_stack::sockets::{Algorithm, State, TcpBuffers, TcpOptions, TcpStatus};
}

/// Settings, buffers, states and errors of UDP sockets.
pub mod udp {
    pub use fictionet_interface_datagrams::{DfMode, IcmpMessage, SendRefusal};
    pub use fictionet_layer_ip::{OptionsError as Ipv4OptionsError, SendOptions as Ipv4Options};
    pub use fictionet_stack::sockets::{UdpBuffers, UdpError, UdpOptions, UdpStatus};
}
