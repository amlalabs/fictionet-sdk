//! TCP and UDP sockets: the calls of the set's two tables, with this
//! crate's wire types converted to the stack's at the call.

use fictionet_stack::sockets::{Endpoint, ListenEndpoint, UdpTo};

use crate::iface::{address_of, ip_of};
use crate::wire::{IpAddress, IpEndpoint, IpListenEndpoint};

/// TCP sockets.
pub mod tcp {
    pub use fictionet_stack::sockets::{
        Algorithm, ConnectError, ListenError, OptionsError, RecvError, SendError, State,
        TcpOptions, TcpSockets, TcpStatus,
    };
}

/// UDP sockets.
pub mod udp {
    pub use fictionet_interface_datagrams::DfMode;
    pub use fictionet_stack::sockets::{
        BindError, BootstrapError, UdpOptions, UdpOptionsError, UdpRecvError, UdpSendError,
        UdpSockets, UdpStatus, UdpTo,
    };
}

impl From<IpEndpoint> for Endpoint {
    fn from(e: IpEndpoint) -> Self {
        Self {
            address: address_of(e.addr),
            port: e.port,
        }
    }
}

impl From<Endpoint> for IpEndpoint {
    fn from(e: Endpoint) -> Self {
        Self::new(ip_of(e.address), e.port)
    }
}

impl From<IpListenEndpoint> for ListenEndpoint {
    fn from(e: IpListenEndpoint) -> Self {
        Self {
            address: e.addr.map(address_of),
            port: e.port,
        }
    }
}

impl From<ListenEndpoint> for IpListenEndpoint {
    fn from(e: ListenEndpoint) -> Self {
        Self {
            addr: e.address.map(ip_of),
            port: e.port,
        }
    }
}

impl From<IpEndpoint> for UdpTo {
    fn from(e: IpEndpoint) -> Self {
        Self {
            remote: e.into(),
            local: None,
        }
    }
}

/// The datagram addresses to `remote` from the local address `local`.
#[must_use]
pub fn udp_to(remote: IpEndpoint, local: Option<IpAddress>) -> UdpTo {
    UdpTo {
        remote: remote.into(),
        local: local.map(address_of),
    }
}
