//! What the calls on TCP and UDP sockets take and answer with, and the
//! stack's addresses as this crate's wire types.

use fictionet_stack::sockets::{Endpoint, ListenEndpoint, UdpTo};

use crate::iface::{address_of, ip_of};
use crate::wire::{IpAddress, IpEndpoint, IpListenEndpoint};

/// TCP sockets.
pub mod tcp {
    pub use fictionet_interface_datagrams::IcmpMessage;
    pub use fictionet_stack::sockets::{
        Algorithm, CloseError, ConnectError, ListenError, OptionsError, RecvError, SendError,
        State, TcpOptions, TcpStatus,
    };
}

/// UDP sockets.
pub mod udp {
    pub use fictionet_interface_datagrams::{DfMode, SendRefusal};
    pub use fictionet_stack::sockets::{
        BindError, BootstrapError, UdpError, UdpOptions, UdpOptionsError, UdpRecvError,
        UdpSendError, UdpStatus, UdpTo,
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
