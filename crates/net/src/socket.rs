//! What the calls on TCP and UDP sockets take and answer with.

pub use fictionet_stack::sockets::{Endpoint, ListenEndpoint};

/// TCP sockets.
pub mod tcp {
    pub use fictionet_interface_datagrams::IcmpMessage;
    pub use fictionet_stack::sockets::{Algorithm, State, TcpOptions, TcpStatus};
}

/// UDP sockets.
pub mod udp {
    pub use fictionet_interface_datagrams::{DfMode, SendRefusal};
    pub use fictionet_stack::sockets::{UdpError, UdpOptions, UdpStatus};
}
