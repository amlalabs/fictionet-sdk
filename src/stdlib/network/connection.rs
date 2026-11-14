//! What is known about a connection when it arrives, and why a connection
//! operation failed.

use std::net::SocketAddr;
use std::sync::Arc;

use fictionet::stdlib::network::tcp::Handshake;
use fictionet::stdlib::world::net::Sandbox;
/// How a connection's bytes travel.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub enum Transport {
    /// A byte stream: TCP, or TLS over it.
    #[default]
    Tcp,
    /// Datagrams: UDP.
    Udp,
}

impl Transport {
    /// `tcp` or `udp`.
    pub fn as_str(self) -> &'static str {
        match self {
            Transport::Tcp => "tcp",
            Transport::Udp => "udp",
        }
    }
}

/// What is known about a connection, or a UDP port's socket, when it
/// arrives: who it is between, how its bytes travel, and what its
/// handshakes settled. A stack factory such as
/// [`Host::tcp_stack`](fictionet::stdlib::world::net::Host::tcp_stack)'s
/// gets one, and handlers read it through their exchange.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub struct ConnInfo {
    /// The connection's number, from whoever accepted it. [`Net`]
    /// numbers its connections from 1, on every port.
    ///
    /// [`Net`]: fictionet::stdlib::world::net::Net
    pub id: Option<u64>,
    /// The sandbox the connection came from, as it was when it arrived.
    pub sandbox: Option<Sandbox>,
    /// The world's side: the address and port the connection arrived on.
    pub local: Option<SocketAddr>,
    /// The other side.
    pub peer: Option<SocketAddr>,
    /// What the TCP handshake carried, for a TCP connection: the options
    /// of the peer's SYN, those the listener added to its SYN-ACK, and
    /// those of the ACK that completed it, including the SYN and SYN-ACK's
    /// typed IPv4 options. `None` for datagrams or a
    /// connection this side opened.
    pub handshake: Option<Handshake>,
    /// Whether the bytes arrived over TLS.
    pub tls: bool,
    /// The name the client sent in its TLS hello, in lowercase.
    pub sni: Option<Arc<str>>,
    /// The protocol the TLS handshake agreed on, such as `h2`.
    pub alpn: Option<Arc<[u8]>>,
    /// TCP or UDP. A service served both ways, such as a Kerberos KDC,
    /// answers by it: a reply too big for a datagram asks the client to
    /// use TCP.
    pub transport: Transport,
}

/// What is known of a connection is addresses and names, never bytes of a
/// budget.
impl fictionet_buf::Audit for ConnInfo {
    fn audit(&self, _: &mut fictionet_buf::Held) {}
}

impl ConnInfo {
    /// A connection with this number between `local` and `peer`.
    pub fn new(id: u64, local: SocketAddr, peer: SocketAddr) -> ConnInfo {
        ConnInfo {
            id: Some(id),
            local: Some(local),
            peer: Some(peer),
            ..ConnInfo::default()
        }
    }

    /// The same, from `sandbox`.
    pub fn from_sandbox(mut self, sandbox: Option<Sandbox>) -> ConnInfo {
        self.sandbox = sandbox;
        self
    }

    /// The same, over TLS with this SNI and ALPN.
    pub fn over_tls(mut self, sni: Option<&str>, alpn: Option<&[u8]>) -> ConnInfo {
        self.tls = true;
        self.sni = sni.map(Arc::from);
        self.alpn = alpn.map(Arc::from);
        self
    }
}

/// Why a connection operation failed.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash, fictionet_buf::Fork)]
pub enum ConnError {
    /// The other side refused the connection. Only from connecting.
    Refused,
    /// An ICMPv4 destination-unreachable message quoted this connection's
    /// current SYN. Only from connecting. The value is the ICMP code:
    /// 0 for network, 1 for host, 3 for port, and so on.
    /// Code 4 (fragmentation needed) does not fail a TCP connect.
    Unreachable(u8),
    /// The other side reset the connection.
    Reset,
    /// The other side stopped answering.
    TimedOut,
    /// What carried the connection stopped: its endpoint's task ended,
    /// because its region was cancelled or its link closed. A write
    /// after this side shut down fails with it too.
    Closed,
    /// A layer got bytes it could not understand, such as a bad TLS record.
    Broken,
    /// The wait was cancelled.
    Cancelled,
}

impl std::fmt::Display for ConnError {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.write_str(match self {
            ConnError::Refused => "connection refused",
            ConnError::Unreachable(0) => "network unreachable",
            ConnError::Unreachable(1) => "host unreachable",
            ConnError::Unreachable(3) => "port unreachable",
            ConnError::Unreachable(code) => {
                return write!(f, "destination unreachable (ICMP code {code})");
            }
            ConnError::Reset => "connection reset",
            ConnError::TimedOut => "connection timed out",
            ConnError::Closed => "the connection's carrier stopped",
            ConnError::Broken => "the connection got bytes it could not understand",
            ConnError::Cancelled => "the connection's wait stopped",
        })
    }
}

impl std::error::Error for ConnError {}

/// A connection's error as an [`std::io::Error`], for code that reads and
/// writes through `std::io` or tokio's traits, such as
/// [`Compat`](fictionet::tokio::Compat). The kind is the one std uses for the
/// same failure; the `ConnError` is the source, so
/// `e.get_ref().and_then(|e| e.downcast_ref::<ConnError>())` gets it back.
///
/// An unreachable network (ICMP codes 0, 6, 9, 11) is `NetworkUnreachable`;
/// an unreachable port (3) is `ConnectionRefused`. Other unreachable codes
/// are `HostUnreachable`.
///
/// A cancel is [`ErrorKind::Other`](std::io::ErrorKind::Other), not
/// `Interrupted`: std's read loops retry `Interrupted`, and a cancelled
/// wait must end them.
impl From<ConnError> for std::io::Error {
    fn from(e: ConnError) -> Self {
        use std::io::ErrorKind;
        let kind = match e {
            ConnError::Refused => ErrorKind::ConnectionRefused,
            ConnError::Unreachable(0 | 6 | 9 | 11) => ErrorKind::NetworkUnreachable,
            ConnError::Unreachable(3) => ErrorKind::ConnectionRefused,
            ConnError::Unreachable(_) => ErrorKind::HostUnreachable,
            ConnError::Reset => ErrorKind::ConnectionReset,
            ConnError::TimedOut => ErrorKind::TimedOut,
            ConnError::Closed => ErrorKind::BrokenPipe,
            ConnError::Broken => ErrorKind::InvalidData,
            ConnError::Cancelled => ErrorKind::Other,
        };
        std::io::Error::new(kind, e)
    }
}
