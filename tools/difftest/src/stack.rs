//! The stacks driven in-process.
//!
//! One shape for every stack the harness drives in-process: Fictionet's
//! (`fictionet-net`, [`crate::ours`]), smoltcp's ([`crate::smol`]) and the
//! C and Go stacks the features add.

use std::net::{IpAddr, SocketAddr};

/// The connection states of RFC 9293 section 3.3.2.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TcpState {
    /// CLOSED.
    Closed,
    /// LISTEN.
    Listen,
    /// SYN-SENT.
    SynSent,
    /// SYN-RECEIVED.
    SynReceived,
    /// ESTABLISHED.
    Established,
    /// FIN-WAIT-1.
    FinWait1,
    /// FIN-WAIT-2.
    FinWait2,
    /// CLOSE-WAIT.
    CloseWait,
    /// CLOSING.
    Closing,
    /// LAST-ACK.
    LastAck,
    /// TIME-WAIT.
    TimeWait,
}

/// What a TCP receive call gave.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Received {
    /// This many octets.
    Data(usize),
    /// Nothing yet.
    Nothing,
    /// The peer's FIN, after every octet before it.
    Finished,
    /// The socket cannot receive in its state.
    Invalid,
}

/// The delayed-ACK setting of a TCP socket.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum AckDelay {
    /// The stack's own default.
    Default,
    /// No delayed ACKs.
    Off,
    /// This many milliseconds.
    Ms(u64),
}

/// The congestion controller of a TCP socket.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum Congestion {
    /// RFC 5681 Reno with RFC 6582 `NewReno`.
    Reno,
    /// RFC 9438 CUBIC.
    Cubic,
}

/// A setting of a TCP socket changed after it is made.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub enum TcpSetting {
    /// Nagle's algorithm on or off.
    Nagle(bool),
    /// The keep-alive interval (ms), or none.
    KeepAlive(Option<u64>),
    /// The user timeout (ms), or none.
    Timeout(Option<u64>),
    /// The delayed-ACK setting.
    AckDelay(AckDelay),
    /// The IPv4 TTL and IPv6 hop limit (`None`: the stack's default).
    HopLimit(Option<u8>),
    /// The congestion controller.
    Congestion(Congestion),
    /// Whether the socket has a timestamp clock (RFC 7323).
    Timestamps(bool),
}

/// How a TCP socket is made.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct TcpOptions {
    /// The receive buffer, in octets.
    pub rx_bytes: usize,
    /// The send buffer, in octets.
    pub tx_bytes: usize,
    /// Whether RFC 7323 timestamps are offered.
    pub timestamps: bool,
    /// Whether Nagle's algorithm runs.
    pub nagle: bool,
    /// The keep-alive interval.
    pub keep_alive_ms: Option<u64>,
    /// The user timeout.
    pub timeout_ms: Option<u64>,
    /// The delayed-ACK setting.
    pub ack_delay: AckDelay,
    /// The congestion controller (Fictionet only: the smoltcp build here
    /// has none, as the benches need).
    pub congestion: Congestion,
    /// The IPv4 TTL and IPv6 hop limit (`None`: the stack's default).
    pub hop_limit: Option<u8>,
}

impl Default for TcpOptions {
    fn default() -> Self {
        Self {
            rx_bytes: DEFAULT_TCP_BYTES.0,
            tx_bytes: DEFAULT_TCP_BYTES.1,
            timestamps: false,
            nagle: true,
            keep_alive_ms: None,
            timeout_ms: None,
            ack_delay: AckDelay::Default,
            congestion: Congestion::Reno,
            hop_limit: None,
        }
    }
}

/// An address the DHCP client was given.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct Lease {
    /// The address and its prefix length.
    pub address: (IpAddr, u8),
    /// The router, if any.
    pub router: Option<IpAddr>,
    /// The DNS servers.
    pub dns: Vec<IpAddr>,
}

/// What a DNS query gave so far.
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum Answer {
    /// Not finished.
    Pending,
    /// Failed.
    Failed,
    /// These addresses.
    Addresses(Vec<IpAddr>),
}

/// How a host is made.
#[derive(Debug, Clone)]
pub struct HostConfig {
    /// The Ethernet address.
    pub mac: [u8; 6],
    /// The addresses, with prefix lengths.
    pub addresses: Vec<(IpAddr, u8)>,
    /// The IPv4 default router.
    pub router4: Option<IpAddr>,
    /// The seed of the stack's secrets (ISNs, ports, IP ids).
    pub seed: u64,
    /// The device MTU (IP octets).
    pub mtu: usize,
    /// The most TCP sockets the host opens, for a stack that makes room
    /// for its sockets per host (Fictionet's socket set).
    pub tcp_sockets: usize,
    /// What the host's TCP sockets ask for, for a stack whose sockets share
    /// every setting (rattle-network).
    pub tcp: TcpOptions,
}

impl HostConfig {
    /// This host on a link of `mtu` octets: without its IPv6 addresses under
    /// 1280, since such a link carries no IPv6 (RFC 8200 section 5).
    #[must_use]
    pub fn on_link(mut self, mtu: usize) -> Self {
        self.mtu = mtu;
        self.addresses
            .retain(|(address, _)| mtu >= 1280 || address.is_ipv4());
        self
    }
}

/// The most TCP sockets a host opens in the scenarios other than DST's
/// (twenty short connections), with room to spare.
pub const DEFAULT_TCP_SOCKETS: usize = 32;

/// The buffer sizes of [`TcpOptions::default`].
pub const DEFAULT_TCP_BYTES: (usize, usize) = (65535, 65535);

/// A stack driven in-process.
pub trait Stack {
    /// Which stack.
    fn name(&self) -> &'static str;
    /// Takes a frame from the link.
    fn receive(&mut self, frame: Vec<u8>);
    /// Runs the stack at `now_us`; frames it sends go to `out`.
    fn poll(&mut self, now_us: i64, out: &mut Vec<Vec<u8>>);
    /// When the stack next wants to run.
    fn poll_at(&mut self, now_us: i64) -> Option<i64>;
    /// Frames the device holds that no poll has taken yet; none from a stack
    /// that does not say.
    fn rx_pending(&self) -> Option<usize> {
        None
    }
    /// From here on the device takes at most `frames` frames in a poll; gives
    /// whether it can be told so.
    fn device_room(&mut self, frames: usize) -> bool {
        let _ = frames;
        false
    }
    /// A new TCP socket.
    fn tcp_socket(&mut self, options: &TcpOptions) -> usize;
    /// LISTEN on `port`.
    ///
    /// # Errors
    ///
    /// The stack's refusal, as text.
    fn tcp_listen(&mut self, socket: usize, port: u16) -> Result<(), String>;
    /// OPEN toward `remote` from `local_port`.
    ///
    /// # Errors
    ///
    /// The stack's refusal, as text.
    fn tcp_connect(
        &mut self,
        socket: usize,
        remote: SocketAddr,
        local_port: u16,
    ) -> Result<(), String>;
    /// SEND: how many octets the buffer took.
    fn tcp_send(&mut self, socket: usize, data: &[u8]) -> usize;
    /// RECEIVE into `buffer`.
    fn tcp_recv(&mut self, socket: usize, buffer: &mut [u8]) -> Received;
    /// CLOSE.
    fn tcp_close(&mut self, socket: usize);
    /// ABORT.
    fn tcp_abort(&mut self, socket: usize);
    /// Changes a setting of a socket in any state; gives whether the stack
    /// has it per socket (a stack that fixes it at build time says no).
    fn tcp_set(&mut self, socket: usize, setting: TcpSetting) -> bool {
        let _ = (socket, setting);
        false
    }
    /// The connection state.
    fn tcp_state(&self, socket: usize) -> TcpState;
    /// Octets queued and not yet acknowledged.
    fn tcp_send_queue(&self, socket: usize) -> usize;
    /// Octets SEND queued that went, unsent, with a connection the stack
    /// returned to LISTEN, since the last call (a stack that queues no data
    /// before ESTABLISHED has none).
    fn tcp_abandoned(&mut self, socket: usize) -> u64 {
        let _ = socket;
        0
    }
    /// A UDP socket bound to `port`.
    fn udp_socket(&mut self, port: u16) -> usize;
    /// Queues a datagram.
    ///
    /// # Errors
    ///
    /// The stack's refusal, as text.
    fn udp_send(&mut self, socket: usize, data: &[u8], to: SocketAddr) -> Result<(), String>;
    /// A received datagram and its sender.
    fn udp_recv(&mut self, socket: usize) -> Option<(Vec<u8>, SocketAddr)>;
    /// Closes `socket`. What it still has to send goes.
    fn udp_close(&mut self, socket: usize) {
        let _ = socket;
    }
    /// How many errors about its datagrams the socket was told since the last
    /// call; `None` of a stack that tells none.
    fn udp_errors(&mut self, socket: usize) -> Option<u64> {
        let _ = socket;
        None
    }
    /// Makes `routes` the only ways out of the subnet. `false` of a stack that
    /// cannot.
    fn set_routes(&mut self, routes: &[Way]) -> bool {
        let _ = routes;
        false
    }
    /// A `DHCPv4` client.
    fn dhcp_socket(&mut self) -> usize;
    /// The lease, once configured; the host takes its address and router.
    fn dhcp_lease(&mut self, socket: usize) -> Option<Lease>;
    /// A DNS client on `servers`.
    fn dns_socket(&mut self, servers: &[IpAddr]) -> usize;
    /// Starts a query for `name` (A, or AAAA when `v6`).
    ///
    /// # Errors
    ///
    /// The stack's refusal, as text.
    fn dns_query(&mut self, socket: usize, name: &str, v6: bool) -> Result<usize, String>;
    /// The query's answer so far.
    fn dns_answer(&mut self, socket: usize, query: usize) -> Answer;
}

/// A route: the addresses that start with the first `prefix` bits of `to`, by
/// the router `via`.
#[derive(Debug, Clone, Copy, PartialEq, Eq)]
pub struct Way {
    /// An address of the net it leads to.
    pub to: IpAddr,
    /// How many of its bits count.
    pub prefix: u8,
    /// The router.
    pub via: IpAddr,
}

/// Writes `tsval` into the TCP timestamps option of `frame`, when it has
/// one, and mends the TCP checksum.
pub(crate) fn stamp_tsval(frame: &mut [u8], tsval: u32) {
    use crate::dst::edge::{options, patch, tcp_at};
    let Some((t, _)) = tcp_at(frame) else {
        return;
    };
    if let Some((_, at)) = options(frame, t)
        .into_iter()
        .find(|(kind, at)| *kind == 8 && frame[at + 1] == 10)
    {
        patch(frame, t, t + 16, at + 2, &tsval.to_be_bytes());
    }
}
