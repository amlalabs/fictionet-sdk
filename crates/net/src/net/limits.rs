//! How many sockets a [`Net`](super::Net) holds, and their buffers.

use fictionet_stack::sockets::{LayoutError, SocketConfig, SocketLayout, socket_layout};

/// How many sockets a net holds and the octets of their buffers: the memory
/// it takes, fixed when it is made.
///
/// Each limit has its default until its method sets it. With the defaults a
/// TCP socket takes 195 KiB of memory and a UDP socket 132 KiB (on a 64-bit
/// machine).
///
/// ```
/// use fictionet_net::Limits;
///
/// const MAX: Limits = Limits::new()
///     .tcp_sockets(4)
///     .tcp_receive_bytes(2048)
///     .tcp_send_bytes(2048)
///     // Few pieces of out-of-order text, for a small device.
///     .tcp_early_runs(8)
///     .udp_sockets(2)
///     .udp_datagrams(4)
///     .udp_queue_bytes(2048);
/// assert!(MAX.layout().is_ok());
/// ```
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Limits {
    tcp: fictionet_layer_tcp::Config,
    udp: fictionet_layer_udp::Config,
}

impl Limits {
    /// No sockets, and the default of every other limit.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            tcp: fictionet_layer_tcp::Config {
                connections: 0,
                receive_bytes: 65_536,
                send_bytes: 65_536,
                runs: fictionet_layer_tcp::runs_for(65_536),
                early_runs: fictionet_layer_tcp::EARLY_RUNS,
                resets: fictionet_layer_tcp::RESETS,
            },
            udp: fictionet_layer_udp::Config {
                sockets: 0,
                entries: 16,
                payload_bytes: 65_536,
            },
        }
    }

    /// How many TCP sockets, listeners and connections together. The default
    /// is 0: every `listen` and `connect` answers `Full`.
    #[must_use]
    pub const fn tcp_sockets(mut self, count: usize) -> Self {
        self.tcp.connections = count;
        self
    }

    /// The octets of each TCP socket's receive buffer, all of them memory.
    /// The default is 65,536.
    #[must_use]
    pub const fn tcp_receive_bytes(mut self, bytes: usize) -> Self {
        self.tcp.receive_bytes = bytes;
        self
    }

    /// The octets of each TCP socket's send buffer. The buffer and the record
    /// of what is on its way take about twice as much memory. The default is
    /// 65,536.
    #[must_use]
    pub const fn tcp_send_bytes(mut self, bytes: usize) -> Self {
        self.tcp.send_bytes = bytes;
        self.tcp.runs = fictionet_layer_tcp::runs_for(bytes);
        self
    }

    /// How many pieces of out-of-order text each TCP socket holds, each
    /// piece 16 octets of memory. The default is 256.
    #[must_use]
    pub const fn tcp_early_runs(mut self, count: usize) -> Self {
        self.tcp.early_runs = count;
        self
    }

    /// How many resets wait to be sent, for all TCP sockets together, each
    /// 96 octets of memory. The default is 4.
    #[must_use]
    pub const fn tcp_resets(mut self, count: usize) -> Self {
        self.tcp.resets = count;
        self
    }

    /// How many UDP sockets; a closed one counts until the datagrams it
    /// queued have gone. The default is 0: every `bind_udp` answers `Full`.
    #[must_use]
    pub const fn udp_sockets(mut self, count: usize) -> Self {
        self.udp.sockets = count;
        self
    }

    /// How many datagrams each of a UDP socket's two queues holds, each 104
    /// octets of memory beside its data. The default is 16.
    #[must_use]
    pub const fn udp_datagrams(mut self, count: usize) -> Self {
        self.udp.entries = count;
        self
    }

    /// The octets of each of a UDP socket's two queues, all of them memory.
    /// The default is 65,536, which holds any datagram.
    #[must_use]
    pub const fn udp_queue_bytes(mut self, bytes: usize) -> Self {
        self.udp.payload_bytes = bytes;
        self
    }

    /// The length of each arena these limits need: what
    /// [`Builder::build_in`](super::Builder::build_in) checks its arenas
    /// against.
    ///
    /// # Errors
    ///
    /// As [`socket_layout`]: `InvalidConfig` for limits the layers refuse,
    /// `Overflow` when an arena's length does not fit a `usize`.
    pub const fn layout(&self) -> Result<SocketLayout, LayoutError> {
        socket_layout(&self.config())
    }

    /// These limits as the socket set's. The stack still gives each set a
    /// number, and every set takes this one.
    #[must_use]
    pub(crate) const fn config(&self) -> SocketConfig {
        SocketConfig {
            id: 0,
            tcp: self.tcp,
            udp: self.udp,
        }
    }
}

impl Default for Limits {
    fn default() -> Self {
        Self::new()
    }
}
