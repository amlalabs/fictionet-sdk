//! How many sockets a [`Net`](super::Net) holds, and their buffers.

use fictionet_stack::sockets::{LayoutError, SocketConfig, SocketLayout, socket_layout};

/// How many TCP connections and UDP sockets a net holds, and the octets of
/// their buffers: the memory it takes, fixed when it is made.
///
/// [`Limits::new`] holds none of either. [`Limits::tcp`] and
/// [`Limits::udp`] set the counts and sizes most programs set; the fields
/// hold the rest, for tuning.
///
/// ```
/// use fictionet_net::Limits;
///
/// const MAX: Limits = {
///     let mut limits = Limits::new().tcp(4, 2048, 2048).udp(2, 4, 2048);
///     // Fewer runs of out-of-order text held per connection, for a small
///     // device.
///     limits.tcp.early_runs = 8;
///     limits
/// };
/// assert!(MAX.layout().is_ok());
/// ```
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Limits {
    /// The TCP layer's limits; zero connections for no TCP sockets.
    pub tcp: fictionet_layer_tcp::Config,
    /// The UDP layer's limits; zero sockets for no UDP sockets.
    pub udp: fictionet_layer_udp::Config,
}

impl Limits {
    /// No TCP connections and no UDP sockets. The other fields hold
    /// values the layers take: the default early runs and ring of resets,
    /// and one UDP queue entry of `MIN_RECEIVE_BUFFER` octets.
    #[must_use]
    pub const fn new() -> Self {
        Self {
            tcp: fictionet_layer_tcp::Config {
                connections: 0,
                receive_bytes: 0,
                send_bytes: 0,
                runs: fictionet_layer_tcp::runs_for(0),
                early_runs: fictionet_layer_tcp::EARLY_RUNS,
                resets: fictionet_layer_tcp::RESETS,
            },
            udp: fictionet_layer_udp::Config {
                sockets: 0,
                entries: 1,
                payload_bytes: fictionet_layer_udp::MIN_RECEIVE_BUFFER,
            },
        }
    }

    /// `connections` TCP connections, each with a receive buffer of
    /// `receive_bytes` octets and a send buffer of `send_bytes`, and a
    /// scoreboard sized for the send buffer.
    #[must_use]
    pub const fn tcp(
        mut self,
        connections: usize,
        receive_bytes: usize,
        send_bytes: usize,
    ) -> Self {
        self.tcp.connections = connections;
        self.tcp.receive_bytes = receive_bytes;
        self.tcp.send_bytes = send_bytes;
        self.tcp.runs = fictionet_layer_tcp::runs_for(send_bytes);
        self
    }

    /// `sockets` UDP sockets (a closed one counts until the datagrams it
    /// queued have gone), each queue holding `entries` datagrams in
    /// `payload_bytes` octets.
    #[must_use]
    pub const fn udp(mut self, sockets: usize, entries: usize, payload_bytes: usize) -> Self {
        self.udp.sockets = sockets;
        self.udp.entries = entries;
        self.udp.payload_bytes = payload_bytes;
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
