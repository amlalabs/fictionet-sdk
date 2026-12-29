//! How many sockets a [`Net`](super::Net) has, and their buffers.

use fictionet_stack::sockets::{LayoutError, SocketConfig, SocketLayout, socket_layout};

/// How many sockets a network has, and how large their buffers are. It sets
/// the memory the network takes.
///
/// Say how many sockets you need: without that there are none. The buffers have
/// a size by default, with which a TCP socket takes 195 KiB and a UDP socket
/// 132 KiB (on a 64-bit machine).
///
/// All TCP sockets of a network have the same buffers, and so have all UDP
/// sockets.
///
/// ```
/// use fictionet_net::Limits;
///
/// const MAX: Limits = Limits::new()
///     .tcp_sockets(4)
///     .tcp_receive_bytes(2048)
///     .tcp_send_bytes(2048)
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
    /// No sockets yet, and the default size of every buffer.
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

    /// How many TCP sockets there are. The default is 0.
    ///
    /// Each listener takes one, and each connection takes one until it has
    /// ended, also after [`Net::close`](super::Net::close). When all are taken,
    /// `listen` and `connect` answer `Full`.
    #[must_use]
    pub const fn tcp_sockets(mut self, count: usize) -> Self {
        self.tcp.connections = count;
        self
    }

    /// How many received bytes each TCP socket holds until you read them. The
    /// default is 65,536.
    ///
    /// The other side sends no more than fits, so a small buffer makes a
    /// connection over a long way slow.
    #[must_use]
    pub const fn tcp_receive_bytes(mut self, bytes: usize) -> Self {
        self.tcp.receive_bytes = bytes;
        self
    }

    /// How many bytes each TCP socket holds until the other side has confirmed
    /// them. The default is 65,536. It takes about twice as much memory.
    #[must_use]
    pub const fn tcp_send_bytes(mut self, bytes: usize) -> Self {
        self.tcp.send_bytes = bytes;
        self.tcp.runs = fictionet_layer_tcp::runs_for(bytes);
        self
    }

    /// How many separate pieces of data each TCP socket can hold that arrived
    /// before the data in front of them. The default is 256, each 16 bytes of
    /// memory. Data beyond that is dropped, and the other side sends it again.
    #[must_use]
    pub const fn tcp_early_runs(mut self, count: usize) -> Self {
        self.tcp.early_runs = count;
        self
    }

    /// How many clients can be refused between two polls, for all TCP sockets
    /// together. The default is 4, each 96 bytes of memory. It must be at least 1.
    ///
    /// A client is refused when it asks for a port that is not open, or for one whose
    /// listener is busy. Those beyond the limit get no answer and ask again a little
    /// later. [`Net::abort`](super::Net::abort) does not count.
    #[must_use]
    pub const fn tcp_resets(mut self, count: usize) -> Self {
        self.tcp.resets = count;
        self
    }

    /// How many UDP sockets there are. The default is 0.
    ///
    /// A closed socket counts until the datagrams it still had to send have
    /// gone. When all are taken, `bind_udp` answers `Full`.
    #[must_use]
    pub const fn udp_sockets(mut self, count: usize) -> Self {
        self.udp.sockets = count;
        self
    }

    /// How many datagrams each UDP socket holds to be read, and how many to be
    /// sent. The default is 16, each 104 bytes of memory beside its data. It
    /// must be at least 1.
    ///
    /// Datagrams that arrive while the queue is full are dropped.
    #[must_use]
    pub const fn udp_datagrams(mut self, count: usize) -> Self {
        self.udp.entries = count;
        self
    }

    /// How many bytes of data each UDP socket holds to be read, and how many to
    /// be sent. The default is 65,536, which has room for any datagram. It must
    /// be at least 1,452.
    ///
    /// A datagram is held in one piece. So when more than half of the queue is in
    /// use, a datagram may be dropped or refused though it would fit by the
    /// numbers.
    #[must_use]
    pub const fn udp_queue_bytes(mut self, bytes: usize) -> Self {
        self.udp.payload_bytes = bytes;
        self
    }

    /// How much memory these limits need, part by part. Use it to check limits
    /// before a network is made, also when you compile.
    ///
    /// ```
    /// use fictionet_net::Limits;
    ///
    /// const LIMITS: Limits = Limits::new().tcp_sockets(4).tcp_receive_bytes(4096);
    /// // Wrong limits are an error of the compiler here, not of the running program.
    /// const _: () = assert!(LIMITS.layout().is_ok());
    /// ```
    ///
    /// # Errors
    ///
    /// - [`LayoutError::InvalidConfig`]: a limit is under the least value its
    ///   method names, or a TCP buffer is above half of `usize::MAX`. The UDP
    ///   limits count even with no UDP socket.
    /// - [`LayoutError::Overflow`]: the size does not fit a `usize`.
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
