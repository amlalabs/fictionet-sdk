//! How large the memory of each socket is, and what a socket set needs of the
//! caller's memory for the limits the caller sets.
//!
//! The caller makes each arena once and hands them to the set's constructor.
//! After that only the calls of `TcpMemory` and `UdpMemory` may ask for memory.

use fictionet_layer_tcp::{BufferSizes, MAX_HALF};
use fictionet_layer_udp::QueueSizes;

/// The sizes of a TCP socket's buffers. Those you leave out keep their default.
///
/// A socket has them from the call that opens it until it has ended.
///
/// With some allocators, glibc's among them, opening and closing a socket with large
/// buffers can take tens of microseconds more than with small ones: their memory comes
/// from the operating system and goes back to it each time. Smaller buffers or another
/// allocator avoid that.
///
/// ```
/// # use fictionet_stack::sockets::TcpBuffers;
/// let small = TcpBuffers::new().receive_bytes(2048).send_bytes(2048);
/// ```
#[derive(Clone, Copy, Debug)]
#[must_use]
pub struct TcpBuffers {
    receive_bytes: usize,
    send_bytes: usize,
    /// `None` when the program named no number.
    early_runs: Option<usize>,
}

impl TcpBuffers {
    /// The default of every size.
    pub const fn new() -> Self {
        Self {
            receive_bytes: 65_536,
            send_bytes: 65_536,
            early_runs: None,
        }
    }

    /// How many received bytes the socket holds until you read them. The
    /// default is 65,536.
    ///
    /// The other side sends no more than fits, so a small buffer makes a
    /// connection over a long way slow. There is no least size.
    pub const fn receive_bytes(mut self, bytes: usize) -> Self {
        self.receive_bytes = bytes;
        self
    }

    /// How many bytes the socket holds until the other side has confirmed them.
    /// The default is 65,536, and there is no least size. It takes about three
    /// times as much memory. On a heap it takes little more than this at first, and
    /// up to three times as much with many small packets on their way.
    pub const fn send_bytes(mut self, bytes: usize) -> Self {
        self.send_bytes = bytes;
        self
    }

    /// How many separate pieces of data the socket can hold that arrived before
    /// the data in front of them. The default is 256, each 16 bytes of memory.
    /// Data beyond that is dropped, and the other side sends it again.
    ///
    /// Without a heap, a call that opens a socket takes one that holds at least
    /// `count`. A call that sets no number takes any.
    pub const fn early_runs(mut self, count: usize) -> Self {
        self.early_runs = Some(count);
        self
    }

    /// What a row for the socket has at least.
    pub(super) const fn sizes(&self) -> BufferSizes {
        BufferSizes {
            receive_bytes: self.receive_bytes,
            send_bytes: self.send_bytes,
            early_runs: match self.early_runs {
                Some(count) => count,
                None => 0,
            },
        }
    }
}

/// Written out: the comparison of two options has no translation.
impl PartialEq for TcpBuffers {
    fn eq(&self, other: &Self) -> bool {
        self.receive_bytes == other.receive_bytes
            && self.send_bytes == other.send_bytes
            && match (self.early_runs, other.early_runs) {
                (None, None) => true,
                (Some(one), Some(two)) => one == two,
                _ => false,
            }
    }
}

impl Eq for TcpBuffers {}

/// Whether TCP takes `buffers`: each is at most [`MAX_HALF`] octets long.
#[must_use]
pub const fn tcp_fits(buffers: &TcpBuffers) -> bool {
    (buffers.receive_bytes <= MAX_HALF) & (buffers.send_bytes <= MAX_HALF)
}

impl Default for TcpBuffers {
    fn default() -> Self {
        Self::new()
    }
}

/// The sizes of a UDP socket's two queues, one for the datagrams to be read and
/// one for those to be sent. Those you leave out keep their default.
///
/// ```
/// # use fictionet_stack::sockets::UdpBuffers;
/// let small = UdpBuffers::new().datagrams(4).bytes(2048);
/// ```
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
#[must_use]
pub struct UdpBuffers {
    datagrams: usize,
    bytes: usize,
}

impl UdpBuffers {
    /// The default of both sizes.
    pub const fn new() -> Self {
        Self {
            datagrams: 16,
            bytes: 65_536,
        }
    }

    /// How many datagrams the socket holds to be read, and how many to be sent.
    /// The default is 16, each 104 bytes of memory beside its data. It must be
    /// at least 1.
    ///
    /// Datagrams that arrive while the queue is full are dropped.
    pub const fn datagrams(mut self, count: usize) -> Self {
        self.datagrams = count;
        self
    }

    /// How many bytes of data the socket holds to be read, and how many to be
    /// sent. The default is 65,536, which has room for any datagram. It must be
    /// at least 1,452. A datagram's [IP options](super::UdpOptions::ip_options) take their
    /// room here too.
    ///
    /// A datagram is held in one piece. So when more than half of the queue is in
    /// use, a datagram may be dropped or refused though it would fit by the
    /// numbers.
    pub const fn bytes(mut self, bytes: usize) -> Self {
        self.bytes = bytes;
        self
    }
}

impl Default for UdpBuffers {
    fn default() -> Self {
        Self::new()
    }
}

/// The size of each queue of a socket with `buffers`.
#[must_use]
pub const fn queue_sizes(buffers: &UdpBuffers) -> QueueSizes {
    QueueSizes {
        entries: buffers.datagrams,
        payload_bytes: buffers.bytes,
    }
}

/// How many places each block of one TCP row has.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct TcpPlaces {
    /// Octets of the receive buffer.
    pub receive: usize,
    /// Octets of the send buffer.
    pub send: usize,
    /// Runs of early text.
    pub early: usize,
    /// Runs of the scoreboard.
    pub scoreboard: usize,
    /// Boundaries of sent packets.
    pub flights: usize,
}

impl TcpPlaces {
    /// The places of a row with no memory.
    pub const NONE: Self = Self {
        receive: 0,
        send: 0,
        early: 0,
        scoreboard: 0,
        flights: 0,
    };

    /// The places of a row for a socket with `buffers`.
    #[must_use]
    pub const fn of(buffers: &TcpBuffers) -> Self {
        Self {
            receive: buffers.receive_bytes,
            send: buffers.send_bytes,
            early: match buffers.early_runs {
                Some(count) => count,
                None => fictionet_layer_tcp::EARLY_RUNS,
            },
            scoreboard: fictionet_layer_tcp::runs_for(buffers.send_bytes),
            flights: fictionet_layer_tcp::flight_runs_for(buffers.send_bytes),
        }
    }

    /// The places that a row takes for a socket with `buffers` when it opens: as
    /// [`of`](Self::of), but its table of sent packets is a
    /// first one, which grows
    /// ([`Memory::more_sent`](fictionet_layer_tcp::Memory::more_sent)).
    #[must_use]
    pub const fn at_open(buffers: &TcpBuffers) -> Self {
        let mut places = Self::of(buffers);
        places.flights = fictionet_layer_tcp::first_flight_runs_for(buffers.send_bytes);
        places
    }
}

/// The limits of a socket set.
#[derive(Clone, Copy, Debug)]
pub struct SocketConfig<'a> {
    /// Tells this set's handles from another's: give each set whose handles
    /// may meet another's a distinct one.
    pub id: u32,
    /// Places for the resets the TCP layer owes.
    pub resets: usize,
    /// How many TCP sockets of each size.
    pub tcp: &'a [(usize, TcpBuffers)],
    /// How many UDP sockets of each size.
    pub udp: &'a [(usize, UdpBuffers)],
}

/// How many sockets a [`SocketConfig`] has, each one row and one entry.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct SocketLayout {
    /// TCP sockets.
    pub tcp: usize,
    /// UDP sockets.
    pub udp: usize,
}

/// Why a network can't have these limits.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LayoutError {
    /// A limit is too small or too large. `Limits` says the least of each.
    InvalidConfig,
    /// They need more memory than the machine can address.
    Overflow,
}

/// `a + b`, or `None` past `usize::MAX`.
#[must_use]
pub const fn add(a: usize, b: usize) -> Option<usize> {
    if a > usize::MAX - b {
        None
    } else {
        Some(a + b)
    }
}

/// `a * b`, or `None` past `usize::MAX`.
#[must_use]
pub const fn mul(a: usize, b: usize) -> Option<usize> {
    if (a != 0) && (b > usize::MAX / a) {
        None
    } else {
        Some(a * b)
    }
}

/// How many sockets `cfg` has.
///
/// # Errors
///
/// `InvalidConfig` for sizes the layers refuse, `Overflow` when a number does
/// not fit a `usize`.
pub const fn socket_layout(cfg: &SocketConfig<'_>) -> Result<SocketLayout, LayoutError> {
    if cfg.resets == 0 {
        return Err(LayoutError::InvalidConfig);
    }
    let tcp = match tcp_sockets(cfg.tcp) {
        Ok(count) => count,
        Err(why) => return Err(why),
    };
    let udp = match udp_sockets(cfg.udp) {
        Ok(count) => count,
        Err(why) => return Err(why),
    };
    Ok(SocketLayout { tcp, udp })
}

/// How many sockets the `groups` of TCP have, as `socket_layout` says.
const fn tcp_sockets(groups: &[(usize, TcpBuffers)]) -> Result<usize, LayoutError> {
    let (mut total, mut at) = (0, 0);
    while at < groups.len() {
        let (count, buffers) = groups[at];
        if !tcp_fits(&buffers) {
            return Err(LayoutError::InvalidConfig);
        }
        let Some(sum) = add(total, count) else {
            return Err(LayoutError::Overflow);
        };
        total = sum;
        at += 1;
    }
    Ok(total)
}

/// How many sockets the `groups` of UDP have, as `socket_layout` says.
const fn udp_sockets(groups: &[(usize, UdpBuffers)]) -> Result<usize, LayoutError> {
    let (mut total, mut at) = (0, 0);
    while at < groups.len() {
        let (count, buffers) = groups[at];
        if !queue_sizes(&buffers).fit() {
            return Err(LayoutError::InvalidConfig);
        }
        let Some(sum) = add(total, count) else {
            return Err(LayoutError::Overflow);
        };
        total = sum;
        at += 1;
    }
    Ok(total)
}
