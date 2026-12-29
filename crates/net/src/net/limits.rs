//! How many sockets a [`Net`](super::Net) has, their buffers, how many
//! neighbors its link knows, and its IP packets.

use fictionet_block::Borrowed;
use fictionet_layer_link::OWED_UP;
use fictionet_layer_link::nd::ROUTERS6;
use fictionet_stack::sockets::layout::{add, mul};
use fictionet_stack::sockets::{LayoutError, SocketConfig, SocketLayout, socket_layout};
use fictionet_stack::{message_arena, reassembly_arena};

use crate::iface::borrowed::octets;

/// The fewest neighbors of each family a network has places for, unless
/// [`Limits::neighbors`] says otherwise.
const NEIGHBORS: usize = 64;

/// The fewest places [`Limits::neighbors`] can set: the default routers keep
/// theirs, and one more is needed to find any other host.
const FEWEST_NEIGHBORS: usize = ROUTERS6 + 1;

/// The least [`Limits::packet_bytes`] can set: every link carries an IPv4
/// packet of 68 octets (RFC 791 section 3.2).
const FEWEST_PACKET_BYTES: usize = 68;

/// The fewest ICMP messages [`Limits::icmp_messages`] can set: an answer for
/// each datagram that can be in reassembly.
const FEWEST_MESSAGES: usize = fictionet_layer_ip::SLOTS;

/// How many sockets a network has, how large their buffers are, and how many
/// neighbors it knows. It sets the memory the network takes.
///
/// Say how many sockets you need: without that there are none. The buffers have
/// a size by default, with which a TCP socket takes 256 KiB and a UDP socket
/// 133 KiB (on a 64-bit machine).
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
/// assert!(MAX.try_memory_bytes().is_ok());
/// ```
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Limits {
    tcp: fictionet_layer_tcp::Config,
    udp: fictionet_layer_udp::Config,
    neighbors: Neighbors,
    pub(super) packet_bytes: usize,
    icmp_messages: usize,
}

/// How many neighbors of each family a network knows.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Neighbors {
    /// The largest of [`NEIGHBORS`], a place for each socket, and a place for
    /// each datagram in one socket's queue.
    ForSockets,
    /// What [`Limits::neighbors`] set.
    Set(usize),
}

/// The length of each arena a network needs: [`Limits::layout`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Layout {
    /// The sockets' arenas.
    pub sockets: SocketLayout,
    /// Places for IPv4 neighbors, and as many for IPv6 ones.
    pub neighbors: usize,
    /// Places for what the link has to tell IP.
    pub link_notices: usize,
    /// Octets to put datagrams back together in.
    pub reassembly: usize,
    /// Places for ICMP messages owed.
    pub messages: usize,
    /// Octets of those messages.
    pub message_bytes: usize,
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
            neighbors: Neighbors::ForSockets,
            packet_bytes: 1500,
            icmp_messages: fictionet_layer_ip::QUEUE,
        }
    }

    /// How many TCP sockets there are. The default is 0.
    ///
    /// Each listener takes one, and each connection takes one until it has
    /// ended, also after [`Net::close`](super::Net::close). That can be four minutes later, if
    /// your side closed first. When all are taken, `listen` and `connect` answer `Full`.
    #[must_use]
    pub const fn tcp_sockets(mut self, count: usize) -> Self {
        self.tcp.connections = count;
        self
    }

    /// How many received bytes each TCP socket holds until you read them. The
    /// default is 65,536.
    ///
    /// The other side sends no more than fits, so a small buffer makes a
    /// connection over a long way slow. There is no least size.
    #[must_use]
    pub const fn tcp_receive_bytes(mut self, bytes: usize) -> Self {
        self.tcp.receive_bytes = bytes;
        self
    }

    /// How many bytes each TCP socket holds until the other side has confirmed
    /// them. The default is 65,536, and there is no least size. It takes about three times as much memory.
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

    /// How many UDP sockets there is memory for from the start. The default is 0.
    ///
    /// A closed socket counts until the datagrams it still had to send have
    /// gone. When all are taken, `bind_udp` asks the allocator for one more. In an
    /// array of yours ([`build_in`](crate::Builder::build_in)) it answers `Full`.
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

    /// How many neighbors on the link the network knows at once, `count` of
    /// IPv4 and `count` of IPv6, together 240 octets of memory for each. The
    /// default is the largest of 64, `tcp_sockets + udp_sockets` and
    /// `udp_datagrams`. Set it when the sockets together talk to more hosts on
    /// the link than that. A `count` set here is taken as it is. The number does not
    /// grow when more UDP sockets are opened than `udp_sockets`.
    ///
    /// The least `count` is 3; a smaller one has no layout. The network keeps
    /// the places of its two IPv6 default routers, and without one more it
    /// could reach no other IPv6 host on the link.
    ///
    /// A network that talks to more hosts than it has places for still
    /// reaches all of them, but slowly: a new host takes the place of
    /// another, which is looked up again before the next packet to it, and a
    /// place changes hands at most once a second.
    #[must_use]
    pub const fn neighbors(mut self, count: usize) -> Self {
        self.neighbors = Neighbors::Set(count);
        self
    }

    /// The largest IP packet that the network sends, in bytes, where its device
    /// takes as much. The default is 1500, which is what most Ethernet carries. It must
    /// be at least 68, and above 65,535 it only takes more memory.
    ///
    /// Set it for a device with jumbo frames:
    /// [the guide](crate::guide::devices#large-packets) has a program. The memory for it
    /// is about four times this number to put packets back together in, and once for each of
    /// the [`icmp_messages`](Self::icmp_messages).
    #[must_use]
    pub const fn packet_bytes(mut self, bytes: usize) -> Self {
        self.packet_bytes = bytes;
        self
    }

    /// How many ICMP messages, such as answers to pings, the network keeps until
    /// they can be sent. The default is 16, each 1568 bytes of memory with packets of up
    /// to 1500 bytes. It must be at least 4.
    ///
    /// Answers wait when the hardware address of the other machine is not known yet, or
    /// when the device is full. While all places are taken, a `ping` gets no answer.
    #[must_use]
    pub const fn icmp_messages(mut self, count: usize) -> Self {
        self.icmp_messages = count;
        self
    }

    /// Whether [`Self::neighbors`] set fewer than [`FEWEST_NEIGHBORS`].
    const fn too_few_neighbors(&self) -> bool {
        if let Neighbors::Set(count) = self.neighbors {
            return count < FEWEST_NEIGHBORS;
        }
        false
    }

    /// The places for neighbors of each family, `None` when the count does
    /// not fit a `usize`.
    const fn neighbor_places(&self) -> Option<usize> {
        if let Neighbors::Set(count) = self.neighbors {
            return Some(count);
        }
        let Some(mut places) = add(self.tcp.connections, self.udp.sockets) else {
            return None;
        };
        if places < self.udp.entries {
            places = self.udp.entries;
        }
        if places < NEIGHBORS {
            places = NEIGHBORS;
        }
        Some(places)
    }

    /// How many bytes of memory [`Builder::build_in`](crate::Builder::build_in) needs for
    /// these limits, wherever they lie.
    ///
    /// They are for the sockets, for the link's neighbors and what it has to tell IP, and
    /// for IP's packets: those it puts back together and the ICMP messages it keeps.
    ///
    /// # Panics
    ///
    /// When [`try_memory_bytes`](Self::try_memory_bytes) gives an error. In a constant that
    /// is an error of the compiler.
    #[must_use]
    #[expect(clippy::panic, reason = "in a constant the compiler tells it")]
    pub const fn memory_bytes(&self) -> usize {
        match self.try_memory_bytes() {
            Ok(bytes) => bytes,
            Err(LayoutError::InvalidConfig) => panic!("a limit is too small or too large"),
            Err(LayoutError::Overflow) => panic!("the limits need more memory than there can be"),
        }
    }

    /// As [`memory_bytes`](Self::memory_bytes), for limits chosen while the program runs.
    ///
    /// # Errors
    ///
    /// - [`LayoutError::InvalidConfig`]: a limit is under the least value its
    ///   method names, or a TCP buffer is above half of `usize::MAX`. The UDP
    ///   limits count even with no UDP socket.
    /// - [`LayoutError::Overflow`]: the size does not fit a `usize`.
    pub const fn try_memory_bytes(&self) -> Result<usize, LayoutError> {
        match self.layout() {
            Ok(need) => octets::<Borrowed<'_>>(&self.config(), &need),
            Err(e) => Err(e),
        }
    }

    /// The length of each part of the memory.
    pub(crate) const fn layout(&self) -> Result<Layout, LayoutError> {
        if self.too_few_neighbors()
            || self.packet_bytes < FEWEST_PACKET_BYTES
            || self.icmp_messages < FEWEST_MESSAGES
        {
            return Err(LayoutError::InvalidConfig);
        }
        let sockets = match socket_layout(&self.config()) {
            Ok(sockets) => sockets,
            Err(e) => return Err(e),
        };
        let Some(neighbors) = self.neighbor_places() else {
            return Err(LayoutError::Overflow);
        };
        // One notice for each neighbor that does not answer, beside the rest.
        let Some(failures) = mul(neighbors, 2) else {
            return Err(LayoutError::Overflow);
        };
        let Some(link_notices) = add(OWED_UP, failures) else {
            return Err(LayoutError::Overflow);
        };
        let reassembly = reassembly_arena(self.packet_bytes);
        let message_bytes = message_arena(self.packet_bytes, self.icmp_messages);
        if (reassembly == usize::MAX) | (message_bytes == usize::MAX) {
            return Err(LayoutError::Overflow);
        }
        Ok(Layout {
            sockets,
            neighbors,
            link_notices,
            reassembly,
            messages: self.icmp_messages,
            message_bytes,
        })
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

#[cfg(test)]
mod tests;
