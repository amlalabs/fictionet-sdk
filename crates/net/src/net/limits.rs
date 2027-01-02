//! How many sockets of each size a [`Net`](super::Net) in memory you lend has,
//! how many neighbors its link knows, and its IP packets.

use fictionet_block::Borrowed;
use fictionet_layer_ip::SLOTS;
use fictionet_layer_link::OWED_UP;
use fictionet_layer_link::nd::ROUTERS6;
use fictionet_stack::sockets::layout::{add, mul};
use fictionet_stack::sockets::{
    LayoutError, SocketConfig, SocketLayout, TcpBuffers, UdpBuffers, queue_sizes, socket_layout,
};
use fictionet_stack::{first_message_arena, message_arena, reassembly_arena};

use crate::iface::octets;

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
const FEWEST_MESSAGES: usize = SLOTS;

/// How many ICMP messages a network keeps, unless [`Limits::icmp_messages`]
/// says otherwise.
#[cfg(not(feature = "small"))]
const MESSAGES: usize = fictionet_layer_ip::QUEUE;
#[cfg(feature = "small")]
const MESSAGES: usize = FEWEST_MESSAGES;

/// How many sockets of each size a network without a heap has, how many
/// neighbors it knows, and its IP packets. It sets the memory the network takes:
/// [`Builder::build_in`](crate::Builder::build_in).
///
/// Sockets come in groups: so many with buffers of this size. There are no
/// others, so a call that opens one answers `Full` when all that are large enough
/// are taken. Large enough is one whose buffers are both at least as large as it
/// asks. A TCP socket must also hold as many pieces of early data, if the call sets a
/// number ([`TcpBuffers::early_runs`]). Of those that are free it takes the one with
/// the fewest bytes, then with the fewest pieces or datagrams, and of several the
/// first in the order given here.
///
/// ```
/// use fictionet_net::Limits;
/// use fictionet_net::socket::tcp::TcpBuffers;
/// use fictionet_net::socket::udp::UdpBuffers;
///
/// const SMALL: TcpBuffers = TcpBuffers::new()
///     .receive_bytes(2048)
///     .send_bytes(2048)
///     .early_runs(8);
/// const MAX: Limits = Limits::new()
///     .tcp(&[(3, SMALL), (1, TcpBuffers::new())])
///     .udp(&[(2, UdpBuffers::new().datagrams(4).bytes(2048))]);
/// assert!(MAX.try_memory_bytes().is_ok());
/// ```
#[derive(Clone, Copy, Debug, Eq)]
#[must_use]
pub struct Limits<'a> {
    pub(super) tcp: &'a [(usize, TcpBuffers)],
    pub(super) udp: &'a [(usize, UdpBuffers)],
    pub(super) resets: usize,
    pub(super) neighbors: Neighbors,
    pub(super) packet_bytes: usize,
    pub(super) icmp_messages: usize,
}

/// How many neighbors of each family a network knows.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Neighbors {
    /// The largest of [`NEIGHBORS`], a place for each socket, and a place for
    /// each datagram in the longest queue of a socket.
    ForSockets,
    /// What `neighbors` set.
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
    /// Octets they have at first where they grow.
    pub first_message_bytes: usize,
}

impl<'a> Limits<'a> {
    /// No sockets yet, and the default of everything else.
    pub const fn new() -> Self {
        Self {
            tcp: &[],
            udp: &[],
            resets: fictionet_layer_tcp::RESETS,
            neighbors: Neighbors::ForSockets,
            packet_bytes: 1500,
            icmp_messages: MESSAGES,
        }
    }

    /// How many TCP sockets there are of each size.
    ///
    /// A listener takes as many as its backlog, and each connection takes one until
    /// it has ended, also after [`Net::close`](super::Net::close). That can be four
    /// minutes later, if your side closed first. With the default sizes one takes
    /// 256 KiB (on a 64-bit machine).
    pub const fn tcp(mut self, groups: &'a [(usize, TcpBuffers)]) -> Self {
        self.tcp = groups;
        self
    }

    /// How many UDP sockets there are of each size.
    ///
    /// A closed socket counts until the datagrams it still had to send have gone.
    /// With the default sizes one takes 133 KiB (on a 64-bit machine).
    pub const fn udp(mut self, groups: &'a [(usize, UdpBuffers)]) -> Self {
        self.udp = groups;
        self
    }

    /// How many clients can be refused between two polls, for all TCP sockets
    /// together. The default is 4, each 96 bytes of memory. It must be at least 1.
    ///
    /// A client is refused when it asks for a port that is not open, or for one whose
    /// listener is busy. Those beyond the limit get no answer and ask again a little
    /// later. [`Net::abort`](super::Net::abort) does not count.
    pub const fn tcp_resets(mut self, count: usize) -> Self {
        self.resets = count;
        self
    }

    /// How many neighbors on the link the network knows at once, `count` of
    /// IPv4 and `count` of IPv6, together 240 octets of memory for each. The
    /// default is the largest of 64, the number of sockets, and the most datagrams
    /// a UDP socket holds. Set it when the sockets together talk to more hosts on
    /// the link than that. A `count` set here is taken as it is.
    ///
    /// The least `count` is 3; a smaller one has no layout. The network keeps
    /// the places of its two IPv6 default routers, and without one more it
    /// could reach no other IPv6 host on the link.
    ///
    /// A network that talks to more hosts than it has places for still
    /// reaches all of them, but slowly: a new host takes the place of
    /// another, which is looked up again before the next packet to it, and a
    /// place changes hands at most once a second. Busy hosts share the places,
    /// so each of them waits for an answer again and again. This can cost most
    /// of the rate at which the network sends, above all with a device that
    /// takes few frames at a time. Then a host can wait for many minutes, so set
    /// at least as many places as there are hosts in use.
    pub const fn neighbors(mut self, count: usize) -> Self {
        self.neighbors = Neighbors::Set(count);
        self
    }

    /// The largest IP packet that the network sends, in bytes, where its device
    /// takes as much. The default is 1500, which is what most Ethernet carries. It must
    /// be at least 68, and above 65,535 it only takes more memory.
    ///
    /// A UDP datagram to an address of the network itself may be this long whatever the device
    /// takes, for it never reaches the device. A loopback device does carry it, and bounds it.
    ///
    /// Set it for a device with jumbo frames:
    /// [the guide](crate::guide::devices#large-packets) has a program. The memory for it
    /// is about four times this number to put packets back together in, and once for each of
    /// the [`icmp_messages`](Self::icmp_messages).
    pub const fn packet_bytes(mut self, bytes: usize) -> Self {
        self.packet_bytes = bytes;
        self
    }

    /// How many ICMP messages, such as answers to pings, the network keeps until
    /// they can be sent. The default is 16, or 4 with the feature `small`, and it must be
    /// at least 4.
    ///
    /// Each takes 1576 bytes of memory with packets of up to 1500 bytes. On a small device,
    /// set a lower number to save memory. The network keeps four more places than that, of
    /// 1336 bytes at most, to tell the senders of the packets it could not put back together:
    /// that can be four at once.
    ///
    /// Answers wait when the hardware address of the other machine is not known yet, or
    /// when the device is full. While all places are taken, a `ping` gets no answer.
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

    /// The places for neighbors of each family, for `sockets` in all; `None` when
    /// the count does not fit a `usize`.
    const fn neighbor_places(&self, sockets: &SocketLayout) -> Option<usize> {
        if let Neighbors::Set(count) = self.neighbors {
            return Some(count);
        }
        let Some(mut places) = add(sockets.tcp, sockets.udp) else {
            return None;
        };
        if places < NEIGHBORS {
            places = NEIGHBORS;
        }
        let datagrams = most_datagrams(self.udp);
        if places < datagrams {
            places = datagrams;
        }
        Some(places)
    }

    /// How many bytes of memory [`Builder::build_in`](crate::Builder::build_in) needs for
    /// these limits, wherever they lie.
    ///
    /// They are for the sockets, for the link's neighbors and what it has to tell IP, for
    /// IP's packets (those it puts back together and the ICMP messages it keeps), and for
    /// tables of a fixed size, such as the routes and the path MTUs. The network value is
    /// not in them.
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
    /// - [`LayoutError::InvalidConfig`]: a limit or a size is under the least value
    ///   its method names, or a size is above half of `usize::MAX`. Those of a group
    ///   of no sockets count too.
    /// - [`LayoutError::Overflow`]: the size does not fit a `usize`.
    ///
    /// When both are so, either may come.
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
        let Some(neighbors) = self.neighbor_places(&sockets) else {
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
        // One beside for the Time Exceeded of each datagram in reassembly.
        let Some(messages) = add(self.icmp_messages, SLOTS) else {
            return Err(LayoutError::Overflow);
        };
        let message_bytes = message_arena(self.packet_bytes, messages);
        if (reassembly == usize::MAX) | (message_bytes == usize::MAX) {
            return Err(LayoutError::Overflow);
        }
        Ok(Layout {
            sockets,
            neighbors,
            link_notices,
            reassembly,
            messages,
            message_bytes,
            first_message_bytes: first_message_arena(self.packet_bytes),
        })
    }

    /// These limits as the socket set's. The stack still gives each set a
    /// number, and every set takes this one.
    pub(crate) const fn config(&self) -> SocketConfig<'a> {
        SocketConfig {
            id: 0,
            resets: self.resets,
            tcp: self.tcp,
            udp: self.udp,
        }
    }
}

/// The most datagrams a queue of the UDP sockets of `groups` holds.
#[expect(
    clippy::indexing_slicing,
    clippy::arithmetic_side_effects,
    reason = "`at` is below the length of the groups"
)]
const fn most_datagrams(groups: &[(usize, UdpBuffers)]) -> usize {
    let (mut most, mut at) = (0, 0);
    while at < groups.len() {
        let (count, buffers) = groups[at];
        let datagrams = queue_sizes(&buffers).entries;
        if count > 0 && most < datagrams {
            most = datagrams;
        }
        at += 1;
    }
    most
}

impl PartialEq for Limits<'_> {
    fn eq(&self, other: &Self) -> bool {
        same_groups(self.tcp, other.tcp)
            && same_groups(self.udp, other.udp)
            && self.resets == other.resets
            && self.neighbors == other.neighbors
            && self.packet_bytes == other.packet_bytes
            && self.icmp_messages == other.icmp_messages
    }
}

/// The two have the same sizes, and as many sockets of each, in the same order.
/// Not derived: Aeneas has no model of how the standard library compares pairs, so
/// a derived comparison would be an axiom in the proofs.
#[expect(
    clippy::indexing_slicing,
    clippy::arithmetic_side_effects,
    reason = "`at` is below the length of both"
)]
fn same_groups<B: PartialEq>(a: &[(usize, B)], b: &[(usize, B)]) -> bool {
    if a.len() != b.len() {
        return false;
    }
    let mut at = 0;
    while at < a.len() {
        if a[at].0 != b[at].0 || a[at].1 != b[at].1 {
            return false;
        }
        at += 1;
    }
    true
}

impl Default for Limits<'_> {
    fn default() -> Self {
        Self::new()
    }
}

#[cfg(test)]
mod tests;
