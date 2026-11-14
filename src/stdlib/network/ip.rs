//! IP: sorting packets by IP version and by the protocol they carry, and
//! reading, checking and building IP headers.
//!
//! The packet helpers read and build IPv4 and IPv6 headers, `Reassembly` joins
//! fragments, and the split functions run tasks on link ends. This is a packet
//! layer, with no `Wire` or `Decode` implementation, application session, or
//! server layer. TCP and UDP are separate modules.
//!
//! Use this module to build a [machine](fictionet::stdlib#what-you-build-with-it),
//! one IP address on the simulated network. A machine's packets arrive on one
//! [`End`], all mixed together. [`split_protocols`] sorts them into
//! four new ends: TCP, UDP, ICMP and everything else. You then hand
//! each one to the code for that protocol. No protocol layer
//! knows about the others, and each sees only its own packets.
//!
//! [`prepare_split_protocols`] builds the same ends without starting
//! a task. Call [`Prepared::start`] when they are ready to forward packets,
//! or drop the driver and ends to discard the preparation.
//!
//! Here a DNS server's machine at `1.1.1.1` gets TCP and UDP on port 53:
//!
//! ```
//! # use fictionet::{Cx, End, Result};
//! # use fictionet::stdlib::network::{ip, tcp, udp};
//! # fn dns(fcx: Cx, dns_side: End) -> Result {
//! let (tcp, udp, icmp, _other) = ip::split_protocols(&fcx, dns_side);
//!
//! let tcp = tcp::endpoint(&fcx, tcp, "1.1.1.1".parse()?);
//! let mut tcp_listener = tcp.listen(53)?;
//!
//! let udp = udp::endpoint(&fcx, udp, "1.1.1.1".parse()?);
//! let mut socket = udp.bind(53)?;
//!
//! // `icmp` is an end that carries ICMP packets: answer pings on it with
//! // icmp::echo_reply, or drop it and the machine stays silent to ping.
//! # drop((tcp_listener, socket, icmp));
//! # Ok(())
//! # }
//! ```
//!
//! Each step in that wiring is an ordinary end carrying IP packets,
//! so you can put your own code between any two of them.
//!
//! Both splits start a background task and return immediately. A packet
//! sent into any of the returned ends goes out unchanged on the
//! end that was split. The task stops when the caller's
//! [region](fictionet::Cx#regions) is cancelled, when the end it splits
//! closes, or when all of the ends it returned have closed.
//!
//! # Reading and building packets
//!
//! This module is also the stdlib's one IP layer: the TCP, UDP and ICMP
//! modules, the router and `Net` all read and build packets with it, so
//! code of your own between two ends can too.
//!
//! - [`Header`] reads an IPv4 or IPv6 header with every length checked.
//!   [`Header::check`] also checks IPv6 extension headers as a host must
//!   (RFC 8200), and [`parameter_problem`] builds the answer to a packet it
//!   refuses. One walker reads the extension headers for every reader, so
//!   they all agree on the upper-layer protocol.
//! - [`checksum`] is the Internet checksum, [`transport_checksum`] adds the
//!   TCP, UDP or ICMPv6 pseudo-header, and [`set_header_checksum`] redoes an
//!   IPv4 header's. [`pseudo_header_sum`] adds only the pseudo-header when
//!   a protocol chooses its own checksum coverage.
//! - [`packet`] and [`packet_with`] put an IP header in front of a payload.
//!   [`hop`] lowers the TTL as a router does.
//!
//! ```
//! use fictionet::stdlib::network::ip::{self, Header, protocol};
//!
//! let (src, dst) = ("10.0.0.2".parse().unwrap(), "10.0.0.1".parse().unwrap());
//! let mut udp = vec![0, 1, 0, 53, 0, 8, 0, 0];
//! let sum = ip::transport_checksum(src, dst, protocol::UDP, &udp);
//! udp[6..8].copy_from_slice(&sum.to_be_bytes());
//! let packet = ip::packet(src, dst, protocol::UDP, &udp);
//!
//! let header = Header::parse(&packet).unwrap();
//! assert_eq!((header.src, header.protocol), (src, protocol::UDP));
//! assert!(ip::udp_checksum_ok(src, dst, header.payload(&packet)));
//! ```

use std::collections::{BTreeMap, BTreeSet};
use std::net::{IpAddr, Ipv4Addr, Ipv6Addr};
use std::ops::Range;
use std::task::Poll;

use fictionet::stdlib::layer::{Admit, Chunk, Driver, PacketCommand, PacketEvent};
use fictionet::stdlib::network::Transport;
use fictionet::stdlib::network::icmp;
use fictionet::stdlib::network::packet::{IpLayer, Sort};
use fictionet::time::{Duration, Instant};
use fictionet::Packet;

/// Typed IPv4 options and their standards-level wire codec.
pub use smoltcp::wire::{
    Ipv4Option, Ipv4Options, Ipv4OptionsError, Ipv4Timestamp, encode_ipv4_options,
};

/// IPv4 header options selected by a listener for its SYN-ACK.
#[derive(Clone, Debug, Default, PartialEq, Eq)]
pub struct Ipv4Reply {
    /// Options in wire order. Packet emission adds zero padding.
    pub options: Vec<Ipv4Option>,
    /// First source-route hop, when different from the peer. This changes only
    /// the IPv4 destination; the TCP pseudoheader still identifies the peer.
    pub destination: Option<Ipv4Addr>,
}

/// Read a complete IPv4 packet's options, preserving unknown and malformed
/// options. This validates header lengths and version, but not the checksum.
pub fn ipv4_options(packet: &[u8]) -> Result<Vec<Ipv4Option>, Ipv4OptionsError> {
    smoltcp::wire::Ipv4Packet::new_unchecked(packet)
        .options_iter()
        .map(Iterator::collect)
}

pub(crate) const RESERVED_RANGES: [super::route::Prefix; 8] = [
    super::route::Prefix {
        addr: IpAddr::V4(Ipv4Addr::new(198, 18, 0, 0)),
        len: 15,
    },
    super::route::Prefix {
        addr: IpAddr::V4(Ipv4Addr::new(192, 0, 2, 0)),
        len: 24,
    },
    super::route::Prefix {
        addr: IpAddr::V4(Ipv4Addr::new(198, 51, 100, 0)),
        len: 24,
    },
    super::route::Prefix {
        addr: IpAddr::V4(Ipv4Addr::new(203, 0, 113, 0)),
        len: 24,
    },
    super::route::Prefix {
        addr: IpAddr::V4(Ipv4Addr::new(100, 64, 0, 0)),
        len: 10,
    },
    super::route::Prefix {
        addr: IpAddr::V4(Ipv4Addr::new(240, 0, 0, 0)),
        len: 4,
    },
    super::route::Prefix {
        addr: IpAddr::V6(Ipv6Addr::new(0x2001, 2, 0, 0, 0, 0, 0, 0)),
        len: 48,
    },
    super::route::Prefix {
        addr: IpAddr::V6(Ipv6Addr::new(0x2001, 0xdb8, 0, 0, 0, 0, 0, 0)),
        len: 32,
    },
];

const fn block4(a: u8, b: u8, c: u8, d: u8, len: u8) -> super::route::Prefix {
    super::route::Prefix {
        addr: IpAddr::V4(Ipv4Addr::new(a, b, c, d)),
        len,
    }
}

const fn block6(segments: [u16; 8], len: u8) -> super::route::Prefix {
    let [a, b, c, d, e, f, g, h] = segments;
    super::route::Prefix {
        addr: IpAddr::V6(Ipv6Addr::new(a, b, c, d, e, f, g, h)),
        len,
    }
}

/// The IANA IPv4 and IPv6 Special-Purpose Address Registries (RFC 6890),
/// read on 2026-11-01: each block and whether its addresses are globally
/// reachable. The most specific block holding an address decides. Blocks
/// the registry gives no answer for (Teredo, 6to4, and the deprecated
/// 6to4 relay and ORCHID blocks) count as not reachable.
pub(crate) const SPECIAL_PURPOSE: [(super::route::Prefix, bool); 50] = [
    (block4(0, 0, 0, 0, 8), false),
    (block4(10, 0, 0, 0, 8), false),
    (block4(100, 64, 0, 0, 10), false),
    (block4(127, 0, 0, 0, 8), false),
    (block4(169, 254, 0, 0, 16), false),
    (block4(172, 16, 0, 0, 12), false),
    (block4(192, 0, 0, 0, 24), false),
    (block4(192, 0, 0, 9, 32), true),
    (block4(192, 0, 0, 10, 32), true),
    (block4(192, 0, 2, 0, 24), false),
    (block4(192, 31, 196, 0, 24), true),
    (block4(192, 52, 193, 0, 24), true),
    (block4(192, 88, 99, 0, 24), false),
    (block4(192, 168, 0, 0, 16), false),
    (block4(192, 175, 48, 0, 24), true),
    (block4(198, 18, 0, 0, 15), false),
    (block4(198, 51, 100, 0, 24), false),
    (block4(203, 0, 113, 0, 24), false),
    (block4(240, 0, 0, 0, 4), false),
    (block4(255, 255, 255, 255, 32), false),
    (block6([0, 0, 0, 0, 0, 0, 0, 1], 128), false),
    (block6([0, 0, 0, 0, 0, 0, 0, 0], 128), false),
    (block6([0, 0, 0, 0, 0, 0xffff, 0, 0], 96), false),
    (block6([0x64, 0xff9b, 0, 0, 0, 0, 0, 0], 96), true),
    (block6([0x64, 0xff9b, 1, 0, 0, 0, 0, 0], 48), false),
    (block6([0x100, 0, 0, 0, 0, 0, 0, 0], 64), false),
    (block6([0x100, 0, 0, 1, 0, 0, 0, 0], 64), false),
    (block6([0x2001, 0, 0, 0, 0, 0, 0, 0], 23), false),
    (block6([0x2001, 0, 0, 0, 0, 0, 0, 0], 32), false),
    (block6([0x2001, 1, 0, 0, 0, 0, 0, 1], 128), true),
    (block6([0x2001, 1, 0, 0, 0, 0, 0, 2], 128), true),
    (block6([0x2001, 1, 0, 0, 0, 0, 0, 3], 128), true),
    (block6([0x2001, 2, 0, 0, 0, 0, 0, 0], 48), false),
    (block6([0x2001, 3, 0, 0, 0, 0, 0, 0], 32), true),
    (block6([0x2001, 4, 0x112, 0, 0, 0, 0, 0], 48), true),
    (block6([0x2001, 0x10, 0, 0, 0, 0, 0, 0], 28), false),
    (block6([0x2001, 0x20, 0, 0, 0, 0, 0, 0], 28), true),
    (block6([0x2001, 0x30, 0, 0, 0, 0, 0, 0], 28), true),
    (block6([0x2001, 0xdb8, 0, 0, 0, 0, 0, 0], 32), false),
    (block6([0x2002, 0, 0, 0, 0, 0, 0, 0], 16), false),
    (block6([0x2620, 0x4f, 0x8000, 0, 0, 0, 0, 0], 48), true),
    (block6([0x3fff, 0, 0, 0, 0, 0, 0, 0], 20), false),
    (block6([0x5f00, 0, 0, 0, 0, 0, 0, 0], 16), false),
    (block6([0xfc00, 0, 0, 0, 0, 0, 0, 0], 7), false),
    (block6([0xfe80, 0, 0, 0, 0, 0, 0, 0], 10), false),
    // Not in the registries, and no host's unicast address: multicast
    // (RFC 5771, RFC 4291 §2.7) and the rest of the IPv6 space outside
    // global unicast (RFC 4291 §2.4).
    (block4(224, 0, 0, 0, 4), false),
    (block6([0xff00, 0, 0, 0, 0, 0, 0, 0], 8), false),
    (block6([0, 0, 0, 0, 0, 0, 0, 0], 3), false),
    (block6([0x4000, 0, 0, 0, 0, 0, 0, 0], 2), false),
    (block6([0x8000, 0, 0, 0, 0, 0, 0, 0], 1), false),
];

/// Whether an address is in benchmarking, documentation, shared address
/// space or IPv4 future-use space, including IPv6 benchmarking and
/// documentation ranges. These ranges are excluded even on a guest's LAN.
/// Private, loopback, link-local and unique local addresses are allowed.
/// IPv4-mapped addresses use IPv4 rules.
pub fn reserved_address(address: IpAddr) -> bool {
    let address = unmapped(address);
    RESERVED_RANGES.iter().any(|range| range.contains(address))
}

/// Whether an address is one no host on the public internet can have, by
/// the IANA special-purpose registries (RFC 6890): the most specific block
/// holding it is not globally reachable. That takes in the ranges of
/// [`reserved_address`], private, loopback, link-local and unique local
/// space, multicast, and IPv6 outside global unicast. IPv4-mapped
/// addresses use IPv4 rules, and so do addresses under the NAT64
/// Well-Known Prefix, 64:ff9b::/96, which never stands for a non-global
/// IPv4 address (RFC 6052 §3.1).
pub fn non_public_address(address: IpAddr) -> bool {
    let address = match unmapped(address) {
        IpAddr::V6(a) if a.segments()[..6] == [0x64, 0xff9b, 0, 0, 0, 0] => {
            IpAddr::V4(Ipv4Addr::from_bits(a.to_bits() as u32))
        }
        address => address,
    };
    SPECIAL_PURPOSE
        .iter()
        .filter(|(block, _)| block.contains(address))
        .max_by_key(|(block, _)| block.len)
        .is_some_and(|(_, reachable)| !reachable)
}

fn unmapped(address: IpAddr) -> IpAddr {
    match address {
        IpAddr::V6(a) => a.to_ipv4_mapped().map(IpAddr::V4).unwrap_or(address),
        _ => address,
    }
}

/// How long an unfinished IPv4 packet waits for its fragments, as Linux's
/// `ipfrag_time`.
const V4_TIMEOUT: Duration = Duration::from_secs(30);
/// How long an unfinished IPv6 packet waits (RFC 8200, section 4.5).
const V6_TIMEOUT: Duration = Duration::from_secs(60);
/// At most this many bytes of fragments wait at any one time, counting
/// [`PIECE_COST`], [`PARTIAL_COST`] and [`EXPIRED_COST`] for the
/// bookkeeping.
const MAX_WAITING: usize = 4 << 20;
/// What one waiting fragment costs beyond its data: its share of its
/// packet's `BTreeMap` of pieces ([`tree_entry`]). Counted so that a flood
/// of tiny fragments hits the cap as soon as large ones would.
const PIECE_COST: usize = 96;
/// What one unfinished packet costs beyond its fragments: its share of the
/// map of packets and of the deadlines, and the first two nodes of its
/// map of pieces ([`tree_root`]).
const PARTIAL_COST: usize = 1536;
/// What a first fragment kept for its answer costs beyond its bytes: its
/// share of the map that keeps them.
const EXPIRED_COST: usize = 384;

// Each cost covers what it counts, at most. A kept first fragment counts
// its bytes as it came, the fragment header included: never more than its
// packet counted, the fragment's data, PIECE_COST and PARTIAL_COST.
const _: () = {
    assert!(PIECE_COST >= tree_entry(size_of::<(usize, Vec<u8>)>()));
    assert!(
        PARTIAL_COST
            >= tree_entry(size_of::<(Key, Partial)>())
                + tree_entry(size_of::<(Instant, Key)>())
                + tree_root(size_of::<(usize, Vec<u8>)>())
    );
    assert!(EXPIRED_COST >= tree_entry(size_of::<((Instant, Key), First)>()));
    assert!(EXPIRED_COST + 8 <= PARTIAL_COST + PIECE_COST);
};

/// The most bytes a node of std's `BTreeMap` with entries of `kv` bytes
/// takes: a parent pointer, two `u16`s and room for eleven entries (its
/// `CAPACITY`), padded.
const fn tree_leaf(kv: usize) -> usize {
    16 + 11 * kv
}

/// The same for an inner node, with its twelve edges.
const fn tree_inner(kv: usize) -> usize {
    tree_leaf(kv) + 12 * size_of::<usize>()
}

/// What a `BTreeMap` takes besides its entries' shares: a leaf and an
/// inner node. A tree of up to eleven entries is one leaf; past that the
/// root is an inner node.
const fn tree_root(kv: usize) -> usize {
    tree_leaf(kv) + tree_inner(kv)
}

/// Each entry's share of the rest of a `BTreeMap`, rounded up. Every node
/// but the root holds at least five entries (`MIN_LEN`), so a tree of `n`
/// entries has at most `n / 5` leaves, and every inner node but the root
/// at least six children, so at most `(n / 5 + 3) / 5` inner nodes: at
/// most `tree_root(kv)` and `n` times this in all.
const fn tree_entry(kv: usize) -> usize {
    tree_leaf(kv) / 5 + tree_inner(kv) / 25 + 2
}

/// Which packet a fragment belongs to.
#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord, Hash)]
enum Key {
    V4 {
        src: Ipv4Addr,
        dst: Ipv4Addr,
        id: u16,
        proto: u8,
    },
    V6 {
        src: Ipv6Addr,
        dst: Ipv6Addr,
        id: u32,
    },
}

/// One packet being put back together, or dropped.
struct Partial {
    /// The packet was dropped for a bad fragment ([`Reassembly::kill`]).
    /// It stays, with no fragments, until it expires, so that its later
    /// fragments are dropped too.
    dead: bool,
    /// From the first fragment: the headers that go in front of the data.
    /// For IPv6, the "next header" byte that named the fragment header
    /// already names what the fragment header named.
    header: Option<Vec<u8>>,
    /// From an IPv6 first fragment, with `header`: where the "next header"
    /// byte that named the fragment header is, and the fragment header, so
    /// that the first fragment can be quoted as it came
    /// ([`Reassembly::take_expired`]).
    frag6: Option<(usize, [u8; 8])>,
    /// Data by offset. Never overlapping.
    pieces: BTreeMap<usize, Vec<u8>>,
    /// The length of the data, once the last fragment has arrived.
    total: Option<usize>,
    /// Data bytes in `pieces`. Pieces never overlap and never pass
    /// `total`, so the packet is whole when this reaches `total`.
    have: usize,
    /// Bytes counted against [`MAX_WAITING`] for this packet.
    size: usize,
    expires: Instant,
}

/// Fragment reassembly, for the [`IpLayer`] that [`split_protocols`] runs on
/// and for each sandbox's filter in
/// [`net::Net`](fictionet::stdlib::world::net::Net).
///
/// Every step costs at most a logarithm of the number of unfinished
/// packets, since the agent decides how many there are. At most 4 MiB of
/// fragments wait at once; past that, the packets that expire soonest are
/// dropped. IPv4 packets wait at most 30 seconds, IPv6 packets 60.
///
/// A packet whose time runs out after its first fragment came is answered
/// with ICMP Time Exceeded, code 1 (RFC 1122 section 3.3.2; RFC 8200
/// section 4.5 for IPv6): its first fragment, as it came, waits in
/// [`take_expired`](Reassembly::take_expired) for the caller to answer
/// ([`reassembly_time_exceeded`]). It counts against the 4 MiB until
/// taken; it is never bigger than what its packet counted.
///
/// What is counted is what is held: every fragment's bytes, every map's
/// nodes and every kept first fragment, at most, so that the memory held
/// at any moment, a step's included, stays within
/// [`MOST_HELD`](Reassembly::MOST_HELD). Room is made before a fragment is
/// copied in, and the maps are `BTreeMap`s, whose nodes come and go with
/// their entries, so nothing grows past what is counted, not even for a
/// moment.
pub struct Reassembly {
    partial: BTreeMap<Key, Partial>,
    /// Every unfinished packet by when it expires, soonest first.
    by_expiry: BTreeSet<(Instant, Key)>,
    /// The first fragments of the packets that timed out, by when they
    /// timed out, oldest first.
    expired: BTreeMap<(Instant, Key), First>,
    /// The bytes counted against `limit`.
    size: usize,
    /// [`MAX_WAITING`], or less in a proof.
    limit: usize,
    /// Covers retained vector allocations and conservative tree-node storage.
    charge: fictionet::Charge,
}

impl fictionet_buf::Audit for Reassembly {
    fn audit(&self, held: &mut fictionet_buf::Held) {
        held.charge(&self.charge);
    }
}

impl Default for Reassembly {
    fn default() -> Reassembly {
        Self::new(fictionet::Budget::unlimited())
    }
}

impl Reassembly {
    /// Reassembles packets with storage admitted by `budget` before allocation.
    pub fn new(budget: fictionet::Budget) -> Self {
        Self {
            partial: BTreeMap::new(),
            by_expiry: BTreeSet::new(),
            expired: BTreeMap::new(),
            size: 0,
            limit: MAX_WAITING,
            charge: fictionet::Charge::nothing(&budget),
        }
    }

    fn reserve(&mut self, added: usize) -> bool {
        self.charge.grow_to(self.size + added + Self::ROOTS)
    }

    /// Releases payment only after the corresponding allocations have gone.
    fn settle(&mut self) {
        if self.size == 0 {
            self.partial = BTreeMap::new();
            self.by_expiry = BTreeSet::new();
            self.expired = BTreeMap::new();
        }
        self.charge
            .shrink_to(self.size + if self.size == 0 { 0 } else { Self::ROOTS });
    }

    fn answer(&self, packet: &[u8], make: impl FnOnce() -> Option<Packet>) -> Option<Chunk> {
        let header = Header::parse(packet)?;
        let head = header_len(header.src);
        let quote = header
            .payload
            .end
            .min(if head == 20 { 576 - 28 } else { 1280 - 48 });
        let output = self.charge.budget().charge(head + 8 + quote)?;
        let temporary = self.charge.budget().charge(8 + quote)?;
        let packet = make()?;
        drop(temporary);
        Chunk::paid(packet.into_vec(), output).ok()
    }

    /// Builds an ICMP timeout answer, reserving its storage before allocation.
    /// Returns none when the packet cannot be answered or the budget is full.
    pub fn expired_answer(&self, first: &[u8]) -> Option<Chunk> {
        self.answer(first, || reassembly_time_exceeded(first))
    }
}

/// The first fragment of a packet that timed out, kept in the parts its
/// packet kept, with nothing copied: its headers (for IPv6, with the
/// "next header" byte that named the fragment header naming what it
/// named), the fragment header of an IPv6 one and where the byte that
/// named it is, and its data.
struct First {
    header: Vec<u8>,
    frag6: Option<(usize, [u8; 8])>,
    data: Vec<u8>,
}

impl First {
    /// Its bytes as it came.
    fn len(&self) -> usize {
        self.header.len() + self.frag6.map_or(0, |_| 8) + self.data.len()
    }

    /// The fragment as it came, in one allocation of its length.
    fn rebuild(&self) -> Vec<u8> {
        let mut first = Vec::with_capacity(self.len());
        first.extend_from_slice(&self.header);
        if let Some((next_at, frag)) = self.frag6 {
            first[next_at] = protocol::FRAGMENT;
            first.extend_from_slice(&frag);
        }
        first.extend_from_slice(&self.data);
        first
    }
}

impl Reassembly {
    const ROOTS: usize = tree_root(size_of::<(Key, Partial)>())
        + tree_root(size_of::<(Instant, Key)>())
        + tree_root(size_of::<((Instant, Key), First)>());
    /// The retained fragment quota plus the roots of its three maps.
    /// Output packets carry separate payments while handed onward.
    pub const MOST_HELD: usize = MAX_WAITING + Self::ROOTS;
}

/// What [`Reassembly::push`] made of a packet.
#[derive(Debug)]
pub enum Intake {
    /// A whole packet. An IPv6 packet's extension headers are checked and
    /// taken out.
    Whole(Chunk),
    /// A fragment, waiting for the rest of its packet.
    Waiting,
    /// A fragment discarded because it cannot form a valid packet.
    Discarded,
    /// A packet dropped for its IPv6 extension headers: the packet, and the
    /// ICMPv6 "parameter problem" its destination sends back to its source,
    /// if RFC 8200 asks for one.
    Refused {
        /// The packet that was refused.
        packet: Chunk,
        /// The ICMPv6 "parameter problem" to send back, if any.
        answer: Option<Chunk>,
    },
}

/// One fragment, read from a packet.
struct Arrived<'a> {
    key: Key,
    offset: usize,
    more: bool,
    data: &'a [u8],
    /// The headers in front of the data, if this is the first fragment.
    header: Option<Head<'a>>,
    /// See [`Partial::frag6`].
    frag6: Option<(usize, [u8; 8])>,
    timeout: Duration,
}

/// A first fragment's headers in the packet, read but not copied: copied
/// only where they are kept, after room is made for them.
#[derive(Clone, Copy)]
struct Head<'a> {
    bytes: &'a [u8],
    /// For IPv6: where the "next header" byte that named the fragment
    /// header is, and what the fragment header named, which it names in
    /// the headers kept.
    next: Option<(usize, u8)>,
}

impl Head<'_> {
    fn len(&self) -> usize {
        self.bytes.len()
    }

    /// The headers as they are kept.
    fn to_vec(self) -> Vec<u8> {
        let mut header = self.bytes.to_vec();
        if let Some((at, next)) = self.next {
            header[at] = next;
        }
        header
    }
}

impl Reassembly {
    /// Takes a packet from the agent's side, as a host takes it in.
    ///
    /// An IPv6 packet's extension headers are checked as
    /// [`Header::check`] says as it arrives, fragment or not. So the headers
    /// in front of every fragment are checked, not only the first
    /// fragment's (RFC 8200, section 4.5), and a first fragment must hold
    /// the whole chain (RFC 7112). Fragments are then put back together.
    /// A whole IPv6 packet is checked again and its extension headers taken out
    /// ([`strip_extension_headers`]); that also drops a packet whose
    /// fragments held another fragment.
    pub fn push(&mut self, packet: Chunk, now: Instant) -> Intake {
        if version(&packet) == Some(6)
            && let Err(reject) = chain6(&packet, Walk::Check)
        {
            let answer = self.answer(&packet, || parameter_problem(&packet, reject));
            return Intake::Refused { packet, answer };
        }
        let whole = match self.reassemble(packet, now) {
            Ok(Some(whole)) => whole,
            Ok(None) => return Intake::Waiting,
            Err(()) => return Intake::Discarded,
        };
        if version(&whole) != Some(6) {
            return Intake::Whole(whole);
        }
        let chain = match chain6(&whole, Walk::Check) {
            Ok(chain) if chain.frag.is_none() => chain,
            Ok(_) => {
                return Intake::Refused {
                    packet: whole,
                    answer: None,
                };
            }
            Err(reject) => {
                let answer = self.answer(&whole, || parameter_problem(&whole, reject));
                return Intake::Refused {
                    packet: whole,
                    answer,
                };
            }
        };
        if chain.upper == 40 {
            return Intake::Whole(whole);
        }
        let Some(payment) = self.charge.budget().charge(40 + chain.end - chain.upper) else {
            return Intake::Waiting;
        };
        let stripped = strip_extension_headers(&whole)
            .expect("the chain passed validation")
            .expect("extension headers are present");
        Intake::Whole(Chunk::paid(stripped, payment).expect("the allocation was admitted"))
    }

    /// Takes a packet. Returns it if it is not a fragment, the whole packet
    /// if this fragment completed one, `Ok(None)` while waiting, or an error
    /// when the fragment cannot form a valid packet.
    ///
    /// Packets whose time is up are dropped first, so a fragment that comes
    /// after its packet expired never completes it, even when the caller
    /// has not called [`expire`](Reassembly::expire) yet.
    ///
    /// The cap holds after each packet: a fragment that would pass it first
    /// makes room ([`make_room`](Reassembly::make_room)), dropping the
    /// packets that expire soonest, as many as dropping them after it went
    /// in would, so the outcome is the same.
    fn reassemble(&mut self, packet: Chunk, now: Instant) -> Result<Option<Chunk>, ()> {
        self.expire(now);
        let whole = self.push_fragment(packet, now);
        self.settle();
        debug_assert!(self.size <= self.limit, "{} bytes wait", self.size);
        whole
    }

    /// [`reassemble`](Reassembly::reassemble), after the expiry.
    fn push_fragment(&mut self, packet: Chunk, now: Instant) -> Result<Option<Chunk>, ()> {
        let Some(frag) = arrived(&packet) else {
            return Ok(Some(packet));
        };
        // A packet in one fragment needs no waiting (RFC 6946).
        if frag.offset == 0 && !frag.more {
            let header = frag.header.ok_or(())?;
            return finish(header, [frag.data], frag.data.len(), self.charge.budget());
        }
        // Every fragment but the last carries a multiple of 8 bytes, and
        // every fragment carries some.
        if (frag.more && frag.data.len() % 8 != 0) || frag.data.is_empty() {
            return Err(());
        }
        let end = frag.offset + frag.data.len();
        let key = frag.key;
        if end > 65_535 {
            self.kill(&key);
            return Err(());
        }
        // The checks read the packet as it is, adding nothing yet: a
        // packet with no fragments here yet passes every one.
        if let Some(partial) = self.partial.get_mut(&key) {
            if partial.dead {
                return Err(());
            }
            // An exact copy of a fragment that is already here, with the
            // same bytes and the same "more fragments" flag, is ignored.
            // Fragments never overlap and carry data, so the one that ends
            // at the length is the last fragment.
            if let Some((o, d)) = partial.pieces.range(..=frag.offset).next_back()
                && *o == frag.offset
                && d.as_slice() == frag.data
            {
                let was_last = partial.total == Some(end);
                if was_last != frag.more {
                    return Ok(None);
                }
                self.kill(&key);
                return Err(());
            }
            let mut ok = true;
            // The last fragment sets the length. It must agree with the
            // data.
            if !frag.more {
                match partial.total {
                    Some(t) if t != end => ok = false,
                    _ => {}
                }
                if partial
                    .pieces
                    .iter()
                    .next_back()
                    .is_some_and(|(o, d)| o + d.len() > end)
                {
                    ok = false;
                }
                partial.total = Some(end);
            } else if partial.total.is_some_and(|t| end >= t) {
                ok = false;
            }
            // Any other overlap drops the whole packet, including the same
            // place with other bytes (RFC 5722).
            if ok {
                if let Some((o, d)) = partial.pieces.range(..=frag.offset).next_back()
                    && o + d.len() > frag.offset
                {
                    ok = false;
                }
                if let Some((o, _)) = partial.pieces.range(frag.offset + 1..).next()
                    && *o < end
                {
                    ok = false;
                }
            }
            if !ok {
                self.kill(&key);
                return Err(());
            }
            // Complete when the pieces cover the data. They never overlap
            // and never pass the end, so counting their bytes is enough.
            // The last piece is never copied in: the whole packet is built
            // from the pieces and it, and the packet goes.
            let header = partial
                .header
                .as_deref()
                .map(|bytes| Head { bytes, next: None });
            if let Some(header) = header.or(frag.header)
                && partial.total == Some(partial.have + frag.data.len())
            {
                let pieces = partial.pieces.iter().map(|(o, d)| (*o, d.as_slice()));
                let data = with_piece(pieces, frag.offset, frag.data);
                let whole = finish(
                    header,
                    data,
                    partial.have + frag.data.len(),
                    self.charge.budget(),
                );
                self.take(&key);
                return whole;
            }
        }
        // The fragment waits. What it adds is counted, and room made for it,
        // before anything is copied.
        let fresh = !self.partial.contains_key(&key);
        let header_new = self
            .partial
            .get(&key)
            .is_none_or(|partial| partial.header.is_none());
        let header = frag.header.filter(|_| header_new);
        let mut added = frag.data.len() + PIECE_COST + header.map_or(0, |h| h.len());
        if fresh {
            added += PARTIAL_COST;
        }
        let expires = match self.partial.get(&key) {
            Some(partial) => partial.expires,
            None => now + frag.timeout,
        };
        if !self.make_room(key, expires, fresh, added) {
            // Its own packet went to make room: the fragment goes with it,
            // as when it was dropped after going in.
            return Ok(None);
        }
        if !self.reserve(added) {
            return Ok(None);
        }
        let by_expiry = &mut self.by_expiry;
        let partial = self.partial.entry(key).or_insert_with(|| {
            by_expiry.insert((expires, key));
            Partial {
                dead: false,
                header: None,
                frag6: None,
                pieces: BTreeMap::new(),
                total: (!frag.more).then_some(end),
                have: 0,
                size: 0,
                expires,
            }
        });
        if let Some(h) = header {
            partial.header = Some(h.to_vec());
            partial.frag6 = frag.frag6;
        }
        partial.pieces.insert(frag.offset, frag.data.to_vec());
        partial.have += frag.data.len();
        partial.size += added;
        self.size += added;
        Ok(None)
    }

    /// Makes room for `added` more bytes of the packet `key`, which expires
    /// at `expires` and is `fresh` when it is not here yet: drops the
    /// packets that expire soonest, its own by its place among them, until
    /// the count with `added` is within the limit. These are the packets
    /// that dropping after the fragment went in would drop, and in the same
    /// order. Returns whether the packet `key` is still to have the bytes:
    /// `false` when it was dropped, or would have been.
    fn make_room(&mut self, key: Key, expires: Instant, fresh: bool, added: usize) -> bool {
        let own = (expires, key);
        // How many of the soonest go, counting a fresh packet in its place,
        // and whether its own packet is among them.
        let mut left = self.size + added;
        let mut drop = 0;
        let mut own_goes = false;
        let mut waiting = self.by_expiry.iter().peekable();
        while left > self.limit {
            let next = waiting.peek().copied();
            let (at, k) = match next {
                Some(&first) if !fresh || first < own || own_goes => first,
                _ if fresh && !own_goes => own,
                _ => break,
            };
            if (at, k) == own {
                own_goes = true;
                left -= added;
                if !fresh {
                    left -= self.partial[&k].size;
                    waiting.next();
                    drop += 1;
                }
            } else {
                left -= self.partial[&k].size;
                waiting.next();
                drop += 1;
            }
        }
        for _ in 0..drop {
            let Some(&(_, k)) = self.by_expiry.first() else {
                break;
            };
            self.remove(&k);
        }
        !own_goes
    }

    /// Takes an unfinished packet out, with its bookkeeping.
    fn take(&mut self, key: &Key) -> Option<Partial> {
        let p = self.partial.remove(key)?;
        self.size -= p.size;
        self.by_expiry.remove(&(p.expires, *key));
        Some(p)
    }

    fn remove(&mut self, key: &Key) {
        self.take(key);
        self.settle();
    }

    /// Drops a packet for a bad fragment: frees its fragments, and keeps it
    /// as dead until it expires, so its later fragments are dropped too
    /// (RFC 5722).
    fn kill(&mut self, key: &Key) {
        let Some(p) = self.partial.get_mut(key) else {
            return;
        };
        self.size -= p.size - PARTIAL_COST;
        p.size = PARTIAL_COST;
        p.dead = true;
        p.header = None;
        p.pieces = BTreeMap::new();
        p.have = 0;
        self.settle();
    }

    /// The bytes counted against the 4 MiB now: at least what the waiting
    /// fragments and kept first fragments hold, besides the roots of the
    /// maps ([`MOST_HELD`](Reassembly::MOST_HELD)).
    pub fn counted(&self) -> usize {
        self.size
    }

    /// When the next unfinished packet times out.
    pub fn next_expiry(&self) -> Option<Instant> {
        self.by_expiry.first().map(|(t, _)| *t)
    }

    /// Panics if the bookkeeping is wrong: the sizes do not add up, the
    /// cap is passed, the expiry index and the map disagree, or pieces
    /// overlap. For tests and fuzzing.
    #[cfg(any(test, fuzzing))]
    pub fn check(&self) {
        assert!(self.size <= self.limit, "{} bytes wait", self.size);
        assert_eq!(self.partial.len(), self.by_expiry.len());
        let mut size = 0;
        for (key, p) in &self.partial {
            assert!(self.by_expiry.contains(&(p.expires, *key)));
            let mut end = 0;
            let mut have = 0;
            for (o, d) in &p.pieces {
                assert!(*o >= end, "pieces overlap");
                end = o + d.len();
                have += d.len();
            }
            assert_eq!(have, p.have);
            assert!(p.total.is_none_or(|t| end <= t));
            let header = p.header.as_ref().map_or(0, Vec::len);
            assert_eq!(
                p.size,
                PARTIAL_COST + header + have + p.pieces.len() * PIECE_COST
            );
            size += p.size;
        }
        size += self
            .expired
            .values()
            .map(|first| first.len() + EXPIRED_COST)
            .sum::<usize>();
        assert_eq!(size, self.size);
    }

    /// Drops every unfinished packet whose time is up. Each one whose first
    /// fragment came keeps that fragment for
    /// [`take_expired`](Reassembly::take_expired) (RFC 1122 section 3.3.2,
    /// RFC 8200 section 4.5), in the parts its packet kept, copying
    /// nothing. This also runs before every packet
    /// [`push`](Reassembly::push) takes.
    pub fn expire(&mut self, now: Instant) {
        while let Some(&(t, k)) = self.by_expiry.first() {
            if t > now {
                break;
            }
            let Some(mut p) = self.take(&k) else { break };
            let data = p.pieces.remove(&0);
            if let (Some(header), Some(data)) = (p.header.take(), data) {
                let first = First {
                    header,
                    frag6: p.frag6,
                    data,
                };
                // Its other pieces go before the first fragment's entry is
                // made. Never more than the packet counted: the fragment's
                // headers and data, 8 bytes of fragment header, and
                // EXPIRED_COST, which PIECE_COST and PARTIAL_COST cover.
                drop(p);
                self.size += first.len() + EXPIRED_COST;
                self.expired.insert((t, k), first);
            }
        }
        self.settle();
    }

    /// The first fragment, as it came, of a packet whose reassembly timed
    /// out, oldest first. Answer it with [`reassembly_time_exceeded`].
    pub fn take_expired(&mut self) -> Option<Chunk> {
        while let Some((_, first)) = self.expired.pop_first() {
            let rebuilt = self.charge.budget().charge(first.len()).map(|payment| {
                Chunk::paid(first.rebuild(), payment).expect("the allocation was admitted")
            });
            self.size -= first.len() + EXPIRED_COST;
            drop(first);
            self.settle();
            if rebuilt.is_some() {
                return rebuilt;
            }
        }
        None
    }
}

/// The data `pieces` hold by offset, with `data` at `offset` in its place
/// among them.
fn with_piece<'a>(
    pieces: impl Iterator<Item = (usize, &'a [u8])>,
    offset: usize,
    data: &'a [u8],
) -> impl Iterator<Item = &'a [u8]> {
    let mut pieces = pieces.peekable();
    let mut placed = false;
    core::iter::from_fn(move || {
        if !placed && pieces.peek().is_none_or(|(o, _)| *o > offset) {
            placed = true;
            return Some(data);
        }
        pieces.next().map(|(_, d)| d)
    })
}

/// The ICMP or ICMPv6 Time Exceeded answer, code 1 ("fragment reassembly
/// time exceeded"), to `first`, the first fragment of a packet whose
/// reassembly timed out ([`Reassembly::take_expired`]). It comes from the
/// packet's destination and goes to its source (RFC 792; RFC 1122 section
/// 3.3.2; RFC 4443 section 3.3 and RFC 8200 section 4.5 for IPv6), quoting
/// the fragment as [`icmp::error`] quotes. `None` where `icmp::error` sends
/// no answer: about an ICMP error, or from a source that is not one host.
pub fn reassembly_time_exceeded(first: &[u8]) -> Option<Packet> {
    let from = destination(first)?;
    let kind = if from.is_ipv4() { 11 } else { 3 };
    icmp::error(first, from, kind, 1, 0)
}

/// Reads a fragment. `None` if the packet is not a fragment, or cannot be
/// read.
fn arrived(packet: &[u8]) -> Option<Arrived<'_>> {
    match version(packet)? {
        4 => {
            let h = v4_checked(packet)?;
            let f = h.fragment?;
            let (IpAddr::V4(src), IpAddr::V4(dst)) = (h.src, h.dst) else {
                return None;
            };
            Some(Arrived {
                key: Key::V4 {
                    src,
                    dst,
                    id: f.id as u16,
                    proto: h.protocol,
                },
                offset: f.offset,
                more: f.more,
                data: h.payload(packet),
                header: (f.offset == 0).then(|| Head {
                    bytes: &packet[..h.payload.start],
                    next: None,
                }),
                frag6: None,
                timeout: V4_TIMEOUT,
            })
        }
        6 => {
            let chain = chain6(packet, Walk::Check).ok()?;
            let (at, next_at) = chain.frag?;
            let h = v6(packet, &chain);
            let f = h.fragment?;
            let (IpAddr::V6(src), IpAddr::V6(dst)) = (h.src, h.dst) else {
                return None;
            };
            // The headers in front of the fragment header, with the "next
            // header" byte that named it naming what it named.
            let header = (f.offset == 0).then(|| Head {
                bytes: &packet[..at],
                next: Some((next_at, packet[at])),
            });
            Some(Arrived {
                key: Key::V6 { src, dst, id: f.id },
                offset: f.offset,
                more: f.more,
                data: &packet[at + 8..chain.end],
                header,
                frag6: (f.offset == 0).then(|| {
                    let frag: [u8; 8] = packet[at..at + 8].try_into().expect("8 bytes");
                    (next_at, frag)
                }),
                timeout: V6_TIMEOUT,
            })
        }
        _ => None,
    }
}

/// Builds the whole packet from the first fragment's headers and the data.
/// `None` if it would be longer than its header's length field can say:
/// 65,535 bytes for IPv4, and 65,535 bytes after the fixed header for
/// IPv6. The data alone stays within 65,535 bytes, but headers come on top.
/// The packet is made in one allocation of its length.
fn finish<'a>(
    head: Head<'_>,
    pieces: impl IntoIterator<Item = &'a [u8]>,
    total: usize,
    budget: &fictionet::Budget,
) -> Result<Option<Chunk>, ()> {
    let first = *head.bytes.first().ok_or(())?;
    let at = head.len();
    let len = if first >> 4 == 4 {
        at + total
    } else {
        at - 40 + total
    };
    let len = u16::try_from(len).map_err(|_| ())?;
    let Some(payment) = budget.charge(at + total) else {
        return Ok(None);
    };
    let mut header = Vec::with_capacity(at + total);
    header.extend_from_slice(head.bytes);
    if let Some((next_at, next)) = head.next {
        header[next_at] = next;
    }
    for d in pieces {
        header.extend_from_slice(d);
    }
    let head = at;
    if header[0] >> 4 == 4 {
        header[2..4].copy_from_slice(&len.to_be_bytes());
        // No more fragments, offset 0. Keep "don't fragment".
        header[6] &= 0x40;
        header[7] = 0;
        set_header_checksum(&mut header[..head]);
    } else {
        header[4..6].copy_from_slice(&len.to_be_bytes());
    }
    Ok(Some(
        Chunk::paid(header, payment).expect("the allocation was admitted"),
    ))
}

// ---------------------------------------------------------------------------
// Reading and building IP headers


/// The ICMPv6 Parameter Problem answer to `packet`, for `reject`, built by
/// [`icmp::error`]. It comes from the packet's destination. `None` for
/// [`Reject::Discard`], and where `icmp::error` sends no answer.
pub fn parameter_problem(packet: &[u8], reject: Reject) -> Option<Packet> {
    let Reject::Problem { code, pointer } = reject else {
        return None;
    };
    let from = destination(packet)?;
    icmp::error(packet, from, 4, code, pointer)
}

/// Build an IPv4 packet carrying typed options. `dst` is the wire destination;
/// callers constructing transport checksums use the final destination when a
/// source route is present. The header length and checksum include the options.
pub fn packet_with_ipv4_options(
    src: Ipv4Addr,
    dst: Ipv4Addr,
    protocol: u8,
    fields: Fields,
    options: &[Ipv4Option],
    payload: &[u8],
) -> Result<Packet, Ipv4OptionsError> {
    let options = encode_ipv4_options(options)?;
    let header_len = 20 + options.len().div_ceil(4) * 4;
    let total = u16::try_from(header_len + payload.len()).map_err(|_| Ipv4OptionsError::TooLong)?;
    let mut p = vec![0; header_len];
    p[0] = 0x40 | (header_len / 4) as u8;
    p[1] = fields.tos;
    p[2..4].copy_from_slice(&total.to_be_bytes());
    p[4..6].copy_from_slice(&fields.id.to_be_bytes());
    p[6] = if fields.dont_fragment { 0x40 } else { 0 };
    p[8] = fields.ttl;
    p[9] = protocol;
    p[12..16].copy_from_slice(&src.octets());
    p[16..20].copy_from_slice(&dst.octets());
    p[20..20 + options.len()].copy_from_slice(&options);
    set_header_checksum(&mut p);
    p.extend_from_slice(payload);
    Ok(Packet::new(p))
}




