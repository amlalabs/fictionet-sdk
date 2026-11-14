//! PIM: reading and writing Protocol Independent Multicast version 2
//! messages, with no I/O.
//!
//! Message readers and writers handle complete packets, with `Vec<u8>` as the
//! byte representation. There is no protocol stream decoder, neighbor or
//! multicast-tree state machine, routing server layer, or live transport.
//!
//! PIM (IP protocol 103) is how routers build the trees that carry
//! multicast traffic. Neighbors find each other with Hello messages. A
//! router that wants a group's traffic sends a Join/Prune message upstream,
//! toward the group's rendezvous point (RP) or toward a source. The router
//! next to a source wraps its first packets in Register messages and sends
//! them to the RP, which answers with Register-Stop once it gets them
//! natively. On a LAN where two routers forward the same traffic, Assert
//! messages pick one. The bootstrap router (BSR) floods Bootstrap messages
//! that list the RPs, and routers that want to be an RP send it
//! Candidate-RP-Advertisement messages. This module follows RFC 7761
//! (PIM Sparse Mode) and RFC 5059 (the Bootstrap mechanism).
//!
//! Every message starts with a 4-byte header: the version (2) and type,
//! a reserved byte, and a checksum. The checksum covers the whole message,
//! except in a Register, where it covers only the first 8 bytes. Over IPv6
//! it also covers a pseudo-header made from the IP header, so the source
//! and destination addresses must be known to read or write a message.
//! Addresses inside messages use three encodings, each led by an address
//! family: a unicast address, a group with a mask length and flags, and a
//! source with a mask length and flags.
//!
//! Nothing here reads a socket. A world that plays a router hands each PIM
//! payload (the bytes after the IP header) to [`Message::parse`] with the
//! packet's [`Endpoints`], and prepares a reply with [`Message::frame`].
//! Place those bytes in an IP packet with protocol
//! [`PROTOCOL`]. Hello, Join/Prune, Assert and Bootstrap messages go to
//! [`ALL_PIM_ROUTERS_V4`] or [`ALL_PIM_ROUTERS_V6`] with a TTL of 1. A
//! [`codec::Collect::bytes`](fictionet::stdlib::codec::Collect::bytes) in a stream
//! collects pieces with [`MAX_MESSAGE`] as its limit. Map each payload through
//! [`Message::parse`] and call `end` at the IP packet boundary. Which routers are
//! neighbors, what trees exist and who wins an assert are up to world code.
//!
//! Every reader checks the version, the checksum, the address families,
//! the mask lengths and every count and length, because the agent can send
//! any bytes it likes. Every encoded address in a message must have the
//! family of the IP packet that carries it, so IPv4 and IPv6 never mix in
//! one message. Reserved bits, and the unused Border bit of a
//! Register, are ignored when read and written as zero. The Z (admin
//! scope zone) bit of a group is read only where RFC 5059 gives it a
//! meaning: in a Candidate-RP-Advertisement and in the first group of a
//! Bootstrap. Elsewhere it is ignored when read, and a writer refuses it.
//! Readers also check the rules RFC 7761 and RFC 5059 set on the parts of
//! a message: a Join/Prune names single multicast groups and never joins
//! and prunes one entry at once, a Register carries an IP header of the
//! packet's family, a Bootstrap fragment lists no more RPs for a range
//! than its RP count. Types this module does not read, such as the Graft
//! messages of PIM Dense Mode, are kept as bytes. Writers check the same
//! rules as readers, so bytes they return always read back. The one
//! exception goes the other way: a Candidate-RP-Advertisement with no
//! groups is read, since a BSR treats one from an older router as every
//! group, but RFC 5059 forbids sending one, so it is not written.
//!
//! ```
//! use fictionet::stdlib::network::ip::Endpoints;
//! use std::net::Ipv4Addr;
//! use fictionet::stdlib::protocols::pim::{ALL_PIM_ROUTERS_V4, HelloOption, Message};
//!
//! /// The holdtime a neighbor's Hello asks for, if it gives one.
//! fn holdtime(m: &Message) -> Option<u16> {
//!     let Message::Hello(options) = m else { return None };
//!     options.iter().find_map(|o| match o {
//!         HelloOption::Holdtime(t) => Some(*t),
//!         _ => None,
//!     })
//! }
//!
//! // A Hello from 10.0.0.2 that asks to be kept as a neighbor for 105
//! // seconds.
//! let ends = Endpoints::V4 { source: Ipv4Addr::new(10, 0, 0, 2), destination: ALL_PIM_ROUTERS_V4 };
//! let bytes = [0x20, 0x00, 0xdf, 0x93, 0x00, 0x01, 0x00, 0x02, 0x00, 0x69];
//! let hello = Message::parse(&bytes, &ends).unwrap();
//! assert_eq!(hello, Message::Hello(vec![HelloOption::Holdtime(105)]));
//! assert_eq!(holdtime(&hello), Some(105));
//! // Written back, the Hello is the same bytes.
//! assert_eq!(hello.frame(&ends).unwrap(), bytes);
//! ```

use fictionet::stdlib::codec::{Reader as ByteReader, Trailing, Truncated};

use std::net::{IpAddr, Ipv4Addr, Ipv6Addr};

/// The IP protocol number of PIM.
pub const PROTOCOL: u8 = 103;
/// The PIM version this module reads and writes.
pub const VERSION: u8 = 2;
/// The IPv4 multicast group link-local messages are sent to.
pub const ALL_PIM_ROUTERS_V4: Ipv4Addr = Ipv4Addr::new(224, 0, 0, 13);
/// The IPv6 multicast group link-local messages are sent to.
pub const ALL_PIM_ROUTERS_V6: Ipv6Addr = Ipv6Addr::new(0xff02, 0, 0, 0, 0, 0, 0, 0x0d);
/// The length of the header every message starts with.
pub const HEADER_LEN: usize = 4;
/// The bytes of a Register message its checksum covers: the header and
/// the flags word.
pub const REGISTER_HEADER_LEN: usize = 8;
/// The longest message read or written: the most an IPv6 packet without
/// jumbograms can carry.
pub const MAX_MESSAGE: usize = 65535;
/// The longest message read or written over IPv4: the 65535 bytes of an
/// IPv4 packet less its 20-byte header.
pub const MAX_MESSAGE_V4: usize = 65515;
/// The Hello holdtime RFC 7761 suggests, in seconds: 3.5 times the
/// 30-second Hello period.
pub const DEFAULT_HELLO_HOLDTIME: u16 = 105;
/// A holdtime that never runs out, in a Hello or a Join/Prune.
pub const HOLDTIME_FOREVER: u16 = 0xffff;
/// The largest Assert metric preference: it has 31 bits.
pub const MAX_METRIC_PREFERENCE: u32 = 0x7fff_ffff;
/// The largest LAN Prune Delay propagation delay: it has 15 bits.
pub const MAX_PROPAGATION_DELAY: u16 = 0x7fff;
/// The largest type a header can hold: it has 4 bits.
pub const MAX_TYPE: u8 = 15;

/// Message types.
pub mod kind {
    /// Hello: sent by every PIM router on each link.
    pub const HELLO: u8 = 0;
    /// Register: a data packet sent to the RP inside PIM.
    pub const REGISTER: u8 = 1;
    /// Register-Stop: the RP asks a router to stop registering.
    pub const REGISTER_STOP: u8 = 2;
    /// Join/Prune: join or leave trees, sent upstream.
    pub const JOIN_PRUNE: u8 = 3;
    /// Bootstrap: the BSR's list of RPs.
    pub const BOOTSTRAP: u8 = 4;
    /// Assert: picks one forwarder on a LAN.
    pub const ASSERT: u8 = 5;
    /// Graft, from PIM Dense Mode. Kept as bytes.
    pub const GRAFT: u8 = 6;
    /// Graft-Ack, from PIM Dense Mode. Kept as bytes.
    pub const GRAFT_ACK: u8 = 7;
    /// Candidate-RP-Advertisement: offers to be an RP, sent to the BSR.
    pub const CANDIDATE_RP_ADVERTISEMENT: u8 = 8;
}

/// Hello option types.
pub mod option {
    /// How long to keep the sender as a neighbor, in seconds.
    pub const HOLDTIME: u16 = 1;
    /// The LAN Prune Delay: propagation delay and override interval.
    pub const LAN_PRUNE_DELAY: u16 = 2;
    /// The sender's priority to be the designated router (DR).
    pub const DR_PRIORITY: u16 = 19;
    /// A number the sender picks when it starts, to show it restarted.
    pub const GENERATION_ID: u16 = 20;
    /// The sender's other addresses on the link.
    pub const ADDRESS_LIST: u16 = 24;
}

/// Address families in encoded addresses (the IANA numbers).
pub mod family {
    /// IPv4: 4-byte addresses.
    pub const IPV4: u8 = 1;
    /// IPv6: 16-byte addresses.
    pub const IPV6: u8 = 2;
}

use fictionet::stdlib::network::ip::{self, Endpoints};

/// An Encoded-Group address: a multicast group or range of groups.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Group {
    /// The group, or the first group of the range.
    pub address: IpAddr,
    /// How many leading bits of `address` the range fixes: at most 32 for
    /// IPv4 and 128 for IPv6. A single group has 32 or 128.
    pub mask_len: u8,
    /// The B bit: the range is for Bidirectional PIM.
    pub bidirectional: bool,
    /// The Z bit: the range is an administrative scope zone.
    pub zone: bool,
}

impl Group {
    /// One group, with a full mask and no flags.
    pub fn single(address: IpAddr) -> Group {
        Group {
            address,
            mask_len: full_mask(address),
            bidirectional: false,
            zone: false,
        }
    }

    /// A range of groups: `address` with its first `mask_len` bits fixed,
    /// and no flags. A mask longer than the address is a
    /// [`Error::MaskLen`] when written.
    pub fn range(address: IpAddr, mask_len: u8) -> Group {
        Group {
            address,
            mask_len,
            bidirectional: false,
            zone: false,
        }
    }
}

/// An Encoded-Source address: a source in a Join/Prune message.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Source {
    /// The source address, or the RP's address for a shared-tree entry.
    pub address: IpAddr,
    /// How many leading bits of `address` count. RFC 7761 requires the
    /// full length, 32 for IPv4 and 128 for IPv6, and any other value is
    /// an [`Error::MaskLen`].
    pub mask_len: u8,
    /// The S bit: the sender is in Sparse Mode. Always set in Sparse Mode.
    pub sparse: bool,
    /// The W bit: a wildcard entry, (*,G), joining the shared tree. It
    /// needs the R bit too, or the source is an [`Error::SourceFlags`].
    pub wildcard: bool,
    /// The R bit: the entry is sent toward the RP.
    pub rpt: bool,
}

impl Source {
    /// One source of a (S,G) join or prune: a full mask and the S bit set.
    pub fn single(address: IpAddr) -> Source {
        Source {
            address,
            mask_len: full_mask(address),
            sparse: true,
            wildcard: false,
            rpt: false,
        }
    }

    /// The entry of a (*,G) join or prune on the shared tree: the RP's
    /// address with a full mask and the S, W and R bits set.
    pub fn shared_tree(rp: IpAddr) -> Source {
        Source {
            address: rp,
            mask_len: full_mask(rp),
            sparse: true,
            wildcard: true,
            rpt: true,
        }
    }
}

/// One option of a Hello message.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum HelloOption {
    /// How long to keep the sender as a neighbor, in seconds. 0 means drop
    /// it now, and [`HOLDTIME_FOREVER`] means never time it out.
    Holdtime(u16),
    /// The LAN Prune Delay option.
    LanPruneDelay {
        /// The T bit: the sender can turn off join suppression.
        tracking: bool,
        /// The link's propagation delay in milliseconds, up to
        /// [`MAX_PROPAGATION_DELAY`].
        propagation_delay: u16,
        /// The override interval in milliseconds.
        override_interval: u16,
    },
    /// The sender's priority to be the DR. The highest wins.
    DrPriority(u32),
    /// The sender's generation ID. A new one means it restarted.
    GenerationId(u32),
    /// The sender's secondary addresses on the link, all in the family of
    /// the packet.
    AddressList(Vec<IpAddr>),
    /// Any other option, with its value unread.
    Other {
        /// The option type. Not one of the types in [`option`].
        kind: u16,
        /// The value, at most 65535 bytes.
        value: Vec<u8>,
    },
}

impl HelloOption {
    /// The option's type.
    pub fn kind(&self) -> u16 {
        match self {
            HelloOption::Holdtime(_) => option::HOLDTIME,
            HelloOption::LanPruneDelay { .. } => option::LAN_PRUNE_DELAY,
            HelloOption::DrPriority(_) => option::DR_PRIORITY,
            HelloOption::GenerationId(_) => option::GENERATION_ID,
            HelloOption::AddressList(_) => option::ADDRESS_LIST,
            HelloOption::Other { kind, .. } => *kind,
        }
    }
}

/// A Register message: a data packet the router next to a source sends
/// to the RP. RFC 7761 deprecates the B (Border) bit, so it is ignored
/// when read and written as zero.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Register {
    /// The N bit: a Null-Register, which carries only the inner IP header
    /// and asks whether to start registering again.
    pub null: bool,
    /// The multicast data packet, from its IP header on. Only the start of
    /// the header is checked: it must be an IP header of the packet's
    /// family, at least 20 bytes with a header length that fits for IPv4,
    /// or at least 40 bytes for IPv6. The rest is unread.
    pub packet: Vec<u8>,
}

/// One group of a Join/Prune message, with the sources joined and pruned.
/// RFC 7761 section 4.9.5.1 sets the rules both readers and writers
/// check: the group is one multicast group with a full mask, there is at
/// most one (*,G) entry across both lists, and no (S,G) or (S,G,rpt)
/// entry is both joined and pruned.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct JoinPruneGroup {
    /// The group: a multicast address with a mask of 32 or 128 bits, and
    /// no Z bit.
    pub group: Group,
    /// The sources joined. At most 65535.
    pub joins: Vec<Source>,
    /// The sources pruned. At most 65535.
    pub prunes: Vec<Source>,
}

/// A Join/Prune message.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct JoinPrune {
    /// The upstream neighbor the message is for. Other routers on the
    /// link read it too.
    pub upstream: IpAddr,
    /// How long the joins and prunes last, in seconds.
    pub holdtime: u16,
    /// The groups. At most 255.
    pub groups: Vec<JoinPruneGroup>,
}

/// One RP in a Bootstrap message.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct BootstrapRp {
    /// The RP's address.
    pub address: IpAddr,
    /// How long the RP stays valid, in seconds.
    pub holdtime: u16,
    /// The RP's priority. The lowest wins.
    pub priority: u8,
}

/// One group range of a Bootstrap message and its RPs.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct BootstrapGroup {
    /// The group range. Only the first group of a fragment may have the
    /// Z bit; in later groups it is ignored when read.
    pub group: Group,
    /// How many RPs the range has in all the fragments of the message.
    pub rp_count: u8,
    /// The RPs in this fragment. At most `rp_count`.
    pub rps: Vec<BootstrapRp>,
}

/// A Bootstrap message, or one fragment of one. When the first group has
/// the Z bit, the fragment is for an admin scope zone, and over IPv6 every
/// group must then have a mask of at least 16 bits and the first group's
/// scope (the low 4 bits of its second byte), as RFC 5059 section 4.1
/// requires.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Bootstrap {
    /// The N (No-Forward) bit of the header: routers that get the
    /// fragment do not forward it. RFC 5059 section 3.5.1 uses it for the
    /// Bootstrap a router sends a new neighbor.
    pub no_forward: bool,
    /// A number shared by all fragments of one message.
    pub fragment_tag: u16,
    /// The hash mask length, for spreading groups across RPs: at most 32
    /// for IPv4 and 128 for IPv6.
    pub hash_mask_len: u8,
    /// The BSR's priority. The highest wins.
    pub priority: u8,
    /// The BSR's address.
    pub bsr: IpAddr,
    /// The group ranges. Any number that fits in the message.
    pub groups: Vec<BootstrapGroup>,
}

/// An Assert message.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Assert {
    /// The group the assert is for.
    pub group: Group,
    /// The source, or zero for a (*,G) assert.
    pub source: IpAddr,
    /// The R bit: the sender forwards on the shared tree.
    pub rpt: bool,
    /// The routing protocol's preference, up to [`MAX_METRIC_PREFERENCE`].
    /// The lowest wins.
    pub metric_preference: u32,
    /// The route's metric. The lowest wins.
    pub metric: u32,
}

/// A Candidate-RP-Advertisement message.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct CandidateRp {
    /// The candidate's priority. The lowest wins.
    pub priority: u8,
    /// How long the advertisement is valid, in seconds.
    pub holdtime: u16,
    /// The candidate RP's address.
    pub rp: IpAddr,
    /// The group ranges it offers to serve. At most 255. RFC 5059 says not
    /// to send an empty list, so writing one is an [`Error::Count`], but
    /// one is read, since a BSR treats one from an older router as every
    /// group: 224.0.0.0/4 or ff00::/8.
    pub groups: Vec<Group>,
}

/// One PIM version 2 message.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Message {
    /// Type 0, with its options in order.
    Hello(Vec<HelloOption>),
    /// Type 1.
    Register(Register),
    /// Type 2: stop registering the packets of a source to a group.
    RegisterStop {
        /// The group.
        group: Group,
        /// The source, or zero for every source.
        source: IpAddr,
    },
    /// Type 3.
    JoinPrune(JoinPrune),
    /// Type 4.
    Bootstrap(Bootstrap),
    /// Type 5.
    Assert(Assert),
    /// Type 8.
    CandidateRp(CandidateRp),
    /// Any other type, with the bytes after the header unread.
    Other {
        /// The type: up to [`MAX_TYPE`], and not one of the types above.
        kind: u8,
        /// The bytes after the header.
        body: Vec<u8>,
    },
}

/// Why bytes are not a PIM message, or a message cannot be written.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Error {
    /// The bytes end before the message does.
    Truncated,
    /// Bytes follow the end of the message.
    Trailing {
        /// Number of bytes after the PIM message.
        remaining: usize,
    },
    /// The message is longer than [`MAX_MESSAGE`], or than
    /// [`MAX_MESSAGE_V4`] over IPv4.
    TooLong,
    /// The version was not 2.
    Version(u8),
    /// The checksum was wrong.
    Checksum,
    /// An encoded address had a family other than IPv4 (1) or IPv6 (2).
    Family(u8),
    /// An encoded address had an encoding type other than 0.
    Encoding(u8),
    /// An encoded address had a family other than the IP packet's. The
    /// value is the family it had.
    FamilyMismatch(u8),
    /// A group's mask length was longer than its address, a source's was
    /// not the full length of its address, or a Bootstrap's hash mask
    /// length was longer than its BSR's address.
    MaskLen(u8),
    /// A source had the W bit set without the R bit.
    SourceFlags,
    /// A Join/Prune group was not one multicast group with a full mask.
    JoinPruneGroup,
    /// A Join/Prune group listed more than one (*,G) entry, or joined and
    /// pruned the same (S,G) or (S,G,rpt) entry.
    SourceList,
    /// A Register's packet did not start with an IP header of the
    /// packet's family.
    Inner,
    /// A group to be written had the Z bit where it has no meaning, or a
    /// scoped IPv6 Bootstrap had a group with a mask under 16 bits or a
    /// scope other than the first group's.
    Zone,
    /// A Hello option this module knows had a value of the wrong length.
    OptionLength {
        /// The option type.
        kind: u16,
        /// The value's length.
        len: u16,
    },
    /// A value cannot be written without changing it, such as a known
    /// message or option type stored in an `Other` variant.
    Unwritable,
    /// A list to be written had more entries than its count field holds,
    /// a Hello option value was longer than 65535 bytes, a Bootstrap
    /// fragment listed more RPs for a range than its RP count, or a
    /// Candidate-RP-Advertisement to be written had no groups.
    Count,
    /// A field to be written was above its largest value.
    Value,
}

fn max_message(endpoints: &Endpoints) -> usize {
    match endpoints {
        Endpoints::V4 { .. } => MAX_MESSAGE_V4,
        Endpoints::V6 { .. } => MAX_MESSAGE,
    }
}

fictionet::error_display!(Error, f, {
    Error::Truncated => write!(f, "the message is cut short"),
    Error::Trailing { remaining } => {
        write!(f, "{remaining} bytes after the PIM message")
    }
    Error::TooLong => write!(f, "the message is longer than its IP packet can carry"),
    Error::Version(v) => write!(f, "version {v}, not 2"),
    Error::Checksum => write!(f, "the checksum is wrong"),
    Error::Family(a) => write!(f, "address family {a}, not 1 (IPv4) or 2 (IPv6)"),
    Error::Encoding(e) => write!(f, "address encoding type {e}, not 0"),
    Error::FamilyMismatch(a) => {
        write!(f, "address family {a}, not the family of the packet")
    }
    Error::MaskLen(m) => write!(f, "mask length {m} does not fit the address"),
    Error::SourceFlags => write!(f, "a source with the W bit but not the R bit"),
    Error::JoinPruneGroup => {
        write!(f, "a Join/Prune group that is not one multicast group")
    }
    Error::SourceList => {
        write!(
            f,
            "a Join/Prune group with two (*,G) entries or a source joined and pruned"
        )
    }
    Error::Inner => write!(
        f,
        "a Register packet without an IP header of the packet's family"
    ),
    Error::Zone => write!(
        f,
        "an admin scope zone bit or scoped range that breaks RFC 5059"
    ),
    Error::OptionLength { kind, len } => {
        write!(f, "Hello option {kind} with a {len}-byte value")
    }
    Error::Unwritable => f.write_str("value cannot be written without changing it"),
    Error::Count => write!(
        f,
        "a list is longer than its count allows, or empty where it must not be"
    ),
    Error::Value => write!(f, "a field is above its largest value"),
});

fn full_mask(a: IpAddr) -> u8 {
    match a {
        IpAddr::V4(_) => 32,
        IpAddr::V6(_) => 128,
    }
}

/// The checksum of `covered`, with bytes 2 and 3 taken as zero, plus the
/// IPv6 pseudo-header for a length of `len`. `covered` is at least
/// [`HEADER_LEN`] and at most [`MAX_MESSAGE`] bytes, and so is `len`.
fn checksum_over(covered: &[u8], len: usize, endpoints: &Endpoints) -> u16 {
    let mut sum = ip::sum(0, &covered[..2]);
    sum = ip::sum(sum, &covered[HEADER_LEN..]);
    if matches!(endpoints, Endpoints::V6 { .. }) {
        sum = ip::pseudo_header_sum(sum, endpoints, PROTOCOL, len);
    }
    ip::fold(sum)
}

/// The checksum the message in `b` should carry, worked out with its
/// checksum field (bytes 2 and 3) taken as zero. It covers the whole
/// message, or only the first [`REGISTER_HEADER_LEN`] bytes of a Register.
/// Over IPv6 it also covers the pseudo-header of RFC 8200 section 8.1,
/// with protocol [`PROTOCOL`] and the length of the bytes covered. It
/// returns `None` if `b` is shorter than [`HEADER_LEN`] (or
/// [`REGISTER_HEADER_LEN`] for a Register) or longer than [`MAX_MESSAGE`].
pub fn checksum(b: &[u8], endpoints: &Endpoints) -> Option<u16> {
    if b.len() < HEADER_LEN || b.len() > MAX_MESSAGE {
        return None;
    }
    if b[0] & 0x0f == kind::REGISTER {
        return b
            .get(..REGISTER_HEADER_LEN)
            .map(|c| checksum_over(c, REGISTER_HEADER_LEN, endpoints));
    }
    Some(checksum_over(b, b.len(), endpoints))
}

/// Whether a checksum field holds `want`. In ones' complement 0xffff and
/// 0x0000 are both zero, so either passes where 0x0000 is due.
fn checksum_matches(got: u16, want: u16) -> bool {
    got == want || (want == 0 && got == 0xffff)
}

/// Checks a complete header. Refuses a wrong version, a missing header,
/// or a payload above `max`, the longest message the packet can carry.
fn check_header(b: &[u8], max: usize) -> Result<(), Error> {
    if let Some(&first) = b.first() {
        let version = first >> 4;
        if version != VERSION {
            return Err(Error::Version(version));
        }
    }
    if b.len() > max {
        return Err(Error::TooLong);
    }
    if b.len() < HEADER_LEN {
        return Err(Error::Truncated);
    }
    Ok(())
}

/// Checks that a Register's packet starts with an IP header of the
/// family whose addresses are `addr_len` bytes: version 4, at least 20
/// bytes and a header length from 5 words to the packet's length, or
/// version 6 and at least 40 bytes.
fn check_inner(p: &[u8], addr_len: usize) -> Result<(), Error> {
    let ok = match (p.first(), addr_len) {
        (Some(&b), 4) => {
            b >> 4 == 4 && p.len() >= 20 && (5..=p.len() / 4).contains(&usize::from(b & 0x0f))
        }
        (Some(&b), _) => b >> 4 == 6 && p.len() >= 40,
        (None, _) => false,
    };
    if ok { Ok(()) } else { Err(Error::Inner) }
}

/// Checks a multicast group and conflicting Join/Prune entries.
/// The message limit bounds the number of entries sorted.
fn check_join_prune_group(g: &JoinPruneGroup) -> Result<(), Error> {
    if !g.group.address.is_multicast() || g.group.mask_len != full_mask(g.group.address) {
        return Err(Error::JoinPruneGroup);
    }
    let count = g
        .joins
        .len()
        .checked_add(g.prunes.len())
        .ok_or(Error::TooLong)?;
    // Each encoded source needs at least eight bytes.
    if count > MAX_MESSAGE / 8 {
        return Err(Error::TooLong);
    }
    let mut wildcard = false;
    let mut entries = Vec::with_capacity(count);
    for (pruned, list) in [(false, &g.joins), (true, &g.prunes)] {
        for source in list {
            if source.wildcard {
                if wildcard {
                    return Err(Error::SourceList);
                }
                wildcard = true;
                continue;
            }
            entries.push((source.address, source.rpt, pruned));
        }
    }
    // Sorted by address, then tree, then list: a joined entry and a pruned
    // one for the same address and tree end up next to each other.
    entries.sort_unstable();
    if entries
        .windows(2)
        .any(|w| w[0].0 == w[1].0 && w[0].1 == w[1].1 && w[0].2 != w[1].2)
    {
        return Err(Error::SourceList);
    }
    Ok(())
}

/// Checks the admin scope rules of RFC 5059 section 4.1 on a Bootstrap's
/// groups. Only the first group may have the Z bit. If it does and it is
/// IPv6, every group needs a mask of at least 16 bits and the first
/// group's scope, the low 4 bits of the address's second byte.
fn check_scope(groups: &[BootstrapGroup]) -> Result<(), Error> {
    if groups.iter().skip(1).any(|g| g.group.zone) {
        return Err(Error::Zone);
    }
    if let Some(first) = groups.first()
        && first.group.zone
        && let IpAddr::V6(a) = first.group.address
    {
        let scope = a.octets()[1] & 0x0f;
        for g in groups {
            match g.group.address {
                IpAddr::V6(b) if g.group.mask_len >= 16 && b.octets()[1] & 0x0f == scope => {}
                _ => return Err(Error::Zone),
            }
        }
    }
    Ok(())
}

/// Reads fields from the front of a byte slice. Every read checks the
/// length first.
struct Addresses<'a> {
    cursor: ByteReader<'a>,
    /// The length of an address in the packet's family: 4 or 16.
    addr_len: usize,
}

impl<'a> Addresses<'a> {
    /// The family and encoding type bytes, checked, and the address
    /// length they give. The family must be the packet's.
    fn family(&mut self) -> Result<usize, Error> {
        let fam = self.cursor.u8()?;
        let len = match fam {
            family::IPV4 => 4,
            family::IPV6 => 16,
            f => return Err(Error::Family(f)),
        };
        if len != self.addr_len {
            return Err(Error::FamilyMismatch(fam));
        }
        let enc = self.cursor.u8()?;
        if enc != 0 {
            return Err(Error::Encoding(enc));
        }
        Ok(len)
    }

    fn address(&mut self, len: usize) -> Result<IpAddr, Error> {
        let b = self.cursor.take(len)?;
        Ok(if len == 4 {
            IpAddr::V4(Ipv4Addr::new(b[0], b[1], b[2], b[3]))
        } else {
            let mut o = [0u8; 16];
            o.copy_from_slice(b);
            IpAddr::V6(Ipv6Addr::from(o))
        })
    }

    fn unicast(&mut self) -> Result<IpAddr, Error> {
        let len = self.family()?;
        self.address(len)
    }

    /// A group: its mask length is at most the address length.
    fn group(&mut self) -> Result<Group, Error> {
        let len = self.family()?;
        let flags = self.cursor.u8()?;
        let mask_len = self.cursor.u8()?;
        if usize::from(mask_len) > len * 8 {
            return Err(Error::MaskLen(mask_len));
        }
        let address = self.address(len)?;
        Ok(Group {
            address,
            mask_len,
            bidirectional: flags & 0x80 != 0,
            zone: flags & 0x01 != 0,
        })
    }

    /// A source: its mask length is the full address length, and the W
    /// bit comes with the R bit.
    fn source(&mut self) -> Result<Source, Error> {
        let len = self.family()?;
        let flags = self.cursor.u8()?;
        let mask_len = self.cursor.u8()?;
        if usize::from(mask_len) != len * 8 {
            return Err(Error::MaskLen(mask_len));
        }
        let (wildcard, rpt) = (flags & 0x02 != 0, flags & 0x01 != 0);
        if wildcard && !rpt {
            return Err(Error::SourceFlags);
        }
        let address = self.address(len)?;
        Ok(Source {
            address,
            mask_len,
            sparse: flags & 0x04 != 0,
            wildcard,
            rpt,
        })
    }
}

fn parse_hello_option(kind: u16, value: &[u8], addr_len: usize) -> Result<HelloOption, Error> {
    // The value came from a 16-bit length, so its length fits.
    let bad = || Error::OptionLength {
        kind,
        len: value.len() as u16,
    };
    let mut r = Addresses {
        cursor: ByteReader::new(value),
        addr_len,
    };
    let fixed = |n: usize| if value.len() == n { Ok(()) } else { Err(bad()) };
    Ok(match kind {
        option::HOLDTIME => {
            fixed(2)?;
            HelloOption::Holdtime(r.cursor.u16_be()?)
        }
        option::LAN_PRUNE_DELAY => {
            fixed(4)?;
            let delay = r.cursor.u16_be()?;
            HelloOption::LanPruneDelay {
                tracking: delay & 0x8000 != 0,
                propagation_delay: delay & 0x7fff,
                override_interval: r.cursor.u16_be()?,
            }
        }
        option::DR_PRIORITY => {
            fixed(4)?;
            HelloOption::DrPriority(r.cursor.u32_be()?)
        }
        option::GENERATION_ID => {
            fixed(4)?;
            HelloOption::GenerationId(r.cursor.u32_be()?)
        }
        option::ADDRESS_LIST => {
            let mut list = Vec::new();
            while !r.cursor.is_empty() {
                list.push(r.unicast()?);
            }
            HelloOption::AddressList(list)
        }
        _ => HelloOption::Other {
            kind,
            value: value.to_vec(),
        },
    })
}

fn is_known_option(kind: u16) -> bool {
    matches!(
        kind,
        option::HOLDTIME
            | option::LAN_PRUNE_DELAY
            | option::DR_PRIORITY
            | option::GENERATION_ID
            | option::ADDRESS_LIST
    )
}

fn is_known_type(kind: u8) -> bool {
    matches!(
        kind,
        kind::HELLO
            | kind::REGISTER
            | kind::REGISTER_STOP
            | kind::JOIN_PRUNE
            | kind::BOOTSTRAP
            | kind::ASSERT
            | kind::CANDIDATE_RP_ADVERTISEMENT
    )
}

impl Message {
    /// Reads the message in `b`, the whole PIM payload of one IP packet,
    /// sent from and to `endpoints`. The version must be 2 and the
    /// checksum right. A Register whose checksum covers the whole message
    /// is accepted too, as RFC 7761 asks. Every encoded address must have
    /// the family of `endpoints`. Every source must have a full mask, and
    /// the W bit only with the R bit. Every count must match the bytes
    /// that follow, and `b` must end where the message does, except for a
    /// Register or a type kept as [`Message::Other`], which run to the end.
    /// The rules on Join/Prune groups, Register packets and Bootstrap
    /// fragments in the module docs are checked too, and a Z bit where it
    /// has no meaning is read as clear.
    pub fn parse(b: &[u8], endpoints: &Endpoints) -> Result<Message, Error> {
        check_header(b, max_message(endpoints))?;
        let want = checksum(b, endpoints).ok_or(Error::Truncated)?;
        let got = u16::from_be_bytes([b[2], b[3]]);
        // RFC 7761 sets the IPv6 pseudo-header length of a Register to 8
        // even when the checksum covers the whole message. Some senders
        // use the whole length, so both are accepted. Over IPv4 there is no
        // pseudo-header, so one sum covers both.
        let whole_register = || {
            b[0] & 0x0f == kind::REGISTER
                && (checksum_matches(got, checksum_over(b, REGISTER_HEADER_LEN, endpoints))
                    || (matches!(endpoints, Endpoints::V6 { .. })
                        && checksum_matches(got, checksum_over(b, b.len(), endpoints))))
        };
        if !checksum_matches(got, want) && !whole_register() {
            return Err(Error::Checksum);
        }
        let mut r = Addresses {
            cursor: ByteReader::new(&b[HEADER_LEN..]),
            addr_len: endpoints.address_len(),
        };
        let message = match b[0] & 0x0f {
            kind::HELLO => {
                let mut options = Vec::new();
                while !r.cursor.is_empty() {
                    let kind = r.cursor.u16_be()?;
                    let len = r.cursor.u16_be()?;
                    let value = r.cursor.take(usize::from(len))?;
                    options.push(parse_hello_option(kind, value, r.addr_len)?);
                }
                Message::Hello(options)
            }
            kind::REGISTER => {
                let flags = r.cursor.u32_be()?;
                let packet = r.cursor.rest();
                check_inner(packet, r.addr_len)?;
                Message::Register(Register {
                    null: flags & 0x4000_0000 != 0,
                    packet: packet.to_vec(),
                })
            }
            kind::REGISTER_STOP => {
                let group = Group {
                    zone: false,
                    ..r.group()?
                };
                let source = r.unicast()?;
                Message::RegisterStop { group, source }
            }
            kind::JOIN_PRUNE => {
                let upstream = r.unicast()?;
                let _reserved = r.cursor.u8()?;
                let count = r.cursor.u8()?;
                let holdtime = r.cursor.u16_be()?;
                let mut groups = Vec::new();
                for _ in 0..count {
                    let group = Group {
                        zone: false,
                        ..r.group()?
                    };
                    let joined = r.cursor.u16_be()?;
                    let pruned = r.cursor.u16_be()?;
                    // Each source takes at least 8 bytes, so the lists
                    // grow only as the bytes allow.
                    let mut joins = Vec::new();
                    for _ in 0..joined {
                        joins.push(r.source()?);
                    }
                    let mut prunes = Vec::new();
                    for _ in 0..pruned {
                        prunes.push(r.source()?);
                    }
                    let g = JoinPruneGroup {
                        group,
                        joins,
                        prunes,
                    };
                    check_join_prune_group(&g)?;
                    groups.push(g);
                }
                Message::JoinPrune(JoinPrune {
                    upstream,
                    holdtime,
                    groups,
                })
            }
            kind::BOOTSTRAP => {
                let fragment_tag = r.cursor.u16_be()?;
                let hash_mask_len = r.cursor.u8()?;
                let priority = r.cursor.u8()?;
                let bsr = r.unicast()?;
                if hash_mask_len > full_mask(bsr) {
                    return Err(Error::MaskLen(hash_mask_len));
                }
                let mut groups: Vec<BootstrapGroup> = Vec::new();
                while !r.cursor.is_empty() {
                    let mut group = r.group()?;
                    // RFC 5059 section 4.1: the Z bit of every group but
                    // the first is ignored on receipt.
                    group.zone &= groups.is_empty();
                    let rp_count = r.cursor.u8()?;
                    let fragment_count = r.cursor.u8()?;
                    let _reserved = r.cursor.u16_be()?;
                    if fragment_count > rp_count {
                        return Err(Error::Count);
                    }
                    let mut rps = Vec::new();
                    for _ in 0..fragment_count {
                        let address = r.unicast()?;
                        let holdtime = r.cursor.u16_be()?;
                        let priority = r.cursor.u8()?;
                        let _reserved = r.cursor.u8()?;
                        rps.push(BootstrapRp {
                            address,
                            holdtime,
                            priority,
                        });
                    }
                    groups.push(BootstrapGroup {
                        group,
                        rp_count,
                        rps,
                    });
                }
                check_scope(&groups)?;
                let no_forward = b[1] & 0x80 != 0;
                Message::Bootstrap(Bootstrap {
                    no_forward,
                    fragment_tag,
                    hash_mask_len,
                    priority,
                    bsr,
                    groups,
                })
            }
            kind::ASSERT => {
                let group = Group {
                    zone: false,
                    ..r.group()?
                };
                let source = r.unicast()?;
                let pref = r.cursor.u32_be()?;
                let metric = r.cursor.u32_be()?;
                Message::Assert(Assert {
                    group,
                    source,
                    rpt: pref & 0x8000_0000 != 0,
                    metric_preference: pref & MAX_METRIC_PREFERENCE,
                    metric,
                })
            }
            kind::CANDIDATE_RP_ADVERTISEMENT => {
                let count = r.cursor.u8()?;
                let priority = r.cursor.u8()?;
                let holdtime = r.cursor.u16_be()?;
                let rp = r.unicast()?;
                let mut groups = Vec::new();
                for _ in 0..count {
                    groups.push(r.group()?);
                }
                Message::CandidateRp(CandidateRp {
                    priority,
                    holdtime,
                    rp,
                    groups,
                })
            }
            kind => Message::Other {
                kind,
                body: r.cursor.rest().to_vec(),
            },
        };
        r.cursor.finish()?;
        Ok(message)
    }

    /// The message's type.
    pub fn kind(&self) -> u8 {
        match self {
            Message::Hello(_) => kind::HELLO,
            Message::Register(_) => kind::REGISTER,
            Message::RegisterStop { .. } => kind::REGISTER_STOP,
            Message::JoinPrune(_) => kind::JOIN_PRUNE,
            Message::Bootstrap(_) => kind::BOOTSTRAP,
            Message::Assert(_) => kind::ASSERT,
            Message::CandidateRp(_) => kind::CANDIDATE_RP_ADVERTISEMENT,
            Message::Other { kind, .. } => *kind,
        }
    }

    /// Whether the message is sent to all PIM routers on the link, with a
    /// TTL of 1: Hello, Join/Prune, Bootstrap and Assert. The others go to
    /// one router's unicast address.
    pub fn is_link_local(&self) -> bool {
        matches!(
            self,
            Message::Hello(_) | Message::JoinPrune(_) | Message::Bootstrap(_) | Message::Assert(_)
        )
    }

    /// The size of the prepared [`Message::frame`], or why its fields
    /// cannot be encoded. It does not know the packet, so it does not check
    /// address families, a Register's packet or the IPv4 length limit;
    /// [`Message::frame`] does.
    pub fn encoded_len(&self) -> Result<usize, Error> {
        let mut n = Len(HEADER_LEN);
        match self {
            Message::Hello(options) => {
                for o in options {
                    let value = match o {
                        HelloOption::Holdtime(_) => 2,
                        HelloOption::LanPruneDelay {
                            propagation_delay, ..
                        } => {
                            if *propagation_delay > MAX_PROPAGATION_DELAY {
                                return Err(Error::Value);
                            }
                            4
                        }
                        HelloOption::DrPriority(_) | HelloOption::GenerationId(_) => 4,
                        HelloOption::AddressList(list) => {
                            let mut v = Len(0);
                            for a in list {
                                v.add(unicast_len(*a))?;
                            }
                            v.0
                        }
                        HelloOption::Other { kind, value } => {
                            if is_known_option(*kind) {
                                return Err(Error::Unwritable);
                            }
                            value.len()
                        }
                    };
                    if value > usize::from(u16::MAX) {
                        return Err(Error::Count);
                    }
                    n.add(4)?;
                    n.add(value)?;
                }
            }
            Message::Register(reg) => {
                n.add(4)?;
                n.add(reg.packet.len())?;
            }
            Message::RegisterStop { group, source } => {
                n.add(group_len(group)?)?;
                no_zone(group)?;
                n.add(unicast_len(*source))?;
            }
            Message::JoinPrune(jp) => {
                if jp.groups.len() > usize::from(u8::MAX) {
                    return Err(Error::Count);
                }
                n.add(unicast_len(jp.upstream))?;
                n.add(4)?;
                for g in &jp.groups {
                    if g.joins.len() > usize::from(u16::MAX)
                        || g.prunes.len() > usize::from(u16::MAX)
                    {
                        return Err(Error::Count);
                    }
                    n.add(group_len(&g.group)?)?;
                    no_zone(&g.group)?;
                    n.add(4)?;
                    for s in g.joins.iter().chain(&g.prunes) {
                        n.add(source_len(s)?)?;
                    }
                    check_join_prune_group(g)?;
                }
            }
            Message::Bootstrap(bs) => {
                if bs.hash_mask_len > full_mask(bs.bsr) {
                    return Err(Error::MaskLen(bs.hash_mask_len));
                }
                n.add(4)?;
                n.add(unicast_len(bs.bsr))?;
                for g in &bs.groups {
                    if g.rps.len() > usize::from(g.rp_count) {
                        return Err(Error::Count);
                    }
                    n.add(group_len(&g.group)?)?;
                    n.add(4)?;
                    for rp in &g.rps {
                        n.add(unicast_len(rp.address))?;
                        n.add(4)?;
                    }
                }
                check_scope(&bs.groups)?;
            }
            Message::Assert(a) => {
                if a.metric_preference > MAX_METRIC_PREFERENCE {
                    return Err(Error::Value);
                }
                n.add(group_len(&a.group)?)?;
                no_zone(&a.group)?;
                n.add(unicast_len(a.source))?;
                n.add(8)?;
            }
            Message::CandidateRp(c) => {
                // RFC 5059 section 4.2: a C-RP-Adv is never sent with no
                // groups.
                if c.groups.is_empty() || c.groups.len() > usize::from(u8::MAX) {
                    return Err(Error::Count);
                }
                n.add(4)?;
                n.add(unicast_len(c.rp))?;
                for g in &c.groups {
                    n.add(group_len(g)?)?;
                }
            }
            Message::Other { kind, body } => {
                if *kind > MAX_TYPE || is_known_type(*kind) {
                    return Err(Error::Unwritable);
                }
                n.add(body.len())?;
            }
        }
        Ok(n.0)
    }

    /// Checks that every encoded address in the message has the family of
    /// the packet, whose addresses are `addr_len` bytes, and that a
    /// Register carries a packet of that family.
    fn check_families(&self, addr_len: usize) -> Result<(), Error> {
        let f = |a: IpAddr| check_family(a, addr_len);
        match self {
            Message::Register(reg) => check_inner(&reg.packet, addr_len)?,
            Message::Hello(options) => {
                for o in options {
                    if let HelloOption::AddressList(list) = o {
                        list.iter().try_for_each(|a| f(*a))?;
                    }
                }
            }
            Message::Other { .. } => {}
            Message::RegisterStop { group, source } => {
                f(group.address)?;
                f(*source)?;
            }
            Message::JoinPrune(jp) => {
                f(jp.upstream)?;
                for g in &jp.groups {
                    f(g.group.address)?;
                    g.joins
                        .iter()
                        .chain(&g.prunes)
                        .try_for_each(|s| f(s.address))?;
                }
            }
            Message::Bootstrap(bs) => {
                f(bs.bsr)?;
                for g in &bs.groups {
                    f(g.group.address)?;
                    g.rps.iter().try_for_each(|rp| f(rp.address))?;
                }
            }
            Message::Assert(a) => {
                f(a.group.address)?;
                f(a.source)?;
            }
            Message::CandidateRp(c) => {
                f(c.rp)?;
                c.groups.iter().try_for_each(|g| f(g.address))?;
            }
        }
        Ok(())
    }

    /// Prepares a message frame, to go from and to `endpoints`, with the
    /// checksum filled in. It fails if a list has more entries than its
    /// count field holds, a group's mask length is longer than its
    /// address, a source's is not the full length, a source has the W bit
    /// without the R bit, an address is not in the family of `endpoints`,
    /// a field is above its largest value, an [`Message::Other`] or
    /// [`HelloOption::Other`] has a type this module reads, a rule of the
    /// module docs on Join/Prune groups, Register packets, Bootstrap
    /// fragments or Z bits is broken, a Candidate-RP-Advertisement has no
    /// groups, or the message would be longer than
    /// the IP family’s message limit. The output is not allocated before
    /// those checks pass.
    pub fn frame(&self, endpoints: &Endpoints) -> Result<Vec<u8>, Error> {
        let len = self.encoded_len()?;
        if len > max_message(endpoints) {
            return Err(Error::TooLong);
        }
        self.check_families(endpoints.address_len())?;
        let mut out = Vec::with_capacity(len);
        let no_forward = matches!(
            self,
            Message::Bootstrap(Bootstrap {
                no_forward: true,
                ..
            })
        );
        out.extend_from_slice(&[
            (VERSION << 4) | self.kind(),
            if no_forward { 0x80 } else { 0 },
            0,
            0,
        ]);
        match self {
            Message::Hello(options) => {
                for o in options {
                    out.extend_from_slice(&o.kind().to_be_bytes());
                    let at = out.len();
                    out.extend_from_slice(&[0, 0]);
                    match o {
                        HelloOption::Holdtime(t) => out.extend_from_slice(&t.to_be_bytes()),
                        HelloOption::LanPruneDelay {
                            tracking,
                            propagation_delay,
                            override_interval,
                        } => {
                            let d = propagation_delay | if *tracking { 0x8000 } else { 0 };
                            out.extend_from_slice(&d.to_be_bytes());
                            out.extend_from_slice(&override_interval.to_be_bytes());
                        }
                        HelloOption::DrPriority(v) | HelloOption::GenerationId(v) => {
                            out.extend_from_slice(&v.to_be_bytes())
                        }
                        HelloOption::AddressList(list) => {
                            list.iter().for_each(|a| put_unicast(&mut out, *a))
                        }
                        HelloOption::Other { value, .. } => out.extend_from_slice(value),
                    }
                    // Checked in encoded_len to fit in 16 bits.
                    let value_len = (out.len() - at - 2) as u16;
                    out[at..at + 2].copy_from_slice(&value_len.to_be_bytes());
                }
            }
            Message::Register(reg) => {
                let flags: u32 = if reg.null { 0x4000_0000 } else { 0 };
                out.extend_from_slice(&flags.to_be_bytes());
                out.extend_from_slice(&reg.packet);
            }
            Message::RegisterStop { group, source } => {
                put_group(&mut out, group);
                put_unicast(&mut out, *source);
            }
            Message::JoinPrune(jp) => {
                put_unicast(&mut out, jp.upstream);
                out.extend_from_slice(&[0, jp.groups.len() as u8]);
                out.extend_from_slice(&jp.holdtime.to_be_bytes());
                for g in &jp.groups {
                    put_group(&mut out, &g.group);
                    out.extend_from_slice(&(g.joins.len() as u16).to_be_bytes());
                    out.extend_from_slice(&(g.prunes.len() as u16).to_be_bytes());
                    for s in g.joins.iter().chain(&g.prunes) {
                        put_source(&mut out, s);
                    }
                }
            }
            Message::Bootstrap(bs) => {
                out.extend_from_slice(&bs.fragment_tag.to_be_bytes());
                out.extend_from_slice(&[bs.hash_mask_len, bs.priority]);
                put_unicast(&mut out, bs.bsr);
                for g in &bs.groups {
                    put_group(&mut out, &g.group);
                    out.extend_from_slice(&[g.rp_count, g.rps.len() as u8, 0, 0]);
                    for rp in &g.rps {
                        put_unicast(&mut out, rp.address);
                        out.extend_from_slice(&rp.holdtime.to_be_bytes());
                        out.extend_from_slice(&[rp.priority, 0]);
                    }
                }
            }
            Message::Assert(a) => {
                put_group(&mut out, &a.group);
                put_unicast(&mut out, a.source);
                let pref = a.metric_preference | if a.rpt { 0x8000_0000 } else { 0 };
                out.extend_from_slice(&pref.to_be_bytes());
                out.extend_from_slice(&a.metric.to_be_bytes());
            }
            Message::CandidateRp(c) => {
                out.extend_from_slice(&[c.groups.len() as u8, c.priority]);
                out.extend_from_slice(&c.holdtime.to_be_bytes());
                put_unicast(&mut out, c.rp);
                for g in &c.groups {
                    put_group(&mut out, g);
                }
            }
            Message::Other { body, .. } => out.extend_from_slice(body),
        }
        // The length was checked above, so the checksum is always there.
        let c = checksum(&out, endpoints).unwrap_or(0);
        out[2..4].copy_from_slice(&c.to_be_bytes());
        Ok(out)
    }
}

/// A running message length that fails once it passes [`MAX_MESSAGE`].
struct Len(usize);

impl Len {
    fn add(&mut self, n: usize) -> Result<(), Error> {
        self.0 = self
            .0
            .checked_add(n)
            .filter(|&t| t <= MAX_MESSAGE)
            .ok_or(Error::TooLong)?;
        Ok(())
    }
}

fn address_len(a: IpAddr) -> usize {
    match a {
        IpAddr::V4(_) => 4,
        IpAddr::V6(_) => 16,
    }
}

fn unicast_len(a: IpAddr) -> usize {
    2 + address_len(a)
}

fn check_mask(a: IpAddr, mask_len: u8) -> Result<usize, Error> {
    if mask_len > full_mask(a) {
        return Err(Error::MaskLen(mask_len));
    }
    Ok(4 + address_len(a))
}

fn group_len(g: &Group) -> Result<usize, Error> {
    check_mask(g.address, g.mask_len)
}

/// Checks that a group outside the Bootstrap mechanism has no Z bit: RFC
/// 7761 section 4.9.1 says to send it as zero there.
fn no_zone(g: &Group) -> Result<(), Error> {
    if g.zone { Err(Error::Zone) } else { Ok(()) }
}

fn source_len(s: &Source) -> Result<usize, Error> {
    if s.mask_len != full_mask(s.address) {
        return Err(Error::MaskLen(s.mask_len));
    }
    if s.wildcard && !s.rpt {
        return Err(Error::SourceFlags);
    }
    Ok(4 + address_len(s.address))
}

fn family_of(a: IpAddr) -> u8 {
    match a {
        IpAddr::V4(_) => family::IPV4,
        IpAddr::V6(_) => family::IPV6,
    }
}

/// Checks that `a` is in the family whose addresses are `addr_len` bytes.
fn check_family(a: IpAddr, addr_len: usize) -> Result<(), Error> {
    if address_len(a) == addr_len {
        Ok(())
    } else {
        Err(Error::FamilyMismatch(family_of(a)))
    }
}

fn put_family(out: &mut Vec<u8>, a: IpAddr) {
    out.extend_from_slice(&[family_of(a), 0]);
}

fn put_address(out: &mut Vec<u8>, a: IpAddr) {
    match a {
        IpAddr::V4(v) => out.extend_from_slice(&v.octets()),
        IpAddr::V6(v) => out.extend_from_slice(&v.octets()),
    }
}

fn put_unicast(out: &mut Vec<u8>, a: IpAddr) {
    put_family(out, a);
    put_address(out, a);
}

fn put_group(out: &mut Vec<u8>, g: &Group) {
    put_family(out, g.address);
    let flags = if g.bidirectional { 0x80 } else { 0 } | if g.zone { 0x01 } else { 0 };
    out.extend_from_slice(&[flags, g.mask_len]);
    put_address(out, g.address);
}

fn put_source(out: &mut Vec<u8>, s: &Source) {
    put_family(out, s.address);
    let flags = if s.sparse { 0x04 } else { 0 }
        | if s.wildcard { 0x02 } else { 0 }
        | if s.rpt { 0x01 } else { 0 };
    out.extend_from_slice(&[flags, s.mask_len]);
    put_address(out, s.address);
}

fictionet::codec_from!(Error, Truncated, |_| Error::Truncated);

fictionet::codec_from!(Error, Trailing, |error| Error::Trailing {
    remaining: error.0
});

