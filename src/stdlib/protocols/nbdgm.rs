//! NetBIOS Datagram Service: reading and writing datagram packets, with
//! no I/O.
//!
//! On a Windows network, machines send each other short one-way messages
//! by NetBIOS name on UDP port 138. The best known are the browser
//! announcements: every few minutes a machine tells its workgroup that it
//! is there and what it serves, so it shows up in Network Neighborhood.
//! A datagram goes to one name (a direct unique datagram), to every
//! member of a group name such as a workgroup (a direct group datagram),
//! or to everyone (a broadcast datagram). Where a datagram is relayed by a
//! datagram distribution server (an NBDD), a node can ask it whether a
//! name can be reached (a query), and the server reports names it cannot
//! deliver to (an error packet). This module follows RFC 1001 and
//! RFC 1002, section 4.4.
//!
//! A NetBIOS name is 16 bytes: up to 15 characters, padded with spaces,
//! and a suffix byte that says what the name is for (`0x00` for a
//! workstation, `0x1D` for a workgroup's master browser). On the wire each
//! byte becomes two letters from `A` to `P`, one per half byte; see
//! [`Name`]. The 32 letters are the first label of a
//! DNS-style name, and an optional scope follows as more labels.
//!
//! A datagram too long for one packet is sent in fragments. The first has
//! the first flag set, each but the last has the more flag set, and each
//! carries the total length and an offset into the encoded names plus user
//! data. [`Body::Fragment`] keeps those bytes raw. A [`Reassembler`] checks
//! contiguous coverage and decodes the names only when the whole region is
//! present. [`Packet::split`] cuts a complete datagram into these fragments.
//! The former format with repeated names and per-fragment lengths is not
//! supported.
//!
//! What a datagram carries is kept as raw bytes. Browser announcements
//! are SMB mailslot messages to `\MAILSLOT\BROWSE`; reading them is up to
//! world code ([`Packet::carries_smb`] says whether the bytes start with
//! an SMB header).
//!
//! Nothing here reads a socket. A world that plays the machines on a LAN
//! reads each datagram from its UDP socket, passes it to
//! [`Packet::parse`], and writes the bytes of [`Packet::write`] back.
//! The service runs over UDP, one packet per datagram, so there is no
//! stream decoder.
//!
//! Writers refuse oversized or invalid values without changing the destination.
//!
//! ```
//! use fictionet::stdlib::codec::Wire;
//! use fictionet::stdlib::protocols::nbdgm::{Body, DatagramKind, Name, Packet, Reassembler};
//! use std::net::Ipv4Addr;
//!
//! // The agent's machine tells the workgroup's master browser it exists.
//! let announcement = b"\xffSMB%rest of the announcement".to_vec();
//! let sent = Packet::datagram(
//!     DatagramKind::DirectGroup,
//!     0x8001,
//!     Ipv4Addr::new(10, 0, 0, 9),
//!     138,
//!     Name::new("laptop", 0x00),
//!     Name::new("WORKGROUP", 0x1d),
//!     announcement.clone(),
//! );
//! let bytes = sent.to_bytes().unwrap();
//! // A 14-byte header, two 34-byte names, then the data.
//! assert_eq!(bytes.len(), 14 + 34 + 34 + announcement.len());
//! // A direct group datagram, the first fragment, from a B node.
//! assert_eq!(bytes[..4], [0x11, 0x02, 0x80, 0x01]);
//! // The first-level encoding: L (0x4c) becomes "EM".
//! assert_eq!(&bytes[14..17], b"\x20EM");
//!
//! // The world reads it back, as the master browser would.
//! let got = Packet::parse(&bytes).unwrap();
//! assert!(got.carries_smb());
//! let Body::Datagram(d) = &got.body else { panic!("not a datagram") };
//! assert_eq!(d.destination, Name::new("WORKGROUP", 0x1d));
//! assert_eq!(d.source.to_string(), "LAPTOP<00>");
//! assert_eq!(d.data, announcement);
//!
//! // Fragment sizes and offsets count the names as well as the user data.
//! let mut reassembler = Reassembler::new();
//! let mut whole = None;
//! for fragment in sent.split(80).unwrap() {
//!     let bytes = fragment.to_bytes().unwrap();
//!     whole = reassembler.push(Packet::parse(&bytes).unwrap());
//! }
//! assert_eq!(whole, Some(sent));
//! ```

use fictionet::stdlib::codec::{Wire, be16, write_checked};
use fictionet::stdlib::protocols::netbios::{self, ENCODED_LEN, NAME_LEN};

use std::net::Ipv4Addr;

/// The UDP port the datagram service listens on.
pub const PORT: u16 = 138;
/// The length of the header every packet starts with: type, flags, id,
/// source address and source port.
pub const HEADER_LEN: usize = 10;
/// The length of a datagram's header: the common header, then the length
/// and offset fields.
pub const DATAGRAM_HEADER_LEN: usize = HEADER_LEN + 4;
/// The length of an error packet: the common header and the error code.
pub const ERROR_LEN: usize = HEADER_LEN + 1;
/// The longest packet this module reads or writes: the most bytes one UDP
/// datagram over IPv4 can carry. A longer packet is refused.
pub const MAX_PACKET: usize = 65_507;
/// The most encoded name and user-data bytes a [`Reassembler`] puts back
/// together. The total length field is 16 bits.
pub const MAX_REASSEMBLED: usize = 65_535;
/// The most datagrams a [`Reassembler`] holds partly put together. When
/// one more starts, the oldest is dropped.
pub const MAX_PENDING: usize = 16;

/// Message types: the first byte of every packet.
pub mod msg_type {
    /// A datagram to a unique name.
    pub const DIRECT_UNIQUE: u8 = 0x10;
    /// A datagram to a group name.
    pub const DIRECT_GROUP: u8 = 0x11;
    /// A datagram to every name.
    pub const BROADCAST: u8 = 0x12;
    /// A datagram server could not deliver a datagram.
    pub const ERROR: u8 = 0x13;
    /// Asks a datagram server whether it can deliver to a name.
    pub const QUERY_REQUEST: u8 = 0x14;
    /// The server can deliver to the name.
    pub const POSITIVE_QUERY_RESPONSE: u8 = 0x15;
    /// The server cannot deliver to the name.
    pub const NEGATIVE_QUERY_RESPONSE: u8 = 0x16;
}

/// Bits of the flags byte.
pub mod flag {
    /// More fragments of this datagram follow.
    pub const MORE: u8 = 0x01;
    /// This is the first fragment, and maybe the only one.
    pub const FIRST: u8 = 0x02;
    /// The two bits that say what kind of node sent the packet.
    pub const NODE_TYPE: u8 = 0x0c;
    /// Bits the RFC reserves, which must be zero. Readers ignore them.
    pub const RESERVED: u8 = 0xf0;
}

/// A NetBIOS name, with its scope.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Name {
    /// The 16 bytes: up to 15 characters padded with spaces, then the
    /// suffix.
    pub bytes: [u8; NAME_LEN],
    /// The scope labels. Writers refuse empty labels, labels above
    /// [`MAX_LABEL`](netbios::MAX_LABEL), and names above
    /// [`MAX_NAME_LEN`](netbios::MAX_NAME_LEN).
    pub scope: Vec<Vec<u8>>,
}

impl Name {
    /// The name `name` with suffix `suffix` and no scope. The name is put
    /// in uppercase, as Windows does, cut to 15 bytes, and padded with
    /// spaces.
    pub fn new(name: &str, suffix: u8) -> Name {
        Name {
            bytes: netbios::name_bytes(name.as_bytes(), suffix),
            scope: Vec::new(),
        }
    }

    /// The name `*` followed by zero bytes, which broadcast datagrams are
    /// sent to.
    pub fn wildcard() -> Name {
        Name {
            bytes: netbios::wildcard_bytes(),
            scope: Vec::new(),
        }
    }

    /// This name with the scope `scope`, given with dots between labels.
    /// Empty labels are skipped. Other labels are kept as given, so the
    /// writer refuses labels above [`MAX_LABEL`](netbios::MAX_LABEL) and names above
    /// [`MAX_NAME_LEN`](netbios::MAX_NAME_LEN).
    pub fn with_scope(mut self, scope: &str) -> Name {
        self.scope = netbios::dotted_labels(scope);
        self
    }

    /// The name's characters, without the suffix or the padding spaces.
    pub fn name(&self) -> &[u8] {
        netbios::base(&self.bytes)
    }

    /// The suffix: the last byte, which says what the name is for.
    pub fn suffix(&self) -> u8 {
        self.bytes[NAME_LEN - 1]
    }

    /// Reads an uncompressed name and how many bytes it took.
    fn parse_prefix(b: &[u8]) -> Result<(Name, usize), Error> {
        let prefix = netbios::read_name(b, Error::Truncated, Error::Name)?;
        Ok((
            Name {
                bytes: prefix.bytes,
                scope: prefix.scope,
            },
            prefix.len,
        ))
    }
}

impl std::fmt::Display for Name {
    /// The name as Windows tools print it, such as `FILES<20>`, with the
    /// scope after a dot. Bytes that are not printable ASCII are written
    /// as `\xNN`.
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        netbios::write_display(f, &self.bytes, &self.scope)
    }
}

/// What kind of node sent a packet: the flags' SNT field.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum NodeType {
    /// A broadcast node, which finds names by asking the whole LAN.
    B,
    /// A point-to-point node, which asks a name server.
    P,
    /// A mixed node, which broadcasts first and then asks a name server.
    M,
    /// A datagram distribution server, relaying for another node.
    Nbdd,
}

impl NodeType {
    /// The node type the two bits `v` stand for. Higher bits are ignored.
    pub fn from_bits(v: u8) -> NodeType {
        match v & 3 {
            0 => NodeType::B,
            1 => NodeType::P,
            2 => NodeType::M,
            _ => NodeType::Nbdd,
        }
    }

    /// The two bits that stand for this node type.
    pub fn bits(self) -> u8 {
        match self {
            NodeType::B => 0,
            NodeType::P => 1,
            NodeType::M => 2,
            NodeType::Nbdd => 3,
        }
    }
}

/// The flags byte.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Flags {
    /// More fragments of this datagram follow.
    pub more: bool,
    /// This is the first fragment, and maybe the only one.
    pub first: bool,
    /// What kind of node sent the packet.
    pub node_type: NodeType,
}

impl Flags {
    /// The flags of a datagram sent whole by a B node: first, no more.
    pub fn whole() -> Flags {
        Flags {
            more: false,
            first: true,
            node_type: NodeType::B,
        }
    }

    /// The flags read from `v`. The reserved bits are ignored.
    pub fn from_byte(v: u8) -> Flags {
        Flags {
            more: v & flag::MORE != 0,
            first: v & flag::FIRST != 0,
            node_type: NodeType::from_bits((v & flag::NODE_TYPE) >> 2),
        }
    }

    /// The flags as a byte, with the reserved bits zero.
    pub fn to_byte(self) -> u8 {
        let mut v = self.node_type.bits() << 2;
        if self.first {
            v |= flag::FIRST;
        }
        if self.more {
            v |= flag::MORE;
        }
        v
    }
}

/// Who a datagram is for, from its message type.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum DatagramKind {
    /// One unique name.
    DirectUnique,
    /// Every member of a group name.
    DirectGroup,
    /// Every name.
    Broadcast,
}

impl DatagramKind {
    /// The message type byte for this kind.
    pub fn msg_type(self) -> u8 {
        match self {
            DatagramKind::DirectUnique => msg_type::DIRECT_UNIQUE,
            DatagramKind::DirectGroup => msg_type::DIRECT_GROUP,
            DatagramKind::Broadcast => msg_type::BROADCAST,
        }
    }
}

/// A complete datagram with decoded names.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Datagram {
    /// Who it is for.
    pub kind: DatagramKind,
    /// The name it is from.
    pub source: Name,
    /// The name it is for.
    pub destination: Name,
    /// The data, such as an SMB browser announcement, as raw bytes. A
    /// packet writer refuses data that does not fit in [`MAX_PACKET`] with the
    /// names and header. Use [`Packet::split`] for larger datagrams.
    pub data: Vec<u8>,
}

impl Datagram {
    /// Reads both names and keeps the remaining bytes as user data.
    fn decode(kind: DatagramKind, bytes: &[u8]) -> Result<Self, Error> {
        let (source, used) = Name::parse_prefix(bytes)?;
        let (destination, used2) = Name::parse_prefix(&bytes[used..])?;
        Ok(Self {
            kind,
            source,
            destination,
            data: bytes[used + used2..].to_vec(),
        })
    }

    /// Writes both names, refusing totals above [`MAX_REASSEMBLED`] with the data.
    fn names(&self) -> Result<Vec<u8>, Error> {
        let mut bytes = self.source.to_bytes()?;
        self.destination.write(&mut bytes)?;
        if self.data.len() > MAX_REASSEMBLED - bytes.len() {
            return Err(Error::Unwritable);
        }
        Ok(bytes)
    }

    /// Writes both names and data, refusing totals above [`MAX_REASSEMBLED`].
    fn encode(&self) -> Result<Vec<u8>, Error> {
        let mut bytes = self.names()?;
        bytes.extend_from_slice(&self.data);
        Ok(bytes)
    }
}

/// Raw bytes from a fragmented datagram's encoded names and user data.
/// The packet's flags identify the first and last fragments. Names are
/// decoded only after [`Reassembler`] has all the bytes.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Fragment {
    /// Who the datagram is for.
    pub kind: DatagramKind,
    /// The total encoded name and user-data length, repeated in every fragment.
    pub total_length: u16,
    /// The offset of these bytes into the encoded names and user data.
    pub offset: u16,
    /// This fragment's bytes, without the 14-byte datagram header.
    pub data: Vec<u8>,
}

impl Fragment {
    /// Checks the fragment's extent and flags against the declared total length.
    fn validate(total_length: u16, offset: u16, length: usize, flags: Flags) -> Result<(), Error> {
        if length > MAX_PACKET - DATAGRAM_HEADER_LEN {
            return Err(Error::TooLong(DATAGRAM_HEADER_LEN + length));
        }
        let end = usize::from(offset) + length;
        let total = usize::from(total_length);
        if end > total {
            return Err(Error::Length {
                field: total_length,
                actual: end,
            });
        }
        if !flags.more && end < total {
            return Err(Error::Truncated);
        }
        if length == 0 || flags.first != (offset == 0) || (flags.more && end == total) {
            return Err(Error::Fragment);
        }
        Ok(())
    }
}

/// Why a datagram server could not deliver a datagram.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum ErrorCode {
    /// The destination name is not registered anywhere (0x82).
    DestinationNameNotPresent,
    /// The source name was not well formed (0x83).
    InvalidSourceName,
    /// The destination name was not well formed (0x84).
    InvalidDestinationName,
    /// A code the RFC does not define, kept as it came.
    Other(u8),
}

impl ErrorCode {
    /// The error code `c` stands for.
    pub fn from_code(c: u8) -> ErrorCode {
        match c {
            0x82 => ErrorCode::DestinationNameNotPresent,
            0x83 => ErrorCode::InvalidSourceName,
            0x84 => ErrorCode::InvalidDestinationName,
            other => ErrorCode::Other(other),
        }
    }

    /// The code's byte.
    pub fn code(self) -> u8 {
        match self {
            ErrorCode::DestinationNameNotPresent => 0x82,
            ErrorCode::InvalidSourceName => 0x83,
            ErrorCode::InvalidDestinationName => 0x84,
            ErrorCode::Other(c) => c,
        }
    }
}

/// What a packet holds after the common header.
#[derive(Clone, Debug, PartialEq, Eq)]
pub enum Body {
    /// A complete direct unique, direct group or broadcast datagram.
    Datagram(Datagram),
    /// Raw bytes of a datagram that needs reassembly.
    Fragment(Fragment),
    /// A datagram server could not deliver a datagram.
    Error(ErrorCode),
    /// Asks a datagram server whether it can deliver to this name.
    QueryRequest(Name),
    /// The server can deliver to this name.
    PositiveQueryResponse(Name),
    /// The server cannot deliver to this name.
    NegativeQueryResponse(Name),
}

impl Body {
    /// The message type byte for this body.
    pub fn msg_type(&self) -> u8 {
        match self {
            Body::Datagram(d) => d.kind.msg_type(),
            Body::Fragment(f) => f.kind.msg_type(),
            Body::Error(_) => msg_type::ERROR,
            Body::QueryRequest(_) => msg_type::QUERY_REQUEST,
            Body::PositiveQueryResponse(_) => msg_type::POSITIVE_QUERY_RESPONSE,
            Body::NegativeQueryResponse(_) => msg_type::NEGATIVE_QUERY_RESPONSE,
        }
    }
}

/// One datagram service packet.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Packet {
    /// The flags byte.
    pub flags: Flags,
    /// Chosen by the sender. Every fragment of one datagram has the same
    /// id, and a server's reply copies it.
    pub id: u16,
    /// The address of the node the datagram came from. A datagram server
    /// relaying it keeps the first sender's address here.
    pub source_ip: Ipv4Addr,
    /// The UDP port of the node the datagram came from.
    pub source_port: u16,
    /// What the packet holds.
    pub body: Body,
}

/// Why bytes are not a datagram service packet.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// The value cannot be written without changing it.
    Unwritable,
    /// The packet ended before a field it needs, or a last fragment ends
    /// before the declared total length.
    Truncated,
    /// The packet is longer than [`MAX_PACKET`].
    TooLong(usize),
    /// The message type is not one the RFC defines.
    MsgType(u8),
    /// A fragment extends past the declared total length.
    Length {
        /// What the length field says.
        field: u16,
        /// The fragment offset plus its byte length.
        actual: usize,
    },
    /// A fragment is empty, its first flag disagrees with its offset, or
    /// its more flag is set despite reaching the declared total length.
    Fragment,
    /// A name is not well formed: its first label is not 32 letters from
    /// `A` to `P`, a label is too long or a pointer, or it passes
    /// [`MAX_NAME_LEN`](netbios::MAX_NAME_LEN).
    Name,
    /// Bytes follow the end of an error, query or response packet.
    Trailing(usize),
}

fictionet::error_display!(Error, f, {
    Error::Unwritable => f.write_str("value cannot be written without changing it"),
    Error::Truncated => f.write_str("packet ends early"),
    Error::TooLong(n) => write!(f, "packet of {n} bytes, over {MAX_PACKET}"),
    Error::MsgType(t) => write!(f, "unknown message type {t:#04x}"),
    Error::Length { field, actual } => {
        write!(
            f,
            "length field {field}, but fragment ends at {actual}"
        )
    }
    Error::Fragment => f.write_str("invalid fragment flags, offset or empty data"),
    Error::Name => f.write_str("malformed NetBIOS name"),
    Error::Trailing(n) => write!(f, "{n} bytes after the end of the packet"),
});

impl Packet {
    /// A datagram sent whole, from a B node.
    pub fn datagram(
        kind: DatagramKind,
        id: u16,
        source_ip: Ipv4Addr,
        source_port: u16,
        source: Name,
        destination: Name,
        data: Vec<u8>,
    ) -> Packet {
        Packet {
            flags: Flags::whole(),
            id,
            source_ip,
            source_port,
            body: Body::Datagram(Datagram {
                kind,
                source,
                destination,
                data,
            }),
        }
    }

    /// The complete datagram this packet holds, or `None` for a raw fragment,
    /// error, query or response packet.
    pub fn as_datagram(&self) -> Option<&Datagram> {
        match &self.body {
            Body::Datagram(d) => Some(d),
            _ => None,
        }
    }

    /// Whether this is a datagram whose data starts with an SMB header
    /// (`0xFF` then `SMB`), as browser announcements and other mailslot
    /// messages do.
    pub fn carries_smb(&self) -> bool {
        matches!(&self.body, Body::Datagram(d) if d.data.starts_with(b"\xffSMB"))
    }

    /// The answer a datagram server at `ip` and `port` gives this query
    /// request: positive if it can deliver to the name (`present`), and
    /// negative if not. It has the request's id and name, and flags for a
    /// whole packet from a server. It returns `None` if this is not a
    /// query request.
    pub fn query_response(&self, ip: Ipv4Addr, port: u16, present: bool) -> Option<Packet> {
        let Body::QueryRequest(name) = &self.body else {
            return None;
        };
        let body = if present {
            Body::PositiveQueryResponse(name.clone())
        } else {
            Body::NegativeQueryResponse(name.clone())
        };
        Some(Packet {
            flags: server_flags(),
            id: self.id,
            source_ip: ip,
            source_port: port,
            body,
        })
    }

    /// The error packet a datagram server at `ip` and `port` sends when it
    /// cannot deliver this packet, with the packet's id.
    pub fn error(&self, ip: Ipv4Addr, port: u16, code: ErrorCode) -> Packet {
        Packet {
            flags: server_flags(),
            id: self.id,
            source_ip: ip,
            source_port: port,
            body: Body::Error(code),
        }
    }

    /// Splits a complete datagram's encoded names and user data into fragments.
    /// `max_fragment` counts bytes after the 14-byte header. It is clamped to
    /// fit both names in the first packet and to stay within [`MAX_PACKET`].
    /// Every fragment keeps the same total length, which includes both names.
    /// Refuses totals above [`MAX_REASSEMBLED`], invalid names and flags that
    /// do not describe a complete datagram. Raw fragments are refused; other
    /// packet types come back as one packet.
    pub fn split(&self, max_fragment: usize) -> Result<Vec<Packet>, Error> {
        let d = match &self.body {
            Body::Datagram(d) => d,
            Body::Fragment(_) => return Err(Error::Unwritable),
            _ => return Ok(vec![self.clone()]),
        };
        if !self.flags.first || self.flags.more {
            return Err(Error::Unwritable);
        }
        let bytes = d.encode()?;
        let names = bytes.len() - d.data.len();
        let size = max_fragment.clamp(names, MAX_PACKET - DATAGRAM_HEADER_LEN);
        if bytes.len() <= size {
            return Ok(vec![self.clone()]);
        }
        let mut out = Vec::with_capacity(bytes.len().div_ceil(size));
        for (i, chunk) in bytes.chunks(size).enumerate() {
            // The total is at most MAX_REASSEMBLED, so every offset fits.
            let offset = i * size;
            out.push(Packet {
                flags: Flags {
                    more: offset + chunk.len() < bytes.len(),
                    first: i == 0,
                    node_type: self.flags.node_type,
                },
                id: self.id,
                source_ip: self.source_ip,
                source_port: self.source_port,
                body: Body::Fragment(Fragment {
                    kind: d.kind,
                    total_length: bytes.len() as u16,
                    offset: offset as u16,
                    data: chunk.to_vec(),
                }),
            });
        }
        Ok(out)
    }
}

/// The flags a datagram server sends a reply with.
fn server_flags() -> Flags {
    Flags {
        more: false,
        first: true,
        node_type: NodeType::Nbdd,
    }
}

/// One datagram partly put back together.
#[derive(Debug)]
struct Pending {
    first: Packet,
    data: Vec<u8>,
}

/// Puts fragmented datagrams back together. Pass each datagram packet
/// as it comes; it hands back each datagram once its last fragment is in.
/// Fragments of one datagram share a source address, port and id, and
/// must come in order. A gap, overlap, invalid extent, changed total length,
/// kind or node type drops the pending datagram. A new first fragment replaces
/// the pending datagram with the same key. Names are decoded after exact
/// coverage of the declared total. Invalid names drop the completed datagram.
/// It holds at most [`MAX_PENDING`] datagrams, each at most
/// [`MAX_REASSEMBLED`] encoded name and user-data bytes.
#[derive(Debug, Default)]
pub struct Reassembler {
    pending: Vec<Pending>,
}

impl Reassembler {
    /// A reassembler holding nothing.
    pub fn new() -> Reassembler {
        Reassembler::default()
    }

    /// Takes one packet. It returns a complete [`Body::Datagram`] with the
    /// first flag set and the more flag clear once all bytes are present.
    /// A valid complete datagram comes straight back. Invalid fragments drop
    /// matching pending state. Packets that are not datagrams are ignored.
    pub fn push(&mut self, mut packet: Packet) -> Option<Packet> {
        if !matches!(packet.body, Body::Datagram(_) | Body::Fragment(_)) {
            return None;
        }
        let key = (packet.source_ip, packet.source_port, packet.id);
        let at = self
            .pending
            .iter()
            .position(|p| (p.first.source_ip, p.first.source_port, p.first.id) == key);
        if let Body::Datagram(d) = &packet.body {
            if let Some(i) = at {
                self.pending.remove(i);
            }
            return (packet.flags.first && !packet.flags.more && d.names().is_ok())
                .then_some(packet);
        }
        let Body::Fragment(d) = &mut packet.body else {
            return None;
        };
        if Fragment::validate(d.total_length, d.offset, d.data.len(), packet.flags).is_err()
            || (packet.flags.first && !packet.flags.more)
        {
            if let Some(i) = at {
                self.pending.remove(i);
            }
            return None;
        }
        if packet.flags.first {
            if let Some(i) = at {
                self.pending.remove(i);
            }
            if self.pending.len() >= MAX_PENDING {
                self.pending.remove(0);
            }
            // The bytes move out of the first fragment, so they are held once.
            let data = std::mem::take(&mut d.data);
            self.pending.push(Pending {
                first: packet,
                data,
            });
            return None;
        }
        let i = at?;
        let p = &mut self.pending[i];
        let Body::Fragment(start) = &p.first.body else {
            return None;
        };
        if usize::from(d.offset) != p.data.len()
            || d.total_length != start.total_length
            || d.kind != start.kind
            || packet.flags.node_type != p.first.flags.node_type
        {
            self.pending.remove(i);
            return None;
        }
        p.data.extend_from_slice(&d.data);
        if packet.flags.more {
            return None;
        }
        let kind = d.kind;
        let Pending { mut first, data } = self.pending.remove(i);
        first.flags.more = false;
        first.body = Body::Datagram(Datagram::decode(kind, &data).ok()?);
        Some(first)
    }

    /// How many datagrams are partly put together.
    pub fn pending(&self) -> usize {
        self.pending.len()
    }
}

impl Wire for Name {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads one uncompressed NetBIOS name and scope. Refuses pointers, invalid
    /// first-level labels, oversized names and trailing bytes.
    fn parse(b: &[u8]) -> Result<Name, Error> {
        let (value, used) = Self::parse_prefix(b)?;
        if used != b.len() {
            return Err(Error::Trailing(b.len() - used));
        }
        Ok(value)
    }

    /// Appends the uncompressed name. Refuses empty or oversized scope labels and
    /// names above [`MAX_NAME_LEN`](netbios::MAX_NAME_LEN). Leaves the destination
    /// unchanged on error.
    fn write(&self, dst: &mut Vec<u8>) -> Result<(), Error> {
        netbios::write_name(dst, &self.bytes, &self.scope).map_err(|_| Error::Unwritable)
    }
}

impl Wire for Packet {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads the packet in `b`, which must be one whole UDP datagram.
    /// Keeps fragments raw and decodes names only for complete datagrams.
    /// Refuses invalid fragment extents, flags, malformed names or trailing input.
    fn parse(b: &[u8]) -> Result<Packet, Error> {
        if b.len() > MAX_PACKET {
            return Err(Error::TooLong(b.len()));
        }
        let ty = *b.first().ok_or(Error::Truncated)?;
        if !(msg_type::DIRECT_UNIQUE..=msg_type::NEGATIVE_QUERY_RESPONSE).contains(&ty) {
            return Err(Error::MsgType(ty));
        }
        if b.len() < HEADER_LEN {
            return Err(Error::Truncated);
        }
        let flags = Flags::from_byte(b[1]);
        let id = be16(b, 2).ok_or(Error::Truncated)?;
        let source_ip = Ipv4Addr::new(b[4], b[5], b[6], b[7]);
        let source_port = be16(b, 8).ok_or(Error::Truncated)?;
        let rest = &b[HEADER_LEN..];
        let body = match ty {
            msg_type::DIRECT_UNIQUE | msg_type::DIRECT_GROUP | msg_type::BROADCAST => {
                let kind = match ty {
                    msg_type::DIRECT_UNIQUE => DatagramKind::DirectUnique,
                    msg_type::DIRECT_GROUP => DatagramKind::DirectGroup,
                    _ => DatagramKind::Broadcast,
                };
                if rest.len() < 4 {
                    return Err(Error::Truncated);
                }
                let total_length = be16(rest, 0).ok_or(Error::Truncated)?;
                let offset = be16(rest, 2).ok_or(Error::Truncated)?;
                let data = &rest[4..];
                Fragment::validate(total_length, offset, data.len(), flags)?;
                if flags.first && !flags.more {
                    Body::Datagram(Datagram::decode(kind, data)?)
                } else {
                    Body::Fragment(Fragment {
                        kind,
                        total_length,
                        offset,
                        data: data.to_vec(),
                    })
                }
            }
            msg_type::ERROR => {
                let (&code, extra) = rest.split_first().ok_or(Error::Truncated)?;
                if !extra.is_empty() {
                    return Err(Error::Trailing(extra.len()));
                }
                Body::Error(ErrorCode::from_code(code))
            }
            _ => {
                let (name, used) = Name::parse_prefix(rest)?;
                if used < rest.len() {
                    return Err(Error::Trailing(rest.len() - used));
                }
                match ty {
                    msg_type::QUERY_REQUEST => Body::QueryRequest(name),
                    msg_type::POSITIVE_QUERY_RESPONSE => Body::PositiveQueryResponse(name),
                    _ => Body::NegativeQueryResponse(name),
                }
            }
        };
        Ok(Packet {
            flags,
            id,
            source_ip,
            source_port,
            body,
        })
    }

    /// Appends one packet. Refuses invalid names, fragment extents, oversized data and
    /// values that would change on reading. Leaves the destination unchanged on error.
    fn write(&self, dst: &mut Vec<u8>) -> Result<(), Error> {
        let mut out = Vec::with_capacity(DATAGRAM_HEADER_LEN + 2 * (ENCODED_LEN + 2));
        out.push(self.body.msg_type());
        out.push(self.flags.to_byte());
        out.extend_from_slice(&self.id.to_be_bytes());
        out.extend_from_slice(&self.source_ip.octets());
        out.extend_from_slice(&self.source_port.to_be_bytes());
        match &self.body {
            Body::Datagram(d) => {
                let bytes = d.encode()?;
                if bytes.len() > MAX_PACKET - DATAGRAM_HEADER_LEN {
                    return Err(Error::Unwritable);
                }
                out.extend_from_slice(&(bytes.len() as u16).to_be_bytes());
                out.extend_from_slice(&0u16.to_be_bytes());
                out.extend_from_slice(&bytes);
            }
            Body::Fragment(f) => {
                Fragment::validate(f.total_length, f.offset, f.data.len(), self.flags)
                    .map_err(|_| Error::Unwritable)?;
                out.extend_from_slice(&f.total_length.to_be_bytes());
                out.extend_from_slice(&f.offset.to_be_bytes());
                out.extend_from_slice(&f.data);
            }
            Body::Error(code) => out.push(code.code()),
            Body::QueryRequest(n)
            | Body::PositiveQueryResponse(n)
            | Body::NegativeQueryResponse(n) => n.write(&mut out)?,
        }
        write_checked(self, |_| Ok(out), Self::parse, Error::Unwritable, dst)
    }
}

