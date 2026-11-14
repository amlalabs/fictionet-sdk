//! NetBIOS Name Service: reading and answering name queries,
//! registrations and node status requests, with no I/O.
//!
//! On a Windows network, machines find each other by NetBIOS name as well
//! as by DNS. A machine that wants `FILES` broadcasts a name query to UDP
//! port 137, and whoever owns the name answers with its address. Machines
//! register their names the same way, and anyone can ask a machine for the
//! list of names it holds (a node status request). This module follows
//! RFC 1001 and RFC 1002.
//!
//! A NetBIOS name is 16 bytes: up to 15 characters, padded with spaces,
//! and a suffix byte that says what the name is for (`0x20` for a file
//! server, `0x00` for a workstation). On the wire each byte becomes two
//! letters from `A` to `P`, one per half byte. RFC 1001 calls this the
//! first-level encoding; see [`Name`]. The 32 letters are the
//! first label of a DNS-style name, and an optional scope follows it as
//! more labels. Packets are laid out like DNS messages, and may point back
//! to a name written earlier in the packet instead of repeating it.
//!
//! Encoding functions and name limits live in [`netbios`].
//! Their paths here are kept so existing imports and copies still compile.
//!
//! Nothing here reads a socket. A world that plays the machines on a LAN
//! reads each datagram from its UDP socket, passes it to
//! [`Packet::parse`], reads what it asks with [`Packet::request`], and
//! builds the answer with a method such as [`Packet::query_response`].
//! Which names exist, and who owns them, is up to world code. NBNS runs
//! over UDP, one packet per datagram, so there is no stream decoder.
//!
//! Writers refuse oversized or invalid values without changing the destination.
//! Query and node-status reply constructors cut their owner or name lists
//! to fit [`MAX_DATAGRAM`] and set TC when they cut a list, as RFC 1002 asks.
//! Writers preserve the chosen records and TC flag, up to [`MAX_PACKET`].
//!
//! ```
//! use fictionet::stdlib::codec::Wire;
//! use fictionet::stdlib::protocols::nbns::{Name, NbEntry, NodeType, Packet, RData, Request};
//! use std::net::Ipv4Addr;
//!
//! // The agent's machine broadcasts a query for the file server FILES.
//! let query = Packet::name_query(0x1234, Name::new("files", 0x20), true);
//! let bytes = query.to_bytes().unwrap();
//! assert_eq!(bytes.len(), 50);
//! assert_eq!(bytes[..4], [0x12, 0x34, 0x01, 0x10]);
//! // The first-level encoding: F (0x46) becomes "EG", and I (0x49) "EJ".
//! assert_eq!(&bytes[12..17], b"\x20EGEJ");
//!
//! // The world owns FILES at 10.0.0.5. Other names get no answer, as on a
//! // real LAN, where only the owner of a name answers a broadcast.
//! let owner = NbEntry { group: false, node_type: NodeType::B, address: Ipv4Addr::new(10, 0, 0, 5) };
//! let asked = Packet::parse(&bytes).unwrap();
//! let reply = match asked.request() {
//!     Ok(Request::NameQuery { name }) if name == Name::new("FILES", 0x20) => {
//!         Some(asked.query_response(name, 300_000, vec![owner]))
//!     }
//!     _ => None,
//! };
//!
//! let answer = Packet::parse(&reply.unwrap().to_bytes().unwrap()).unwrap();
//! assert!(answer.response);
//! assert_eq!(answer.id, 0x1234);
//! assert_eq!(answer.answers[0].data, RData::Nb(vec![owner]));
//! ```

use fictionet::stdlib::codec::{Wire, be16, write_checked};
use fictionet::stdlib::protocols::netbios;

use std::net::Ipv4Addr;

use fictionet::stdlib::protocols::netbios::{MAX_NAME_LEN, NAME_LEN, decode_first_level};

/// The UDP port the name service listens on.
pub const PORT: u16 = 137;
/// The length of the header every packet starts with.
pub const HEADER_LEN: usize = 12;
/// The largest packet read or written here: the IPv4 UDP payload limit.
pub const MAX_PACKET: usize = 65_507;
/// The 576-byte datagram budget from RFC 1002 section 4.2.1.1.
/// Query and node-status reply constructors cut their lists to this budget
/// and set TC. Writers preserve all fields and allow up to [`MAX_PACKET`].
pub const MAX_DATAGRAM: usize = 576;
/// The largest section allowed here. Readers and writers refuse larger counts.
pub const MAX_RECORDS: usize = 64;
/// The most pointers one name may follow before it ends.
pub const MAX_POINTERS: usize = 16;
/// The most bytes of data one record may carry: what its 16-bit length
/// field can count.
pub const MAX_RDATA: usize = 65_535;
/// The most addresses one NB record may carry.
pub const MAX_NB_ENTRIES: usize = MAX_RDATA / NB_ENTRY_LEN;
/// The length of one address in an NB record: flags and an IPv4 address.
pub const NB_ENTRY_LEN: usize = 6;
/// The most names one node status response may list: its count is a byte.
pub const MAX_NODE_NAMES: usize = 255;
/// The length of one name in a node status response: the 16-byte name
/// and its flags.
pub const NODE_NAME_LEN: usize = NAME_LEN + 2;
/// The length of the statistics block RFC 1002 puts after the names in a
/// node status response.
pub const STATISTICS_LEN: usize = 46;

/// Record and question types this module reads.
pub mod rr_type {
    /// An IPv4 address, in a redirect response.
    pub const A: u16 = 0x0001;
    /// A name server, in a redirect response.
    pub const NS: u16 = 0x0002;
    /// No data, in a negative query response.
    pub const NULL: u16 = 0x000a;
    /// A NetBIOS name and the addresses that own it.
    pub const NB: u16 = 0x0020;
    /// The names a node holds, for a node status request.
    pub const NBSTAT: u16 = 0x0021;
}

/// The Internet class, the only class NBNS uses.
pub const CLASS_IN: u16 = 0x0001;

/// Result codes a response carries.
pub mod rcode {
    /// The request worked.
    pub const OK: u8 = 0x0;
    /// The request was badly formed.
    pub const FMT_ERR: u8 = 0x1;
    /// The server failed.
    pub const SRV_ERR: u8 = 0x2;
    /// The name does not exist.
    pub const NAM_ERR: u8 = 0x3;
    /// The request is not supported.
    pub const IMP_ERR: u8 = 0x4;
    /// The server will not register this name for this host.
    pub const RFS_ERR: u8 = 0x5;
    /// Another node owns the name.
    pub const ACT_ERR: u8 = 0x6;
    /// The name is in conflict.
    pub const CFT_ERR: u8 = 0x7;
}

/// The bits of a name's flags in a node status response.
pub mod name_flags {
    /// The name is a group name, not a unique one.
    pub const GROUP: u16 = 0x8000;
    /// The two bits of the owner's node type, read as a `NodeType`.
    pub const NODE_TYPE: u16 = 0x6000;
    /// The name is being deleted.
    pub const DEREGISTER: u16 = 0x1000;
    /// The name is in conflict.
    pub const CONFLICT: u16 = 0x0800;
    /// The name is active. Every listed name has this set.
    pub const ACTIVE: u16 = 0x0400;
    /// The name is the node's permanent name.
    pub const PERMANENT: u16 = 0x0200;
}

/// A NetBIOS name, with its scope.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Name {
    /// The 16 bytes: up to 15 characters padded with spaces, then the
    /// suffix.
    pub bytes: [u8; NAME_LEN],
    /// The scope labels. Writers refuse empty labels, labels above [`MAX_LABEL`](netbios::MAX_LABEL),
    /// and names above [`MAX_NAME_LEN`].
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

    /// The name `*` followed by zero bytes, which node status requests
    /// ask about to mean "whoever you are".
    pub fn wildcard() -> Name {
        Name {
            bytes: netbios::wildcard_bytes(),
            scope: Vec::new(),
        }
    }

    /// This name with the scope `scope`, given with dots between labels.
    /// Empty labels are skipped. Other labels are kept as given, so the
    /// writer refuses labels above [`MAX_LABEL`](netbios::MAX_LABEL) and names above
    /// [`MAX_NAME_LEN`].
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
}

/// Appends valid labels and the final zero to a name. Refuses empty or
/// oversized labels and names above [`MAX_NAME_LEN`].
fn put_labels<'a>(out: &mut Vec<u8>, labels: impl Iterator<Item = &'a [u8]>) -> Result<(), Error> {
    netbios::write_labels(out, labels).map_err(|_| Error::Unwritable)
}

impl std::fmt::Display for Name {
    /// The name as Windows tools print it, such as `FILES<20>`, with the
    /// scope after a dot. Bytes that are not printable ASCII are written
    /// as `\xNN`.
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        netbios::write_display(f, &self.bytes, &self.scope)
    }
}

/// The name a resource record is about. Most records are about a NetBIOS
/// name. RFC 1002 also has records about ordinary domain names: the
/// authority and additional records of a redirect (section 4.2.15) name
/// a domain and its name server, and a WACK about a request without a
/// name carries the null name, a single zero byte (section 4.2.16).
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum RrName {
    /// A NetBIOS name, whose first label is first-level encoded.
    NetBios(Name),
    /// Any other name, as its labels, such as `["NETBIOS", "COM"]`. No
    /// labels is the null name. A writer writes the labels by the rules
    /// of [`Name::scope`]. A first label of 32 letters from `A` to
    /// `P` is refused here; use [`RrName::NetBios`].
    Domain(Vec<Vec<u8>>),
}

impl RrName {
    /// The null name: a single zero byte.
    pub fn null() -> RrName {
        RrName::Domain(Vec::new())
    }

    /// The domain name `name`, given with dots between labels, split by
    /// the rules of [`Name::with_scope`].
    pub fn domain(name: &str) -> RrName {
        RrName::Domain(netbios::dotted_labels(name))
    }

    /// The NetBIOS name, if this is one.
    pub fn netbios(&self) -> Option<&Name> {
        match self {
            RrName::NetBios(n) => Some(n),
            RrName::Domain(_) => None,
        }
    }
}

impl From<Name> for RrName {
    fn from(name: Name) -> RrName {
        RrName::NetBios(name)
    }
}

impl PartialEq<Name> for RrName {
    fn eq(&self, other: &Name) -> bool {
        self.netbios() == Some(other)
    }
}

impl std::fmt::Display for RrName {
    /// A NetBIOS name as [`Name`] prints it. A domain name with dots
    /// between its labels, and the null name as `.`.
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            RrName::NetBios(n) => n.fmt(f),
            RrName::Domain(labels) if labels.is_empty() => f.write_str("."),
            RrName::Domain(labels) => {
                for (i, label) in labels.iter().enumerate() {
                    if i > 0 {
                        f.write_str(".")?;
                    }
                    netbios::write_text(f, label)?;
                }
                Ok(())
            }
        }
    }
}

/// What a packet does: the header's opcode.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Opcode {
    /// 0: a name query or node status request.
    Query,
    /// 5: register a name.
    Registration,
    /// 6: release a name.
    Release,
    /// 7: wait for acknowledgment; a server needs more time.
    Wack,
    /// 8: refresh a registered name.
    Refresh,
    /// Any other opcode. Built with a value listed above, it reads back
    /// as that variant. 9 is also a refresh: RFC 1002 lists refresh as
    /// 8 but draws the refresh request with 9, and Windows sends 9.
    /// [`Packet::request`] reads both as [`Request::Refresh`]. 15 is a
    /// multi-homed registration, which this module does not answer.
    Other(u8),
}

impl Opcode {
    /// The opcode for the 4-bit value `v`. Only the low 4 bits are read.
    pub fn from_bits(v: u8) -> Opcode {
        match v & 0x0f {
            0 => Opcode::Query,
            5 => Opcode::Registration,
            6 => Opcode::Release,
            7 => Opcode::Wack,
            8 => Opcode::Refresh,
            v => Opcode::Other(v),
        }
    }

    /// The opcode's 4-bit value. Only the low 4 bits of
    /// [`Opcode::Other`] are kept.
    pub fn bits(self) -> u8 {
        match self {
            Opcode::Query => 0,
            Opcode::Registration => 5,
            Opcode::Release => 6,
            Opcode::Wack => 7,
            Opcode::Refresh => 8,
            Opcode::Other(v) => v & 0x0f,
        }
    }
}

/// The header's flags. The two reserved bits are not kept, and are
/// written as zero.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct Flags {
    /// AA: the responder owns the name or is the name server for it.
    pub authoritative: bool,
    /// TC: the packet was cut to fit a datagram.
    pub truncated: bool,
    /// RD: the requester wants a name server to do the work for it.
    pub recursion_desired: bool,
    /// RA: the name server can do the work for the requester.
    pub recursion_available: bool,
    /// B: the packet was broadcast.
    pub broadcast: bool,
}

impl Flags {
    fn from_bits(v: u16) -> Flags {
        Flags {
            authoritative: v & 0x40 != 0,
            truncated: v & 0x20 != 0,
            recursion_desired: v & 0x10 != 0,
            recursion_available: v & 0x08 != 0,
            broadcast: v & 0x01 != 0,
        }
    }

    fn bits(self) -> u16 {
        u16::from(self.authoritative) << 6
            | u16::from(self.truncated) << 5
            | u16::from(self.recursion_desired) << 4
            | u16::from(self.recursion_available) << 3
            | u16::from(self.broadcast)
    }
}

/// How a node finds names: the two-bit owner node type.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum NodeType {
    /// B node: by broadcast.
    B,
    /// P node: by asking a name server.
    P,
    /// M node: broadcast first, then a name server.
    M,
    /// H node: a name server first, then broadcast. RFC 1002 reserves
    /// this value. Windows uses it for H nodes.
    H,
}

impl NodeType {
    /// The node type for the two bits `v`. Only the low 2 bits are read.
    pub fn from_bits(v: u16) -> NodeType {
        match v & 3 {
            0 => NodeType::B,
            1 => NodeType::P,
            2 => NodeType::M,
            _ => NodeType::H,
        }
    }

    /// The node type's two bits.
    pub fn bits(self) -> u16 {
        match self {
            NodeType::B => 0,
            NodeType::P => 1,
            NodeType::M => 2,
            NodeType::H => 3,
        }
    }
}

/// One owner of a name in an NB record: who holds it, and at what
/// address. The flags' reserved bits are not kept, and are written as
/// zero.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct NbEntry {
    /// The name is a group name, which many nodes can hold.
    pub group: bool,
    /// The owner's node type.
    pub node_type: NodeType,
    /// The owner's IPv4 address.
    pub address: Ipv4Addr,
}

impl NbEntry {
    fn parse(b: &[u8]) -> Result<NbEntry, Error> {
        let flags = be16(b, 0).ok_or(Error::Truncated)?;
        Ok(NbEntry {
            group: flags & 0x8000 != 0,
            node_type: NodeType::from_bits(flags >> 13),
            address: Ipv4Addr::new(b[2], b[3], b[4], b[5]),
        })
    }

    fn write(&self, out: &mut Vec<u8>) {
        let flags = u16::from(self.group) << 15 | self.node_type.bits() << 13;
        out.extend_from_slice(&flags.to_be_bytes());
        out.extend_from_slice(&self.address.octets());
    }
}

/// One name in a node status response.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct NodeName {
    /// The 16-byte name, as in [`Name::bytes`]. It is not encoded, and
    /// carries no scope.
    pub bytes: [u8; NAME_LEN],
    /// The name's flags; see [`name_flags`].
    pub flags: u16,
}

impl NodeName {
    /// An active unique name owned by a B node.
    pub fn unique(name: &Name) -> NodeName {
        NodeName {
            bytes: name.bytes,
            flags: name_flags::ACTIVE,
        }
    }

    /// An active group name owned by a B node.
    pub fn group(name: &Name) -> NodeName {
        NodeName {
            bytes: name.bytes,
            flags: name_flags::ACTIVE | name_flags::GROUP,
        }
    }
}

/// The data of an NBSTAT record: the names a node holds, and its
/// statistics. The default has no names and [`STATISTICS_LEN`] zero
/// bytes of statistics.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct NodeStatus {
    /// The node names. Writers refuse more than [`MAX_NODE_NAMES`].
    pub names: Vec<NodeName>,
    /// The statistics block, kept in full. RFC 1002 specifies
    /// [`STATISTICS_LEN`] bytes, starting with the node's six-byte unit ID
    /// (its MAC address). Some senders use fewer or more. Writers refuse
    /// an oversized packet.
    pub statistics: Vec<u8>,
}

impl Default for NodeStatus {
    fn default() -> NodeStatus {
        NodeStatus {
            names: Vec::new(),
            statistics: vec![0; STATISTICS_LEN],
        }
    }
}

impl NodeStatus {
    /// The unit ID at the start of the statistics, if they hold one.
    pub fn unit_id(&self) -> Option<[u8; 6]> {
        self.statistics.get(..6)?.try_into().ok()
    }
}

/// A record's data, read by its type.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum RData {
    /// Type NB with a length that is a multiple of 6: the name's owners.
    /// The writer refuses more than [`MAX_NB_ENTRIES`] entries.
    Nb(Vec<NbEntry>),
    /// Type NBSTAT whose names fit its length: a node's names.
    NodeStatus(NodeStatus),
    /// Type NS: the name of a name server, in a redirect (RFC 1002
    /// section 4.2.15), as its labels. A reader follows its pointers, so
    /// it does not depend on where it sits in the packet. A packet whose
    /// NS data is not one name is refused. A writer writes the labels by
    /// the rules of [`Name::scope`].
    Ns(Vec<Vec<u8>>),
    /// Other record data, including malformed NB or NBSTAT data such as WACK.
    /// Names within it are not followed. Writers refuse type NS, oversized data,
    /// and NB or NBSTAT bytes that would read as another variant.
    Other {
        /// The record type; see [`rr_type`].
        rr_type: u16,
        /// The data.
        data: Vec<u8>,
    },
}

impl RData {
    /// The record type this data is written with.
    pub fn rr_type(&self) -> u16 {
        match self {
            RData::Nb(_) => rr_type::NB,
            RData::NodeStatus(_) => rr_type::NBSTAT,
            RData::Ns(_) => rr_type::NS,
            RData::Other { rr_type, .. } => *rr_type,
        }
    }

    fn parse(rr: u16, data: &[u8]) -> Result<RData, Error> {
        if rr == rr_type::NB && data.len().is_multiple_of(NB_ENTRY_LEN) {
            return Ok(RData::Nb(
                data.as_chunks::<NB_ENTRY_LEN>()
                    .0
                    .iter()
                    .map(|e| NbEntry::parse(e))
                    .collect::<Result<_, _>>()?,
            ));
        }
        if rr == rr_type::NBSTAT
            && let Some((&n, rest)) = data.split_first()
            && let Some(names) = rest.get(..usize::from(n) * NODE_NAME_LEN)
        {
            let names = names
                .as_chunks::<NODE_NAME_LEN>()
                .0
                .iter()
                .map(|c| {
                    let mut bytes = [0u8; NAME_LEN];
                    bytes.copy_from_slice(&c[..NAME_LEN]);
                    Ok(NodeName {
                        bytes,
                        flags: be16(c, NAME_LEN).ok_or(Error::Truncated)?,
                    })
                })
                .collect::<Result<_, Error>>()?;
            let statistics = rest[usize::from(n) * NODE_NAME_LEN..].to_vec();
            return Ok(RData::NodeStatus(NodeStatus { names, statistics }));
        }
        Ok(RData::Other {
            rr_type: rr,
            data: data.to_vec(),
        })
    }

    /// Appends complete record data. Refuses oversized or ambiguous values.
    fn write_data(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        match self {
            RData::Nb(entries) => {
                if entries.len() > MAX_NB_ENTRIES {
                    return Err(Error::Unwritable);
                }
                for entry in entries {
                    entry.write(out);
                }
            }
            RData::NodeStatus(status) => {
                if status.names.len() > MAX_NODE_NAMES || status.statistics.len() > MAX_RDATA {
                    return Err(Error::Unwritable);
                }
                out.push(status.names.len() as u8);
                for name in &status.names {
                    out.extend_from_slice(&name.bytes);
                    out.extend_from_slice(&name.flags.to_be_bytes());
                }
                out.extend_from_slice(&status.statistics);
            }
            RData::Ns(labels) => put_labels(out, labels.iter().map(Vec::as_slice))?,
            RData::Other { rr_type, data } => {
                if *rr_type == rr_type::NS || data.len() > MAX_RDATA {
                    return Err(Error::Unwritable);
                }
                out.extend_from_slice(data);
            }
        }
        if out.len() > MAX_RDATA {
            return Err(Error::Unwritable);
        }
        Ok(())
    }
}

/// One entry of the question section.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Question {
    /// The name asked about.
    pub name: Name,
    /// [`rr_type::NB`] for a name query or registration,
    /// [`rr_type::NBSTAT`] for a node status request.
    pub qtype: u16,
    /// The class: [`CLASS_IN`].
    pub class: u16,
}

/// One resource record, in the answer, authority or additional section.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Record {
    /// The name the record is about: almost always a NetBIOS name.
    pub name: RrName,
    /// The class: [`CLASS_IN`].
    pub class: u16,
    /// How long, in seconds, the name holds.
    pub ttl: u32,
    /// The data, which also gives the record's type.
    pub data: RData,
}

impl Record {
    /// Appends a complete record, using earlier names when possible.
    fn write_record(
        &self,
        out: &mut Vec<u8>,
        written: &std::collections::HashMap<Vec<u8>, u16>,
    ) -> Result<Option<Vec<u8>>, Error> {
        let full = put_name(out, self.name.to_bytes()?, written);
        let mut data = Vec::new();
        self.data.write_data(&mut data)?;
        out.extend_from_slice(&self.data.rr_type().to_be_bytes());
        out.extend_from_slice(&self.class.to_be_bytes());
        out.extend_from_slice(&self.ttl.to_be_bytes());
        out.extend_from_slice(&(data.len() as u16).to_be_bytes());
        out.extend_from_slice(&data);
        Ok(full)
    }
}

/// Writes the name `wire` to `out`, the bytes of an entry that starts at
/// the beginning of `out`. A name written in full earlier, as listed in
/// `written`, becomes a two-byte pointer to it. It returns the name's
/// bytes if it wrote the name in full.
fn put_name(
    out: &mut Vec<u8>,
    wire: Vec<u8>,
    written: &std::collections::HashMap<Vec<u8>, u16>,
) -> Option<Vec<u8>> {
    if let Some(at) = written.get(&wire) {
        out.extend_from_slice(&(0xc000 | at).to_be_bytes());
        return None;
    }
    out.extend_from_slice(&wire);
    Some(wire)
}

/// Notes that the name `full` was written in full at offset `at`, if a
/// pointer can reach it: pointers hold 14 bits.
fn remember(
    written: &mut std::collections::HashMap<Vec<u8>, u16>,
    full: Option<Vec<u8>>,
    at: usize,
) {
    if let (Some(wire), Ok(at)) = (full, u16::try_from(at))
        && at <= 0x3fff
    {
        written.insert(wire, at);
    }
}

/// Why a datagram is not an NBNS packet, or why a packet is not a request
/// [`Packet::request`] can read.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// Bytes follow a complete [`Name`] or [`RrName`].
    Trailing(usize),
    /// The value cannot be written without changing it.
    Unwritable,
    /// The packet ends before its header, a name or a record does.
    Truncated,
    /// The datagram is longer than [`MAX_PACKET`].
    TooLong(usize),
    /// Expanded names make the re-encoded packet exceed [`MAX_PACKET`].
    ExpansionTooLong,
    /// A section counts more entries than [`MAX_RECORDS`].
    TooManyRecords(u16),
    /// A label's length byte starts with the bits 01 or 10, which mark
    /// neither a label nor a pointer.
    BadLabel(u8),
    /// A pointer does not point back to an earlier byte, or a name
    /// follows more than [`MAX_POINTERS`] of them. The value is the
    /// pointer's offset.
    BadPointer(u16),
    /// A name's first label is not 32 letters from `A` to `P`, or the
    /// name is empty.
    BadFirstLevel,
    /// A name is longer than [`MAX_NAME_LEN`].
    NameTooLong,
    /// The data of an NS record is not exactly one name.
    BadNsData,
    /// The packet is a response. A server does not answer it.
    NotRequest,
    /// The packet lacks one question of the right type and class
    /// [`CLASS_IN`], or a registration, refresh or release lacks the one
    /// additional record that says who asks: an NB record for the
    /// question's name, of class [`CLASS_IN`], with one owner. A server
    /// may answer [`rcode::FMT_ERR`].
    BadRequest,
    /// The opcode is not one this module answers. A server may answer
    /// [`rcode::IMP_ERR`].
    Unsupported(Opcode),
}

fictionet::error_display!(Error, f, {
    Error::Trailing(n) => write!(f, "{n} bytes after the unit"),
    Error::Unwritable => f.write_str("value cannot be written without changing it"),
    Error::Truncated => f.write_str("packet ends early"),
    Error::ExpansionTooLong => write!(f, "expanded packet exceeds {MAX_PACKET} bytes"),
    Error::TooLong(n) => write!(f, "datagram of {n} bytes, over {MAX_PACKET}"),
    Error::TooManyRecords(n) => write!(f, "section of {n} entries, over {MAX_RECORDS}"),
    Error::BadLabel(b) => write!(f, "label length byte {b:#04x}"),
    Error::BadPointer(p) => write!(f, "pointer to offset {p} goes forward or loops"),
    Error::BadFirstLevel => f.write_str("first label is not a first-level encoded name"),
    Error::NameTooLong => write!(f, "name longer than {MAX_NAME_LEN} bytes"),
    Error::BadNsData => f.write_str("NS record data is not one name"),
    Error::NotRequest => f.write_str("packet is a response"),
    Error::BadRequest => f.write_str("request lacks its question or NB record"),
    Error::Unsupported(o) => write!(f, "opcode {} is not supported", o.bits()),
});

/// One NBNS packet.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Packet {
    /// The transaction ID, chosen by the requester and copied into the
    /// response.
    pub id: u16,
    /// Whether this is a response, not a request.
    pub response: bool,
    /// What the packet does.
    pub opcode: Opcode,
    /// The header's flags.
    pub flags: Flags,
    /// The result code; see [`rcode`]. Values above 15 are refused.
    pub rcode: u8,
    /// The question section. Writers refuse sections above [`MAX_RECORDS`]
    /// or packets above [`MAX_PACKET`]. The TC flag is preserved.
    pub questions: Vec<Question>,
    /// The answer section.
    pub answers: Vec<Record>,
    /// The authority section.
    pub authority: Vec<Record>,
    /// The additional section.
    pub additional: Vec<Record>,
}

/// What a request asks, read by [`Packet::request`].
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Request {
    /// Who owns `name`, and at what address?
    NameQuery {
        /// The name asked about.
        name: Name,
    },
    /// Which names does the node holding `name` have? The name is often
    /// [`Name::wildcard`].
    NodeStatus {
        /// The name asked about.
        name: Name,
    },
    /// Register `name` for the owner in `entry`, for `ttl` seconds. The
    /// request has RD set (RFC 1002 section 4.2.2).
    Registration {
        /// The name to register.
        name: Name,
        /// How long the registration should last, in seconds.
        ttl: u32,
        /// The node claiming it.
        entry: NbEntry,
    },
    /// A name overwrite request or demand (RFC 1002 section 4.2.3): a
    /// registration with RD clear. A B node sends it once it has
    /// registered `name` by broadcast without a challenge, to make the
    /// name its own. A node that owns the name may answer it as a
    /// conflicting registration.
    Overwrite {
        /// The name to take.
        name: Name,
        /// How long the registration should last, in seconds.
        ttl: u32,
        /// The node taking it.
        entry: NbEntry,
    },
    /// Refresh the registration of `name` for `ttl` seconds more. The
    /// opcode is 8 or 9. The answer is a registration response.
    Refresh {
        /// The name to refresh.
        name: Name,
        /// How long the registration should last, in seconds.
        ttl: u32,
        /// The node that holds it.
        entry: NbEntry,
    },
    /// Release `name`: the node in `entry` gives it up.
    Release {
        /// The name to release.
        name: Name,
        /// The node giving it up.
        entry: NbEntry,
    },
}

impl Request {
    /// The name the request is about: the question's name.
    pub fn name(&self) -> &Name {
        match self {
            Request::NameQuery { name }
            | Request::NodeStatus { name }
            | Request::Registration { name, .. }
            | Request::Overwrite { name, .. }
            | Request::Refresh { name, .. }
            | Request::Release { name, .. } => name,
        }
    }
}

impl Packet {
    /// The header's second 16 bits: the response bit, opcode, flags and
    /// result code.
    fn header_word(&self) -> u16 {
        u16::from(self.response) << 15
            | u16::from(self.opcode.bits()) << 11
            | self.flags.bits() << 4
            | u16::from(self.rcode & 0x0f)
    }

    /// What this packet asks, for a world that answers requests.
    pub fn request(&self) -> Result<Request, Error> {
        if self.response {
            return Err(Error::NotRequest);
        }
        let [q] = &self.questions[..] else {
            return Err(Error::BadRequest);
        };
        if q.class != CLASS_IN {
            return Err(Error::BadRequest);
        }
        let name = q.name.clone();
        // RFC 1002 sections 4.2.2 to 4.2.4 and 4.2.9: one additional
        // record, for the question's name, of class IN, with one owner.
        let nb = || match &self.additional[..] {
            [r] if q.qtype == rr_type::NB && r.name == q.name && r.class == CLASS_IN => {
                match &r.data {
                    RData::Nb(e) => match &e[..] {
                        [e] => Ok((r.ttl, *e)),
                        _ => Err(Error::BadRequest),
                    },
                    _ => Err(Error::BadRequest),
                }
            }
            _ => Err(Error::BadRequest),
        };
        match self.opcode {
            Opcode::Query => match q.qtype {
                rr_type::NB => Ok(Request::NameQuery { name }),
                rr_type::NBSTAT => Ok(Request::NodeStatus { name }),
                _ => Err(Error::BadRequest),
            },
            Opcode::Registration if !self.flags.recursion_desired => {
                nb().map(|(ttl, entry)| Request::Overwrite { name, ttl, entry })
            }
            Opcode::Registration => {
                nb().map(|(ttl, entry)| Request::Registration { name, ttl, entry })
            }
            Opcode::Refresh | Opcode::Other(9) => {
                nb().map(|(ttl, entry)| Request::Refresh { name, ttl, entry })
            }
            Opcode::Release => nb().map(|(_, entry)| Request::Release { name, entry }),
            other => Err(Error::Unsupported(other)),
        }
    }

    /// A request with one question and nothing else.
    fn asking(id: u16, opcode: Opcode, flags: Flags, name: Name, qtype: u16) -> Packet {
        Packet {
            id,
            response: false,
            opcode,
            flags,
            rcode: rcode::OK,
            questions: vec![Question {
                name,
                qtype,
                class: CLASS_IN,
            }],
            answers: Vec::new(),
            authority: Vec::new(),
            additional: Vec::new(),
        }
    }

    /// A name query for `name`, as RFC 1002 section 4.2.12 lays it out.
    /// It asks a name server to do the work (RD), and is marked broadcast
    /// if `broadcast` is set.
    pub fn name_query(id: u16, name: Name, broadcast: bool) -> Packet {
        let flags = Flags {
            recursion_desired: true,
            broadcast,
            ..Flags::default()
        };
        Packet::asking(id, Opcode::Query, flags, name, rr_type::NB)
    }

    /// A node status request about `name`, sent straight to one node.
    pub fn node_status_query(id: u16, name: Name) -> Packet {
        Packet::asking(id, Opcode::Query, Flags::default(), name, rr_type::NBSTAT)
    }

    /// A request to register `name` for `entry`, for `ttl` seconds: the
    /// question, and an NB record in the additional section.
    pub fn registration(id: u16, name: Name, ttl: u32, entry: NbEntry, broadcast: bool) -> Packet {
        let flags = Flags {
            recursion_desired: true,
            broadcast,
            ..Flags::default()
        };
        let mut p = Packet::asking(id, Opcode::Registration, flags, name.clone(), rr_type::NB);
        p.additional.push(Record {
            name: name.into(),
            class: CLASS_IN,
            ttl,
            data: RData::Nb(vec![entry]),
        });
        p
    }

    /// A request to release `name`, held by `entry`.
    pub fn release(id: u16, name: Name, entry: NbEntry, broadcast: bool) -> Packet {
        let flags = Flags {
            broadcast,
            ..Flags::default()
        };
        let mut p = Packet::asking(id, Opcode::Release, flags, name.clone(), rr_type::NB);
        p.additional.push(Record {
            name: name.into(),
            class: CLASS_IN,
            ttl: 0,
            data: RData::Nb(vec![entry]),
        });
        p
    }

    /// A response to this request with one answer record: the same ID,
    /// the response bit, AA and RD set, and the opcode and result code
    /// given. A world can change any field before writing it.
    fn reply(&self, opcode: Opcode, code: u8, record: Record) -> Packet {
        Packet {
            id: self.id,
            response: true,
            opcode,
            flags: Flags {
                authoritative: true,
                recursion_desired: true,
                ..Flags::default()
            },
            rcode: code,
            questions: Vec::new(),
            answers: vec![record],
            authority: Vec::new(),
            additional: Vec::new(),
        }
    }

    /// The positive answer to a name query: `name` is held by `owners`
    /// for `ttl` seconds. AA and RD are set, whatever the query had
    /// (RFC 1002 section 4.2.13). Cuts the owner list to fit [`MAX_DATAGRAM`]
    /// and sets TC when owners are omitted. An invalid name remains unwritable.
    pub fn query_response(&self, name: Name, ttl: u32, mut owners: Vec<NbEntry>) -> Packet {
        let limit = reply_list_limit(&name, 0, NB_ENTRY_LEN);
        let truncated = owners.len() > limit;
        owners.truncate(limit);
        let record = Record {
            name: name.into(),
            class: CLASS_IN,
            ttl,
            data: RData::Nb(owners),
        };
        let mut p = self.reply(Opcode::Query, rcode::OK, record);
        p.flags.truncated = truncated;
        p
    }

    /// The negative answer to a name query, with result code `code`,
    /// usually [`rcode::NAM_ERR`]. AA and RD are set (RFC 1002 section
    /// 4.2.14). An end node sends none for a broadcast query. It stays
    /// silent.
    pub fn negative_query_response(&self, name: Name, code: u8) -> Packet {
        let data = RData::Other {
            rr_type: rr_type::NULL,
            data: Vec::new(),
        };
        let record = Record {
            name: name.into(),
            class: CLASS_IN,
            ttl: 0,
            data,
        };
        self.reply(Opcode::Query, code, record)
    }

    /// The answer to a node status request: the node holds `names`, and
    /// its unit ID (MAC address) is `unit_id`. The other statistics are
    /// zero (RFC 1002 section 4.2.18). `name` is the name asked about.
    /// Cuts the name list to fit [`MAX_DATAGRAM`] and sets TC when names
    /// are omitted. An invalid name remains unwritable.
    pub fn node_status_response(
        &self,
        name: Name,
        mut names: Vec<NodeName>,
        unit_id: [u8; 6],
    ) -> Packet {
        let limit = reply_list_limit(&name, 1 + STATISTICS_LEN, NODE_NAME_LEN);
        let truncated = names.len() > limit;
        names.truncate(limit);
        let mut statistics = vec![0u8; STATISTICS_LEN];
        statistics[..6].copy_from_slice(&unit_id);
        let data = RData::NodeStatus(NodeStatus { names, statistics });
        let record = Record {
            name: name.into(),
            class: CLASS_IN,
            ttl: 0,
            data,
        };
        let mut p = self.reply(Opcode::Query, rcode::OK, record);
        p.flags.recursion_desired = false;
        p.flags.truncated = truncated;
        p
    }

    /// The answer to a registration or refresh. With [`rcode::OK`] the
    /// name is registered to `entry` for `ttl` seconds. With
    /// [`rcode::ACT_ERR`] another node owns it. RFC 1002 answers a refresh
    /// with a registration response too (section 5.1.4.1), so the opcode
    /// is always 5, with AA, RD and RA set (sections 4.2.5 and 4.2.6).
    pub fn registration_response(&self, name: Name, ttl: u32, entry: NbEntry, code: u8) -> Packet {
        let record = Record {
            name: name.into(),
            class: CLASS_IN,
            ttl,
            data: RData::Nb(vec![entry]),
        };
        let mut p = self.reply(Opcode::Registration, code, record);
        p.flags.recursion_available = true;
        p
    }

    /// The answer to a release, with result code `code` and only AA set
    /// (RFC 1002 sections 4.2.10 and 4.2.11).
    pub fn release_response(&self, name: Name, entry: NbEntry, code: u8) -> Packet {
        let record = Record {
            name: name.into(),
            class: CLASS_IN,
            ttl: 0,
            data: RData::Nb(vec![entry]),
        };
        let mut p = self.reply(Opcode::Release, code, record);
        p.flags.recursion_desired = false;
        p
    }

    /// A WACK: tells the requester to wait up to `ttl` seconds more for
    /// the answer to this request. Its data is this request's opcode and
    /// flags (RFC 1002 section 4.2.16). `name` is the request's name, or
    /// [`RrName::null`] if it has none.
    pub fn wack(&self, name: impl Into<RrName>, ttl: u32) -> Packet {
        let data = (self.header_word() & 0xfff0).to_be_bytes().to_vec();
        let record = Record {
            name: name.into(),
            class: CLASS_IN,
            ttl,
            data: RData::Other {
                rr_type: rr_type::NB,
                data,
            },
        };
        let mut p = self.reply(Opcode::Wack, rcode::OK, record);
        p.flags.recursion_desired = false;
        p
    }
}

/// Reads the NetBIOS name at `start` in the packet `msg`, following
/// pointers. It returns the name and where the bytes after it begin.
fn read_name(msg: &[u8], start: usize) -> Result<(Name, usize), Error> {
    let (mut labels, after) = read_labels(msg, start)?;
    let bytes = labels
        .first()
        .and_then(|l| decode_first_level(l))
        .ok_or(Error::BadFirstLevel)?;
    labels.remove(0);
    Ok((
        Name {
            bytes,
            scope: labels,
        },
        after,
    ))
}

/// Reads the name of a resource record at `start` in the packet `msg`:
/// a NetBIOS name if its first label is one, and a domain name if not.
fn read_rr_name(msg: &[u8], start: usize) -> Result<(RrName, usize), Error> {
    let (mut labels, after) = read_labels(msg, start)?;
    match labels.first().and_then(|l| decode_first_level(l)) {
        Some(bytes) => {
            labels.remove(0);
            Ok((
                RrName::NetBios(Name {
                    bytes,
                    scope: labels,
                }),
                after,
            ))
        }
        None => Ok((RrName::Domain(labels), after)),
    }
}

/// Reads the labels of the name at `start` in the packet `msg`, following
/// pointers. It returns them and where the bytes after the name begin.
fn read_labels(msg: &[u8], start: usize) -> Result<(Vec<Vec<u8>>, usize), Error> {
    let mut pos = start;
    let mut after = None;
    let mut hops = 0;
    // The final zero byte counts toward the name's length.
    let mut total = 1usize;
    let mut labels = Vec::new();
    loop {
        let len = *msg.get(pos).ok_or(Error::Truncated)?;
        match len & 0xc0 {
            0xc0 => {
                let low = *msg.get(pos + 1).ok_or(Error::Truncated)?;
                let target = u16::from(len & 0x3f) << 8 | u16::from(low);
                if usize::from(target) >= pos || hops >= MAX_POINTERS {
                    return Err(Error::BadPointer(target));
                }
                hops += 1;
                after.get_or_insert(pos + 2);
                pos = usize::from(target);
            }
            0x00 if len == 0 => break,
            0x00 => {
                let len = usize::from(len);
                total += 1 + len;
                if total > MAX_NAME_LEN {
                    return Err(Error::NameTooLong);
                }
                let label = msg.get(pos + 1..pos + 1 + len).ok_or(Error::Truncated)?;
                labels.push(label.to_vec());
                pos += 1 + len;
            }
            _ => return Err(Error::BadLabel(len)),
        }
    }
    Ok((labels, after.unwrap_or(pos + 1)))
}

impl Wire for Name {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads one complete name. Refuses invalid labels, pointers outside the input and trailing bytes.
    fn parse(b: &[u8]) -> Result<Name, Error> {
        let (value, used) = read_name(b, 0)?;
        if used != b.len() {
            return Err(Error::Trailing(b.len() - used));
        }
        Ok(value)
    }

    /// Appends the uncompressed name. Refuses empty or oversized scope labels and
    /// names above [`MAX_NAME_LEN`]. Leaves the destination unchanged on error.
    fn write(&self, dst: &mut Vec<u8>) -> Result<(), Error> {
        netbios::write_name(dst, &self.bytes, &self.scope).map_err(|_| Error::Unwritable)
    }
}

impl Wire for RrName {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads one complete name. Refuses invalid labels, pointers outside the input and trailing bytes.
    fn parse(b: &[u8]) -> Result<RrName, Error> {
        let (value, used) = read_rr_name(b, 0)?;
        if used != b.len() {
            return Err(Error::Trailing(b.len() - used));
        }
        Ok(value)
    }

    /// Appends an uncompressed resource record name. Refuses invalid labels, oversized
    /// names and domain values that would read as NetBIOS names. Leaves the destination unchanged on error.
    fn write(&self, dst: &mut Vec<u8>) -> Result<(), Error> {
        let mut out = Vec::new();
        match self {
            RrName::NetBios(n) => n.write(&mut out)?,
            RrName::Domain(labels) => put_labels(&mut out, labels.iter().map(Vec::as_slice))?,
        }
        write_checked(self, |_| Ok(out), Self::parse, Error::Unwritable, dst)
    }
}

impl Wire for Packet {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads a datagram with compressed names, ignoring bytes after its records.
    /// Refuses invalid records and packets whose expanded encoding exceeds [`MAX_PACKET`].
    fn parse(b: &[u8]) -> Result<Packet, Error> {
        if b.len() > MAX_PACKET {
            return Err(Error::TooLong(b.len()));
        }
        if b.len() < HEADER_LEN {
            return Err(Error::Truncated);
        }
        let word = be16(b, 2).ok_or(Error::Truncated)?;
        let mut counts = [0usize; 4];
        for (i, c) in counts.iter_mut().enumerate() {
            let n = be16(b, 4 + 2 * i).ok_or(Error::Truncated)?;
            if usize::from(n) > MAX_RECORDS {
                return Err(Error::TooManyRecords(n));
            }
            *c = usize::from(n);
        }
        let mut pos = HEADER_LEN;
        let mut questions = Vec::with_capacity(counts[0]);
        for _ in 0..counts[0] {
            let (name, next) = read_name(b, pos)?;
            let fixed = b.get(next..next + 4).ok_or(Error::Truncated)?;
            questions.push(Question {
                name,
                qtype: be16(fixed, 0).ok_or(Error::Truncated)?,
                class: be16(fixed, 2).ok_or(Error::Truncated)?,
            });
            pos = next + 4;
        }
        let mut sections: [Vec<Record>; 3] = Default::default();
        for (section, &count) in sections.iter_mut().zip(&counts[1..]) {
            section.reserve(count);
            for _ in 0..count {
                let (name, next) = read_rr_name(b, pos)?;
                let fixed = b.get(next..next + 10).ok_or(Error::Truncated)?;
                let len = usize::from(be16(fixed, 8).ok_or(Error::Truncated)?);
                let start = next + 10;
                let data = b.get(start..start + len).ok_or(Error::Truncated)?;
                let rr = be16(fixed, 0).ok_or(Error::Truncated)?;
                let data = if rr == rr_type::NS {
                    // The name server's name, whose pointers are followed
                    // now, since a writer may move what they point to.
                    match read_labels(b, start) {
                        Ok((labels, end)) if end == start + len => RData::Ns(labels),
                        _ => return Err(Error::BadNsData),
                    }
                } else {
                    RData::parse(rr, data)?
                };
                section.push(Record {
                    name,
                    class: be16(fixed, 2).ok_or(Error::Truncated)?,
                    ttl: u32::from_be_bytes([fixed[4], fixed[5], fixed[6], fixed[7]]),
                    data,
                });
                pos = start + len;
            }
        }
        let [answers, authority, additional] = sections;
        let packet = Packet {
            id: be16(b, 0).ok_or(Error::Truncated)?,
            response: word & 0x8000 != 0,
            opcode: Opcode::from_bits((word >> 11) as u8),
            flags: Flags::from_bits(word >> 4),
            rcode: (word & 0x0f) as u8,
            questions,
            answers,
            authority,
            additional,
        };
        packet.encode().map_err(|_| Error::ExpansionTooLong)?;
        Ok(packet)
    }

    /// Appends every section, compressing repeated names. Refuses oversized fields,
    /// sections or packets, and values that would read as another variant.
    /// Preserves the TC flag. Leaves the destination unchanged on error.
    fn write(&self, dst: &mut Vec<u8>) -> Result<(), Error> {
        write_checked(self, Self::encode, Self::parse, Error::Unwritable, dst)
    }
}

impl Packet {
    /// Stages the complete packet within its byte and record limits.
    fn encode(&self) -> Result<Vec<u8>, Error> {
        if self.questions.len() > MAX_RECORDS
            || [&self.answers, &self.authority, &self.additional]
                .iter()
                .any(|s| s.len() > MAX_RECORDS)
        {
            return Err(Error::Unwritable);
        }
        let mut out = Vec::new();
        out.extend_from_slice(&self.id.to_be_bytes());
        out.extend_from_slice(&self.header_word().to_be_bytes());
        for count in [
            self.questions.len(),
            self.answers.len(),
            self.authority.len(),
            self.additional.len(),
        ] {
            out.extend_from_slice(&(count as u16).to_be_bytes());
        }
        let mut written = std::collections::HashMap::new();
        for q in &self.questions {
            let at = out.len();
            let full = put_name(&mut out, q.name.to_bytes()?, &written);
            out.extend_from_slice(&q.qtype.to_be_bytes());
            out.extend_from_slice(&q.class.to_be_bytes());
            remember(&mut written, full, at);
            if out.len() > MAX_PACKET {
                return Err(Error::Unwritable);
            }
        }
        for record in self
            .answers
            .iter()
            .chain(&self.authority)
            .chain(&self.additional)
        {
            let at = out.len();
            let full = record.write_record(&mut out, &written)?;
            remember(&mut written, full, at);
            if out.len() > MAX_PACKET {
                return Err(Error::Unwritable);
            }
        }
        Ok(out)
    }
}

/// The entries that fit a one-record reply, including its uncompressed name.
fn reply_list_limit(name: &Name, fixed_data: usize, entry_len: usize) -> usize {
    name.to_bytes().map_or(0, |bytes| {
        MAX_DATAGRAM.saturating_sub(HEADER_LEN + bytes.len() + 10 + fixed_data) / entry_len
    })
}

