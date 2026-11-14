//! IGMP: reading and writing multicast group membership messages, with no
//! I/O.
//!
//! `Message` reads and writes complete multicast membership messages through
//! `Wire`. There is no protocol stream decoder, membership state machine,
//! querier timer, or server layer. The caller maintains groups and sends IP
//! packets.
//!
//! IGMP (the Internet Group Management Protocol, IP protocol 2) is how an
//! IPv4 host tells the routers on its link which multicast groups it wants
//! to hear. A router sends a query, every host answers with a report for
//! each group it has joined, and a host that leaves a group says so. IGMP
//! has three versions. Version 1 has queries and reports. Version 2 adds a
//! maximum response time to queries, group-specific queries and leave
//! messages. Version 3 adds sources: a host can ask for a group's traffic
//! from some senders only, or from every sender but some. This module
//! follows RFC 2236 (versions 1 and 2) and RFC 3376 (version 3).
//!
//! Nothing here reads a socket. A world that plays a host or a router
//! hands each IGMP payload (the bytes after the IPv4 header) to
//! [`Message::receive`], looks at the [`Message`], and sends the bytes
//! [`Message::to_bytes`] returns in an IPv4 packet with protocol
//! [`PROTOCOL`], a TTL of 1 and the Router Alert option, to the address
//! [`Message::destination`] gives. For pieces of one payload, use
//! [`Stream<Collect<Message>>`](fictionet::stdlib::codec::Stream)
//! and [`MAX_MESSAGE`] as the collection limit. Call `end` at the IPv4 boundary.
//! This collection uses the strict [`Message::parse`] reader.
//! Which groups a host has joined, and what a router does with a report,
//! is up to world code.
//!
//! Every reader checks lengths and the checksum, because the agent can send
//! any bytes it likes. Bytes past the message and its declared auxiliary
//! data are included in the checksum and ignored by [`Message::receive`].
//! [`Message::parse`] refuses them. Reserved fields and
//! the unused field of version 1 reports are ignored when read and written
//! as zero. So is the group field of a version 1 query, which RFC 1112
//! says is zero when sent and ignored when read. Auxiliary data in a
//! version 3 group record is skipped, since RFC 3376 defines none and says
//! receivers ignore it and senders never send it.
//!
//! Readers and writers also check what each address is for. A group in a
//! report, a leave message or a group record must be a multicast address.
//! A query's group must be multicast, or 0.0.0.0 for a general query. A
//! source must be a unicast address: not multicast, not 0.0.0.0 and not
//! 255.255.255.255. A version 3 general query lists no sources. Writers
//! check the same rules as readers, so bytes they return always read back.
//!
//! A host answers a query in the version the query came in: a version 1
//! query with version 1 reports, a version 2 query with version 2 reports,
//! and a version 3 query with one version 3 report. The example is a host
//! that has joined some groups from every source.
//!
//! ```
//! use fictionet::stdlib::codec::Wire;
//! use std::net::Ipv4Addr;
//! use fictionet::stdlib::protocols::igmp::{ALL_SYSTEMS, GroupRecord, Message, QueryV3, RecordType};
//!
//! /// The reports a host that joined `groups`, from every source, sends
//! /// for a query.
//! fn answer(groups: &[Ipv4Addr], query: &Message) -> Vec<Message> {
//!     // The joined groups a query asks about.
//!     let asked = |asked: Ipv4Addr| -> Vec<Ipv4Addr> {
//!         groups.iter().copied().filter(|&g| asked.is_unspecified() || g == asked).collect()
//!     };
//!     match query {
//!         Message::Query { max_resp_time: 0, .. } => {
//!             asked(Ipv4Addr::UNSPECIFIED).into_iter().map(|group| Message::ReportV1 { group }).collect()
//!         }
//!         Message::Query { group, .. } => asked(*group).into_iter().map(|group| Message::ReportV2 { group }).collect(),
//!         Message::QueryV3(QueryV3 { group, sources, .. }) => {
//!             // Joined from every source is EXCLUDE mode with nothing
//!             // excluded. Asked about some sources, the host hears them
//!             // all (RFC 3376, section 5.2).
//!             let records: Vec<GroupRecord> = asked(*group)
//!                 .into_iter()
//!                 .map(|group| {
//!                     if sources.is_empty() {
//!                         GroupRecord { kind: RecordType::ModeIsExclude, group, sources: vec![] }
//!                     } else {
//!                         GroupRecord { kind: RecordType::ModeIsInclude, group, sources: sources.clone() }
//!                     }
//!                 })
//!                 .collect();
//!             if records.is_empty() { vec![] } else { vec![Message::ReportV3 { records }] }
//!         }
//!         _ => vec![],
//!     }
//! }
//!
//! let joined = [Ipv4Addr::new(239, 1, 2, 3)];
//! // An IGMPv2 general query, with a maximum response time of 10 seconds.
//! let query = Message::parse(&[0x11, 0x64, 0xee, 0x9b, 0, 0, 0, 0]).unwrap();
//! assert_eq!(query, Message::Query { max_resp_time: 100, group: Ipv4Addr::UNSPECIFIED });
//! assert_eq!(query.destination(), ALL_SYSTEMS);
//! let reports = answer(&joined, &query);
//! assert_eq!(reports.len(), 1);
//! assert_eq!(reports[0].to_bytes().unwrap(), [0x16, 0, 0xf8, 0xfa, 239, 1, 2, 3]);
//! assert_eq!(reports[0].destination(), Ipv4Addr::new(239, 1, 2, 3));
//! // An IGMPv1 query gets a version 1 report.
//! let query = Message::parse(&[0x11, 0, 0xee, 0xff, 0, 0, 0, 0]).unwrap();
//! assert_eq!(answer(&joined, &query), [Message::ReportV1 { group: joined[0] }]);
//! // An IGMPv3 general query gets one version 3 report.
//! let query = Message::parse(&[0x11, 0x64, 0xec, 0x1e, 0, 0, 0, 0, 0x02, 0x7d, 0, 0]).unwrap();
//! let reports = answer(&joined, &query);
//! assert_eq!(reports.len(), 1);
//! assert_eq!(reports[0].to_bytes().unwrap(), [0x22, 0, 0xea, 0xf9, 0, 0, 0, 1, 2, 0, 0, 0, 239, 1, 2, 3]);
//! ```

use fictionet::stdlib::codec::{Wire, be16};
use fictionet::stdlib::network::ip::checksum;

use std::net::Ipv4Addr;

/// The IP protocol number of IGMP.
pub const PROTOCOL: u8 = 2;
/// The longest message this module reads or writes: the most an IPv4
/// packet can carry after a 24-byte header, the 20-byte header plus the
/// Router Alert option every IGMPv2 and IGMPv3 message carries.
pub const MAX_MESSAGE: usize = 65_511;
/// The length of a version 1 or 2 message, and of a version 3 report's
/// header.
pub const HEADER_LEN: usize = 8;
/// The length of a version 3 query before its sources.
pub const V3_QUERY_LEN: usize = 12;
/// The length of a version 3 group record before its sources.
pub const RECORD_HEADER_LEN: usize = 8;
/// The largest value the maximum response code and QQIC encodings can
/// hold. See [`decode_code`].
pub const MAX_CODE_VALUE: u32 = 31_744;
/// The largest QRV a version 3 query can carry: the field has 3 bits.
pub const MAX_QRV: u8 = 7;

/// All systems on this subnet (224.0.0.1), where general queries go.
pub const ALL_SYSTEMS: Ipv4Addr = Ipv4Addr::new(224, 0, 0, 1);
/// All routers on this subnet (224.0.0.2), where version 2 leave messages
/// go.
pub const ALL_ROUTERS: Ipv4Addr = Ipv4Addr::new(224, 0, 0, 2);
/// All IGMPv3-capable routers (224.0.0.22), where version 3 reports go.
pub const ALL_IGMPV3_ROUTERS: Ipv4Addr = Ipv4Addr::new(224, 0, 0, 22);

/// Message types: the first byte of every message.
pub mod kind {
    /// A membership query, of any version.
    pub const MEMBERSHIP_QUERY: u8 = 0x11;
    /// A version 1 membership report.
    pub const V1_REPORT: u8 = 0x12;
    /// A version 2 membership report.
    pub const V2_REPORT: u8 = 0x16;
    /// A version 2 leave group message.
    pub const LEAVE_GROUP: u8 = 0x17;
    /// A version 3 membership report.
    pub const V3_REPORT: u8 = 0x22;
}

/// One IGMP message.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Message {
    /// A version 1 or 2 query, 8 bytes long. A `max_resp_time` of 0 makes
    /// it a version 1 query; otherwise it is version 2. A group of 0.0.0.0
    /// makes it a general query; otherwise it asks only about that group.
    /// A version 1 query is always general: its group reads as 0.0.0.0,
    /// and the writers refuse any other.
    Query {
        /// How long hosts may wait before they answer, in tenths of a
        /// second.
        max_resp_time: u8,
        /// The group asked about, or 0.0.0.0 for every group.
        group: Ipv4Addr,
    },
    /// A version 3 query, 12 bytes long or more.
    QueryV3(QueryV3),
    /// A version 1 report: the sender is a member of `group`.
    ReportV1 {
        /// The group joined.
        group: Ipv4Addr,
    },
    /// A version 2 report: the sender is a member of `group`.
    ReportV2 {
        /// The group joined.
        group: Ipv4Addr,
    },
    /// A version 2 leave message: the sender has left `group`.
    Leave {
        /// The group left.
        group: Ipv4Addr,
    },
    /// A version 3 report: the sender's state for some groups, or changes
    /// to it.
    ReportV3 {
        /// The group records, in order.
        records: Vec<GroupRecord>,
    },
}

/// A version 3 query.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct QueryV3 {
    /// The maximum response code: how long hosts may wait before they
    /// answer, in tenths of a second, in the encoding [`decode_code`]
    /// reads.
    pub max_resp_code: u8,
    /// The group asked about, or 0.0.0.0 for every group.
    pub group: Ipv4Addr,
    /// The S flag: routers that hear the query should not lower their
    /// timers for the group.
    pub suppress: bool,
    /// The QRV: how many times the querier sends each message, to ride
    /// out lost packets. It runs from 0 to [`MAX_QRV`]. 0 means the
    /// querier's value is above 7.
    pub qrv: u8,
    /// The querier's query interval code: seconds between general
    /// queries, in the encoding [`decode_code`] reads.
    pub qqic: u8,
    /// The sources asked about. Empty for a general or group-specific
    /// query; a general query must have none.
    pub sources: Vec<Ipv4Addr>,
}

impl QueryV3 {
    /// The maximum response time, in tenths of a second.
    pub fn max_resp_time(&self) -> u32 {
        decode_code(self.max_resp_code)
    }

    /// The querier's query interval, in seconds.
    pub fn query_interval(&self) -> u32 {
        decode_code(self.qqic)
    }
}

/// The type of a version 3 group record.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum RecordType {
    /// MODE_IS_INCLUDE (1): the host hears the group from the listed
    /// sources only. Sent in answer to a query.
    ModeIsInclude,
    /// MODE_IS_EXCLUDE (2): the host hears the group from every source but
    /// the listed ones. Sent in answer to a query.
    ModeIsExclude,
    /// CHANGE_TO_INCLUDE_MODE (3): the host now hears the group from the
    /// listed sources only.
    ChangeToInclude,
    /// CHANGE_TO_EXCLUDE_MODE (4): the host now hears the group from every
    /// source but the listed ones.
    ChangeToExclude,
    /// ALLOW_NEW_SOURCES (5): the host now also hears the listed sources.
    AllowNewSources,
    /// BLOCK_OLD_SOURCES (6): the host no longer hears the listed sources.
    BlockOldSources,
    /// Any other code. RFC 3376 asks receivers to skip such records. The
    /// parser never gives a code from 1 to 6 here, and the writers refuse
    /// one, since it would read back as one of the types above.
    Other(u8),
}

impl RecordType {
    /// The record type's code on the wire.
    pub fn code(self) -> u8 {
        match self {
            RecordType::ModeIsInclude => 1,
            RecordType::ModeIsExclude => 2,
            RecordType::ChangeToInclude => 3,
            RecordType::ChangeToExclude => 4,
            RecordType::AllowNewSources => 5,
            RecordType::BlockOldSources => 6,
            RecordType::Other(c) => c,
        }
    }

    /// The record type a code stands for.
    pub fn from_code(c: u8) -> RecordType {
        match c {
            1 => RecordType::ModeIsInclude,
            2 => RecordType::ModeIsExclude,
            3 => RecordType::ChangeToInclude,
            4 => RecordType::ChangeToExclude,
            5 => RecordType::AllowNewSources,
            6 => RecordType::BlockOldSources,
            c => RecordType::Other(c),
        }
    }
}

/// One group record of a version 3 report.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct GroupRecord {
    /// What the record says about the group.
    pub kind: RecordType,
    /// The multicast group.
    pub group: Ipv4Addr,
    /// The sources the record lists.
    pub sources: Vec<Ipv4Addr>,
}

/// Why bytes are not an IGMP message, or a message cannot be written.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Error {
    /// The bytes end before the message does.
    Truncated,
    /// Bytes follow the message and its declared auxiliary data.
    Trailing {
        /// Number of bytes after the message.
        remaining: usize,
    },
    /// The message is longer than [`MAX_MESSAGE`].
    TooLong,
    /// The checksum over the message is wrong.
    Checksum,
    /// The first byte is not a message type this module knows.
    UnknownType(u8),
    /// A query was 9 to 11 bytes long: too long for version 2 and too short
    /// for version 3. RFC 3376 asks receivers to ignore such queries.
    QueryLength(usize),
    /// A version 3 query's QRV was above [`MAX_QRV`].
    Qrv(u8),
    /// A group was not a multicast address (or 0.0.0.0 in a query), or a
    /// source was not a unicast address.
    Address(Ipv4Addr),
    /// A version 3 general query listed this many sources. A general query
    /// lists none.
    GeneralQuerySources(usize),
    /// A value cannot be written without changing it. This includes an
    /// inexact response code or [`RecordType::Other`] with a known code.
    Unwritable,
}

fictionet::error_display!(Error, f, {
    Error::Trailing { remaining } => write!(f, "{remaining} bytes after the IGMP message"),
    Error::Truncated => write!(f, "the message is cut short"),
    Error::TooLong => write!(f, "the message is longer than {MAX_MESSAGE} bytes"),
    Error::Checksum => write!(f, "the checksum is wrong"),
    Error::UnknownType(t) => write!(f, "unknown message type {t:#04x}"),
    Error::QueryLength(n) => write!(f, "a query of {n} bytes, neither 8 nor at least 12"),
    Error::Qrv(q) => write!(f, "QRV {q}, above {MAX_QRV}"),
    Error::Address(a) => write!(f, "address {a} cannot be used in that field"),
    Error::GeneralQuerySources(n) => write!(f, "a general query that lists {n} sources"),
    Error::Unwritable => f.write_str("value cannot be written without changing it"),
});

/// The value a maximum response code or QQIC stands for. Codes below 128
/// are the value itself. A code of 128 or more is a float: 1, a 3-bit
/// exponent and a 4-bit mantissa, read as `(mantissa | 0x10) << (exponent
/// + 3)`, from 128 up to [`MAX_CODE_VALUE`].
pub fn decode_code(code: u8) -> u32 {
    if code < 128 {
        u32::from(code)
    } else {
        let exp = u32::from((code >> 4) & 0x07);
        let mant = u32::from(code & 0x0f);
        (mant | 0x10) << (exp + 3)
    }
}

/// A maximum response code or QQIC, stored as its decoded numeric value.
/// Values below 128 are exact. Larger values must fit the exponent and
/// mantissa described by [`decode_code`]. Serialization never rounds.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Code(
    /// Decoded response time or query interval, at most [`MAX_CODE_VALUE`].
    pub u32,
);

impl Wire for Code {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads one response code or QQIC. Refuses an empty slice or trailing bytes.
    fn parse(bytes: &[u8]) -> Result<Self, Error> {
        match bytes {
            [code] => Ok(Self(decode_code(*code))),
            [] => Err(Error::Truncated),
            _ => Err(Error::Trailing {
                remaining: bytes.len() - 1,
            }),
        }
    }

    /// Appends one code. Refuses values that need rounding or exceed
    /// [`MAX_CODE_VALUE`]. Leaves `out` unchanged on error.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        let code = if self.0 < 128 {
            self.0 as u8
        } else {
            (128..=255u8)
                .find(|&code| decode_code(code) == self.0)
                .ok_or(Error::Unwritable)?
        };
        out.push(code);
        Ok(())
    }
}

fn known_type(t: u8) -> bool {
    matches!(
        t,
        kind::MEMBERSHIP_QUERY
            | kind::V1_REPORT
            | kind::V2_REPORT
            | kind::LEAVE_GROUP
            | kind::V3_REPORT
    )
}

fn addr(b: &[u8], i: usize) -> Option<Ipv4Addr> {
    let s = b.get(i..i.checked_add(4)?)?;
    Some(Ipv4Addr::new(s[0], s[1], s[2], s[3]))
}

/// `n` source addresses starting at `at`, and where they end.
fn addrs(b: &[u8], at: usize, n: usize) -> Result<(Vec<Ipv4Addr>, usize), Error> {
    let end = n
        .checked_mul(4)
        .and_then(|l| l.checked_add(at))
        .ok_or(Error::Truncated)?;
    let s = b.get(at..end).ok_or(Error::Truncated)?;
    let out: Vec<Ipv4Addr> = s
        .as_chunks::<4>()
        .0
        .iter()
        .map(|c| Ipv4Addr::new(c[0], c[1], c[2], c[3]))
        .collect();
    check_sources(&out)?;
    Ok((out, end))
}

/// Whether `a` can be a source: a unicast address.
fn is_source(a: Ipv4Addr) -> bool {
    !(a.is_multicast() || a.is_unspecified() || a.is_broadcast())
}

fn check_sources(sources: &[Ipv4Addr]) -> Result<(), Error> {
    match sources.iter().find(|&&s| !is_source(s)) {
        Some(&s) => Err(Error::Address(s)),
        None => Ok(()),
    }
}

/// Checks a group that must be multicast, or also 0.0.0.0 when `general`
/// allows a general query.
fn check_group(group: Ipv4Addr, general: bool) -> Result<(), Error> {
    if group.is_multicast() || (general && group.is_unspecified()) {
        Ok(())
    } else {
        Err(Error::Address(group))
    }
}

/// Checks a version 3 query's group and sources.
fn check_query_v3(group: Ipv4Addr, sources: usize) -> Result<(), Error> {
    check_group(group, true)?;
    if group.is_unspecified() && sources != 0 {
        return Err(Error::GeneralQuerySources(sources));
    }
    Ok(())
}

impl Message {
    /// The message's type byte.
    pub fn kind(&self) -> u8 {
        match self {
            Message::Query { .. } | Message::QueryV3(_) => kind::MEMBERSHIP_QUERY,
            Message::ReportV1 { .. } => kind::V1_REPORT,
            Message::ReportV2 { .. } => kind::V2_REPORT,
            Message::Leave { .. } => kind::LEAVE_GROUP,
            Message::ReportV3 { .. } => kind::V3_REPORT,
        }
    }

    /// The IGMP version the message belongs to: 1, 2 or 3.
    pub fn version(&self) -> u8 {
        match self {
            Message::Query {
                max_resp_time: 0, ..
            }
            | Message::ReportV1 { .. } => 1,
            Message::Query { .. } | Message::ReportV2 { .. } | Message::Leave { .. } => 2,
            Message::QueryV3(_) | Message::ReportV3 { .. } => 3,
        }
    }

    /// Where the message is sent: a general query to [`ALL_SYSTEMS`], a
    /// group-specific query or a version 1 or 2 report to its group, a
    /// leave message to [`ALL_ROUTERS`], and a version 3 report to
    /// [`ALL_IGMPV3_ROUTERS`].
    pub fn destination(&self) -> Ipv4Addr {
        match self {
            Message::Query { group, .. } | Message::QueryV3(QueryV3 { group, .. }) => {
                if group.is_unspecified() {
                    ALL_SYSTEMS
                } else {
                    *group
                }
            }
            Message::ReportV1 { group } | Message::ReportV2 { group } => *group,
            Message::Leave { .. } => ALL_ROUTERS,
            Message::ReportV3 { .. } => ALL_IGMPV3_ROUTERS,
        }
    }

    /// How many bytes [`Message::to_bytes`] writes, or why it cannot write
    /// the message.
    pub fn encoded_len(&self) -> Result<usize, Error> {
        let n = match self {
            Message::Query {
                max_resp_time: 0,
                group,
            } => {
                // A version 1 query is sent with a zero group.
                if !group.is_unspecified() {
                    return Err(Error::Address(*group));
                }
                Some(HEADER_LEN)
            }
            Message::Query { group, .. } => {
                check_group(*group, true)?;
                Some(HEADER_LEN)
            }
            Message::ReportV1 { group }
            | Message::ReportV2 { group }
            | Message::Leave { group } => {
                check_group(*group, false)?;
                Some(HEADER_LEN)
            }
            Message::QueryV3(q) => {
                if q.qrv > MAX_QRV {
                    return Err(Error::Qrv(q.qrv));
                }
                check_query_v3(q.group, q.sources.len())?;
                check_sources(&q.sources)?;
                q.sources
                    .len()
                    .checked_mul(4)
                    .and_then(|l| l.checked_add(V3_QUERY_LEN))
            }
            Message::ReportV3 { records } => {
                let mut n = Some(HEADER_LEN);
                for r in records {
                    if let RecordType::Other(1..=6) = r.kind {
                        return Err(Error::Unwritable);
                    }
                    check_group(r.group, false)?;
                    check_sources(&r.sources)?;
                    n = n
                        .and_then(|n| n.checked_add(RECORD_HEADER_LEN))
                        .and_then(|n| n.checked_add(r.sources.len().checked_mul(4)?))
                        .filter(|&n| n <= MAX_MESSAGE);
                }
                n
            }
        };
        // A count above 65535 needs more than MAX_MESSAGE bytes, so this
        // also keeps every count within its 16 bits.
        n.filter(|&n| n <= MAX_MESSAGE).ok_or(Error::TooLong)
    }

    /// Reads a complete IPv4 IGMP payload as a receiver does. Checks the
    /// checksum over all of `b`, then ignores bytes after the message and
    /// its declared auxiliary data (RFC 2236 2.5, RFC 3376 4.1.10 and 4.2.11).
    /// Refuses invalid lengths, types, checksums, addresses, and payloads
    /// above [`MAX_MESSAGE`], as [`Message::parse`] does.
    pub fn receive(b: &[u8]) -> Result<Message, Error> {
        Self::read(b, false)
    }

    /// Reads the message, optionally requiring it to fill the payload.
    fn read(b: &[u8], exact: bool) -> Result<Message, Error> {
        let &t = b.first().ok_or(Error::Truncated)?;
        if !known_type(t) {
            return Err(Error::UnknownType(t));
        }
        if b.len() > MAX_MESSAGE {
            return Err(Error::TooLong);
        }
        if b.len() < HEADER_LEN {
            return Err(Error::Truncated);
        }
        if checksum(b) != 0 {
            return Err(Error::Checksum);
        }
        let group = addr(b, 4).ok_or(Error::Truncated)?;
        let mut used = HEADER_LEN;
        let message = match t {
            kind::MEMBERSHIP_QUERY => match b.len() {
                // A version 1 query's group field is ignored when read.
                HEADER_LEN if b[1] == 0 => Ok(Message::Query {
                    max_resp_time: 0,
                    group: Ipv4Addr::UNSPECIFIED,
                }),
                HEADER_LEN => {
                    check_group(group, true)?;
                    Ok(Message::Query {
                        max_resp_time: b[1],
                        group,
                    })
                }
                n if n < V3_QUERY_LEN => Err(Error::QueryLength(n)),
                _ => {
                    let n = usize::from(be16(b, 10).ok_or(Error::Truncated)?);
                    check_query_v3(group, n)?;
                    let (sources, end) = addrs(b, V3_QUERY_LEN, n)?;
                    used = end;
                    Ok(Message::QueryV3(QueryV3 {
                        max_resp_code: b[1],
                        group,
                        suppress: b[8] & 0x08 != 0,
                        qrv: b[8] & 0x07,
                        qqic: b[9],
                        sources,
                    }))
                }
            },
            kind::V1_REPORT => check_group(group, false).map(|()| Message::ReportV1 { group }),
            kind::V2_REPORT => check_group(group, false).map(|()| Message::ReportV2 { group }),
            kind::LEAVE_GROUP => check_group(group, false).map(|()| Message::Leave { group }),
            _ => {
                let m = usize::from(be16(b, 6).ok_or(Error::Truncated)?);
                // Each record takes at least 8 bytes, so the bytes bound
                // what is allocated, whatever the count says.
                let mut records =
                    Vec::with_capacity(m.min((b.len() - HEADER_LEN) / RECORD_HEADER_LEN));
                let mut at = HEADER_LEN;
                for _ in 0..m {
                    let head = b.get(at..at + RECORD_HEADER_LEN).ok_or(Error::Truncated)?;
                    let aux_len = usize::from(head[1]) * 4;
                    let n = usize::from(u16::from_be_bytes([head[2], head[3]]));
                    let group = Ipv4Addr::new(head[4], head[5], head[6], head[7]);
                    check_group(group, false)?;
                    let (sources, end) = addrs(b, at + RECORD_HEADER_LEN, n)?;
                    // The auxiliary data must be there, but is skipped.
                    let aux_end = end
                        .checked_add(aux_len)
                        .filter(|&e| e <= b.len())
                        .ok_or(Error::Truncated)?;
                    records.push(GroupRecord {
                        kind: RecordType::from_code(head[0]),
                        group,
                        sources,
                    });
                    at = aux_end;
                }
                used = at;
                Ok(Message::ReportV3 { records })
            }
        }?;
        if exact && used != b.len() {
            return Err(Error::Trailing {
                remaining: b.len() - used,
            });
        }
        Ok(message)
    }
}

impl Wire for Message {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads one complete IPv4 IGMP payload. Refuses invalid lengths,
    /// types, checksums, addresses, and trailing bytes. Reserved fields and
    /// version 1 query groups are ignored. Declared auxiliary data is skipped.
    fn parse(b: &[u8]) -> Result<Self, Error> {
        Self::read(b, true)
    }

    /// The message's bytes, with the checksum filled in. It fails if the
    /// message would be longer than [`MAX_MESSAGE`], a QRV is above
    /// [`MAX_QRV`], an address is wrong for its field (see the module
    /// docs), a version 3 general query lists sources, or a record type is
    /// [`RecordType::Other`] with a code from 1 to 6. Auxiliary data is
    /// never written. Nothing is allocated before those checks pass.
    /// Leaves the destination unchanged on error.
    fn write(&self, out: &mut Vec<u8>) -> Result<(), Error> {
        let len = self.encoded_len()?;
        let start = out.len();
        out.reserve(len);
        out.push(self.kind());
        let (code, group) = match self {
            Message::Query {
                max_resp_time,
                group,
            } => (*max_resp_time, *group),
            Message::QueryV3(q) => (q.max_resp_code, q.group),
            Message::ReportV1 { group }
            | Message::ReportV2 { group }
            | Message::Leave { group } => (0, *group),
            Message::ReportV3 { .. } => (0, Ipv4Addr::UNSPECIFIED),
        };
        out.push(code);
        out.extend_from_slice(&[0, 0]);
        match self {
            Message::ReportV3 { records } => {
                out.extend_from_slice(&[0, 0]);
                out.extend_from_slice(&(records.len() as u16).to_be_bytes());
                for r in records {
                    out.push(r.kind.code());
                    out.push(0);
                    out.extend_from_slice(&(r.sources.len() as u16).to_be_bytes());
                    out.extend_from_slice(&r.group.octets());
                    for s in &r.sources {
                        out.extend_from_slice(&s.octets());
                    }
                }
            }
            Message::QueryV3(q) => {
                out.extend_from_slice(&group.octets());
                out.push(if q.suppress { 0x08 } else { 0 } | q.qrv);
                out.push(q.qqic);
                out.extend_from_slice(&(q.sources.len() as u16).to_be_bytes());
                for s in &q.sources {
                    out.extend_from_slice(&s.octets());
                }
            }
            _ => out.extend_from_slice(&group.octets()),
        }
        let c = checksum(&out[start..]);
        out[start + 2..start + 4].copy_from_slice(&c.to_be_bytes());
        Ok(())
    }
}

/// Checks shared by this module's tests and its fuzz target.
#[cfg(any(test, fuzzing))]
#[doc(hidden)]
pub mod harness {
    use super::{Message, RecordType};
    use std::net::Ipv4Addr;

    /// Checks the message rules of RFC 1112, RFC 2236, and RFC 3376.
    pub fn conforms(m: &Message) -> bool {
        let multicast = |a: &Ipv4Addr| (224..=239).contains(&a.octets()[0]);
        let zero = |a: &Ipv4Addr| a.octets() == [0; 4];
        let unicast = |a: &Ipv4Addr| !multicast(a) && !zero(a) && a.octets() != [255; 4];
        let len = match m {
            Message::Query {
                max_resp_time: 0,
                group,
            } if !zero(group) => return false,
            Message::Query { group, .. } if !zero(group) && !multicast(group) => return false,
            Message::ReportV1 { group }
            | Message::ReportV2 { group }
            | Message::Leave { group }
                if !multicast(group) =>
            {
                return false;
            }
            Message::QueryV3(q) => {
                if q.qrv > 7
                    || !(zero(&q.group) || multicast(&q.group))
                    || !q.sources.iter().all(unicast)
                {
                    return false;
                }
                if zero(&q.group) && !q.sources.is_empty() {
                    return false;
                }
                12 + 4 * q.sources.len()
            }
            Message::ReportV3 { records } => {
                let mut len = 8;
                for r in records {
                    if matches!(r.kind, RecordType::Other(1..=6))
                        || !multicast(&r.group)
                        || !r.sources.iter().all(unicast)
                    {
                        return false;
                    }
                    len += 8 + 4 * r.sources.len();
                }
                len
            }
            _ => 8,
        };
        // An IPv4 packet holds 65535 bytes, 24 of them the header with Router
        // Alert.
        len + 24 <= 65_535
    }
}

