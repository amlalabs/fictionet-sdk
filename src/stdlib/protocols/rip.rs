//! RIP and RIPng: reading and writing routing messages, with no I/O.
//!
//! `Message` and `NgMessage` read and write complete routing messages through
//! `Wire`. There is no protocol stream decoder, routing-table state machine,
//! update timer, authentication verification, or server layer.
//!
//! RIP (the Routing Information Protocol) is the oldest routing protocol
//! still in use. Each router sends its neighbors the routes it knows, each
//! with a metric: the number of hops to the destination. A router that
//! hears a shorter route takes it. A metric of 16 means the destination
//! cannot be reached. RIP for IPv4 runs over UDP port 520. Version 1 (RFC
//! 1058, restated in RFC 2453) knows only classful networks. Version 2 (RFC
//! 2453) adds a subnet mask, a next hop and a route tag to each entry, and
//! an authentication entry at the start of a message. RFC 4822 defines the
//! cryptographic form of that entry, which puts a trailer of authentication
//! data after the routes. RIPng (RFC 2080) is the same protocol for IPv6,
//! over UDP port 521, with a prefix length in place of a mask and next hops
//! given by entries of their own.
//!
//! A message is a request or a response. A request asks a router for some
//! routes, or for its whole table: a request with one entry of family 0 and
//! metric 16 (in RIPng, the prefix `::/0` with metric 16). A response
//! carries routes, either as the answer to a request or as the update a
//! router sends every 30 seconds.
//!
//! Nothing here reads a socket. A world that plays a router hands each UDP
//! payload it reads on port [`PORT`] to [`Message::parse`], or on port
//! [`NG_PORT`] to [`NgMessage::parse`], looks at the routes, and sends the
//! bytes [`Wire::to_bytes`] returns. Check [`Message::fits_datagram`] before
//! sending a RIP message. For pieces of one payload, use
//! [`Stream<Collect<Message>>`](fictionet::stdlib::codec::Stream)
//! and a limit of [`MAX_MESSAGE`], or `Collect<NgMessage>` with
//! [`MAX_NG_MESSAGE`]. Call `end` at the UDP boundary. Which routes exist,
//! what their metrics are, and whether a password or a digest is right
//! are up to world code. The authentication data is kept as bytes.
//!
//! [`Message::parse`] and [`NgMessage::parse`] fail on the first bad entry.
//! A router does not: it skips the entry and reads the rest (RFC 2453
//! 3.9.2, RFC 2080 2.4.2). [`Message::receive`] and [`NgMessage::receive`]
//! read that way, and say which entries they skipped.
//!
//! Every reader checks the command, version, family, metric, mask, prefix
//! length, entry count and lengths, because the agent can send any bytes it
//! likes. A version 1 message whose must-be-zero fields are not zero is
//! rejected, as RFC 2453 says. In version 2 and RIPng, the header's unused
//! field and the reserved fields of the authentication and next hop entries
//! are ignored when read and written as zero. So are the fields of a
//! whole-table entry other than its family (or prefix and prefix length)
//! and metric. A RIPng next hop that is not link-local is read as `::`, as
//! RFC 2080 says. Writers check the same rules as readers, so bytes they
//! return always read back, and keep a RIP message within
//! [`MAX_MESSAGE`] bytes.
//!
//! ```
//! use fictionet::stdlib::codec::Wire;
//! use std::net::Ipv4Addr;
//! use fictionet::stdlib::protocols::rip::{Command, Entries, Message, RouteEntry, Version};
//!
//! // A version 2 request for the whole routing table.
//! let mut request = vec![1, 2, 0, 0];
//! request.extend_from_slice(&[0; 16]);
//! request.extend_from_slice(&[0, 0, 0, 16]);
//! let m = Message::parse(&request).unwrap();
//! assert_eq!(m.command, Command::Request);
//! assert_eq!(m.entries, Entries::WholeTable);
//!
//! // The router answers with its one route: 10.0.0.0/8, one hop away.
//! let route = RouteEntry {
//!     tag: 0,
//!     address: Ipv4Addr::new(10, 0, 0, 0),
//!     mask: Ipv4Addr::new(255, 0, 0, 0),
//!     next_hop: Ipv4Addr::UNSPECIFIED,
//!     metric: 1,
//! };
//! let reply = Message {
//!     command: Command::Response,
//!     version: Version::V2,
//!     auth: None,
//!     entries: Entries::Routes(vec![route]),
//! };
//! let bytes = reply.to_bytes().unwrap();
//! assert_eq!(
//!     bytes,
//!     [2, 2, 0, 0, 0, 2, 0, 0, 10, 0, 0, 0, 255, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1]
//! );
//! assert_eq!(Message::parse(&bytes), Ok(reply));
//! ```

use fictionet::stdlib::codec::{Wire, be16, be32};

use std::net::{Ipv4Addr, Ipv6Addr};

/// The UDP port RIP (versions 1 and 2) runs on.
pub const PORT: u16 = 520;
/// The UDP port RIPng runs on.
pub const NG_PORT: u16 = 521;
/// The IPv4 multicast group version 2 routers send updates to.
pub const GROUP: Ipv4Addr = Ipv4Addr::new(224, 0, 0, 9);
/// The IPv6 multicast group RIPng routers send updates to.
pub const NG_GROUP: Ipv6Addr = Ipv6Addr::new(0xff02, 0, 0, 0, 0, 0, 0, 9);
/// The metric that means a destination cannot be reached.
pub const INFINITY: u8 = 16;
/// The length of a message header: command, version and two unused bytes.
pub const HEADER_LEN: usize = 4;
/// The length of one entry, in RIP and RIPng alike.
pub const ENTRY_LEN: usize = 20;
/// The most entries a RIP message holds, the authentication entry
/// included.
pub const MAX_ENTRIES: usize = 25;
/// The most bytes of authentication data a cryptographic trailer holds:
/// its length field is one byte.
pub const MAX_AUTH_DATA: usize = 255;
/// The length of the trailer header, `0xffff 0x0001`, before the
/// authentication data.
pub const TRAILER_HEADER_LEN: usize = 4;
/// The longest RIP message: the most entries, then the longest trailer.
pub const MAX_MESSAGE: usize =
    HEADER_LEN + MAX_ENTRIES * ENTRY_LEN + TRAILER_HEADER_LEN + MAX_AUTH_DATA;
/// The longest RIP datagram to send: RFC 1058 3.1 limits a datagram to
/// 512 bytes. RFC 4822 does not say whether its trailer counts.
/// FRRouting counts it, and drops longer datagrams, so with a 16-byte
/// digest a message holds at most 23 routes. Readers and writers accept up
/// to [`MAX_MESSAGE`]. Check [`Message::fits_datagram`] before sending.
pub const MAX_DATAGRAM: usize = 512;
/// The longest UDP payload, which bounds a RIPng message.
pub const MAX_UDP_PAYLOAD: usize = 65527;
/// The most entries a RIPng message holds: as many as fit in the longest
/// UDP payload.
pub const MAX_NG_ENTRIES: usize = (MAX_UDP_PAYLOAD - HEADER_LEN) / ENTRY_LEN;
/// The longest RIPng message.
pub const MAX_NG_MESSAGE: usize = HEADER_LEN + MAX_NG_ENTRIES * ENTRY_LEN;
/// The longest prefix length in a RIPng route.
pub const MAX_PREFIX_LEN: u8 = 128;
/// The metric that marks a RIPng entry as a next hop entry.
pub const NEXT_HOP_METRIC: u8 = 0xff;

/// Address family identifiers in RIP entries.
pub mod family {
    /// In a request, asks for the whole table.
    pub const WHOLE_TABLE: u16 = 0;
    /// An IPv4 route.
    pub const INET: u16 = 2;
    /// An authentication entry (version 2 only).
    pub const AUTH: u16 = 0xffff;
}

/// Authentication types in a version 2 authentication entry.
pub mod auth_type {
    /// A password of up to 16 bytes, padded with zeros (RFC 2453).
    pub const PASSWORD: u16 = 2;
    /// A keyed digest in a trailer after the routes (RFC 4822).
    pub const CRYPTO: u16 = 3;
}

/// What a message asks or tells.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Command {
    /// A request for routes (command 1).
    Request,
    /// Routes, sent in answer to a request or as an update (command 2).
    Response,
}

impl Command {
    /// The command's byte.
    pub fn code(self) -> u8 {
        match self {
            Command::Request => 1,
            Command::Response => 2,
        }
    }

    fn from_code(c: u8) -> Result<Command, Error> {
        match c {
            1 => Ok(Command::Request),
            2 => Ok(Command::Response),
            _ => Err(Error::Command(c)),
        }
    }

    /// Whether `metric` is allowed in an entry of a message with this
    /// command: 1 to 16 in a response, 0 to 16 in a request.
    pub fn allows_metric(self, metric: u32) -> bool {
        let low = match self {
            Command::Request => 0,
            Command::Response => 1,
        };
        (low..=u32::from(INFINITY)).contains(&metric)
    }
}

/// The RIP version of a message on port 520.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Version {
    /// Version 1: no masks, next hops, tags or authentication.
    V1,
    /// Version 2 (RFC 2453).
    V2,
}

impl Version {
    /// The version's byte.
    pub fn code(self) -> u8 {
        match self {
            Version::V1 => 1,
            Version::V2 => 2,
        }
    }
}

/// One IPv4 route. In version 1 the tag, mask and next hop are always
/// zero.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct RouteEntry {
    /// A value the router passes along unchanged, often the number of the
    /// system an external route came from.
    pub tag: u16,
    /// The destination network or host.
    pub address: Ipv4Addr,
    /// The destination's subnet mask: leading ones, then zeros. Zero means
    /// no mask was given.
    pub mask: Ipv4Addr,
    /// Where to send packets for the destination. Zero means the router
    /// that sent the message.
    pub next_hop: Ipv4Addr,
    /// Hops to the destination: 1 to 16 in a response, 0 to 16 in a
    /// request. [`INFINITY`] means unreachable.
    pub metric: u8,
}

/// The cryptographic authentication of RFC 4822. The digest itself is
/// kept as bytes for world code to check.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Crypto {
    /// Which key was used.
    pub key_id: u8,
    /// The length of the authentication data as the sender gives it. RFC
    /// 4822 says it is the length of [`Crypto::data`]. Some routers count
    /// the 4-byte trailer header too, so both are read.
    pub data_len: u8,
    /// A number the sender never lets go down, to stop replays.
    pub sequence: u32,
    /// The authentication data from the trailer, at most
    /// [`MAX_AUTH_DATA`] bytes. The digest covers the message as received,
    /// so check it against the payload from
    /// [`Stream::with_next`](fictionet::stdlib::codec::Stream::with_next), not against
    /// [`Message::to_bytes`], which writes ignored fields as zero.
    pub data: Vec<u8>,
}

/// A version 2 authentication entry, the first entry of a message.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Auth {
    /// A password ([`auth_type::PASSWORD`]), padded with zeros.
    Password([u8; 16]),
    /// A digest in a trailer ([`auth_type::CRYPTO`]).
    Crypto(Crypto),
    /// Any other type, with its 16 bytes as sent. The type is never
    /// [`auth_type::PASSWORD`] or [`auth_type::CRYPTO`].
    Other {
        /// The authentication type.
        kind: u16,
        /// The entry's last 16 bytes.
        data: [u8; 16],
    },
}

/// What a RIP message carries after any authentication entry.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Entries {
    /// A request for the whole table: one entry of family 0 and metric
    /// 16. Only a request carries it. The entry's other fields are
    /// ignored when read and written as zero.
    WholeTable,
    /// Routes. A message may have none only if it has an authentication
    /// entry.
    Routes(Vec<RouteEntry>),
}

/// A RIP message (versions 1 and 2), the payload of a UDP datagram on
/// port [`PORT`].
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Message {
    /// Request or response.
    pub command: Command,
    /// Version 1 or 2.
    pub version: Version,
    /// The authentication entry. Only version 2 has one.
    pub auth: Option<Auth>,
    /// The routes, or a request for all of them.
    pub entries: Entries,
}

/// Why bytes are not a RIP or RIPng message, or why a message cannot be
/// written. Entries are counted from 0 in the order they are sent, the
/// authentication entry included.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Error {
    /// The message ends before its header does, or part way through an
    /// entry or the trailer header.
    Truncated,
    /// The command is not 1 (request) or 2 (response).
    Command(u8),
    /// The version is not 1 or 2 (RIP) or not 1 (RIPng).
    Version(u8),
    /// A version 1 field that must be zero is not. `offset` is where it
    /// starts in the message.
    MustBeZero {
        /// The field's offset from the start of the message.
        offset: usize,
    },
    /// An entry's address family is not one this message may carry.
    Family {
        /// The entry.
        entry: usize,
        /// The family it gives.
        family: u16,
    },
    /// An authentication entry is not the first entry.
    AuthPlace {
        /// The entry.
        entry: usize,
    },
    /// A whole-table entry is in a response, is not the only route entry,
    /// or has a metric other than 16.
    WholeTable {
        /// The entry.
        entry: usize,
    },
    /// A metric is outside 1 to 16 in a response or 0 to 16 in a request.
    Metric {
        /// The entry.
        entry: usize,
        /// The metric it gives.
        metric: u32,
    },
    /// A subnet mask is not leading ones and then zeros.
    Mask {
        /// The entry.
        entry: usize,
    },
    /// A RIPng prefix length is above 128.
    PrefixLength {
        /// The entry.
        entry: usize,
        /// The length it gives.
        len: u8,
    },
    /// The packet length in a cryptographic authentication entry does not
    /// end on an entry within [`MAX_ENTRIES`], after the authentication
    /// entry.
    PacketLength(u16),
    /// The trailer does not start with `0xffff 0x0001`.
    Trailer,
    /// The trailer holds more than [`MAX_AUTH_DATA`] bytes of data.
    AuthDataTooLong,
    /// The trailer's data is not as long as the authentication entry says.
    AuthDataLen {
        /// The length the entry gives.
        declared: u8,
        /// The bytes in the trailer.
        actual: usize,
    },
    /// The message has no entries.
    NoEntries,
    /// The message has more than [`MAX_ENTRIES`] (RIP) or
    /// [`MAX_NG_ENTRIES`] (RIPng) entries.
    TooManyEntries,
    /// A message that would read back as a different message, such as an
    /// [`Auth::Other`] with a type this module reads as another variant.
    Unwritable,
}

fictionet::error_display!(Error, f, {
    Error::Truncated => write!(f, "message cut short"),
    Error::Command(c) => write!(f, "command {c}, not 1 or 2"),
    Error::Version(v) => write!(f, "unknown version {v}"),
    Error::MustBeZero { offset } => {
        write!(f, "must-be-zero field at offset {offset} is not zero")
    }
    Error::Family { entry, family } => {
        write!(f, "entry {entry} has address family {family}")
    }
    Error::AuthPlace { entry } => {
        write!(f, "authentication entry {entry} is not the first")
    }
    Error::WholeTable { entry } => {
        write!(f, "entry {entry} is a malformed whole-table request")
    }
    Error::Metric { entry, metric } => write!(f, "entry {entry} has metric {metric}"),
    Error::Mask { entry } => write!(f, "entry {entry} has a mask that is not contiguous"),
    Error::PrefixLength { entry, len } => {
        write!(f, "entry {entry} has prefix length {len}")
    }
    Error::PacketLength(n) => write!(f, "authentication packet length {n} is not valid"),
    Error::Trailer => write!(f, "authentication trailer header is not 0xffff 0x0001"),
    Error::AuthDataTooLong => write!(f, "authentication trailer is too long"),
    Error::AuthDataLen { declared, actual } => {
        write!(
            f,
            "authentication data is {actual} bytes, entry says {declared}"
        )
    }
    Error::NoEntries => write!(f, "message has no entries"),
    Error::TooManyEntries => write!(f, "message has too many entries"),
    Error::Unwritable => write!(f, "value cannot be written without changing it"),
});

impl Message {
    /// Whether the message fits the [`MAX_DATAGRAM`] sending limit,
    /// including its authentication trailer. This checks size only;
    /// [`Wire::write`] also checks the fields.
    pub fn fits_datagram(&self) -> bool {
        let routes = match &self.entries {
            Entries::WholeTable => 1,
            Entries::Routes(routes) => routes.len(),
        };
        let entries = routes.saturating_add(usize::from(self.auth.is_some()));
        let trailer = match &self.auth {
            Some(Auth::Crypto(c)) => TRAILER_HEADER_LEN.saturating_add(c.data.len()),
            _ => 0,
        };
        HEADER_LEN
            .saturating_add(entries.saturating_mul(ENTRY_LEN))
            .saturating_add(trailer)
            <= MAX_DATAGRAM
    }

    /// A request for the whole table, with no authentication.
    pub fn whole_table_request(version: Version) -> Message {
        Message {
            command: Command::Request,
            version,
            auth: None,
            entries: Entries::WholeTable,
        }
    }

    /// Reads a message as a receiving router does. An entry with an
    /// address family this module does not know, a mask that is not
    /// contiguous, or a metric out of range is skipped, and the rest of the
    /// message is read (RFC 1058 3.4 and 3.4.2, RFC 2453 3.9.2). A version
    /// above 2 is read as version 2, its unused fields ignored (RFC 1058
    /// 3.4, RFC 2453 5.1). Any other broken rule fails the whole message, as
    /// in [`Message::parse`], which this matches on every message that
    /// passes it. Whether a destination is one a router should accept
    /// (not 127/8 or multicast, say) is left to world code.
    pub fn receive(b: &[u8]) -> Result<Received<Message>, Error> {
        let scan = Routes {
            receive: true,
            ..Routes::default()
        };
        scan.read(b)
            .map(|(message, skipped)| Received { message, skipped })
    }
}

/// Whether `mask` is leading ones and then zeros. Zero passes.
fn contiguous(mask: u32) -> bool {
    let inv = !mask;
    inv & inv.wrapping_add(1) == 0
}

/// Entries and authentication collected during one complete RIP parse.
#[derive(Clone, Debug, Default)]
struct Routes {
    /// Whether to read as a receiving router does: skip bad entries and
    /// read a version above 2 as version 2.
    receive: bool,
    auth: Option<Auth>,
    routes: Vec<RouteEntry>,
    /// The entries skipped, in receive mode.
    skipped: Vec<Error>,
    whole: bool,
    /// Where the entries end, when a cryptographic entry says so.
    entries_end: Option<usize>,
    /// How many entries have been read.
    entry: usize,
}

impl Routes {
    /// Reads every entry once from a complete payload.
    fn read(mut self, b: &[u8]) -> Result<(Message, Vec<Error>), Error> {
        let command = Command::from_code(*b.first().ok_or(Error::Truncated)?)?;
        let v = *b.get(1).ok_or(Error::Truncated)?;
        let version = match v {
            1 => Version::V1,
            2 => Version::V2,
            3.. if self.receive => Version::V2,
            _ => return Err(Error::Version(v)),
        };
        if version == Version::V1
            && b.get(2..b.len().min(4))
                .is_some_and(|s| s.iter().any(|&x| x != 0))
        {
            return Err(Error::MustBeZero { offset: 2 });
        }
        if b.len() < HEADER_LEN {
            return Err(Error::Truncated);
        }
        loop {
            let at = HEADER_LEN + self.entry * ENTRY_LEN;
            if self.entries_end.is_some_and(|end| at >= end) {
                break;
            }
            let Some(e) = b.get(at..at + ENTRY_LEN) else {
                break;
            };
            if self.entry >= MAX_ENTRIES {
                return Err(Error::TooManyEntries);
            }
            if let Err(err) = self.entry_at(command, version, at, e) {
                let skippable = matches!(
                    err,
                    Error::Family { .. } | Error::Mask { .. } | Error::Metric { .. }
                );
                if !(self.receive && skippable) {
                    return Err(err);
                }
                self.skipped.push(err);
            }
            self.entry += 1;
        }
        if let Some(end) = self.entries_end {
            if let Some(h) = b.get(end..end + TRAILER_HEADER_LEN)
                && h != [0xff, 0xff, 0, 1]
            {
                return Err(Error::Trailer);
            }
            if b.len().saturating_sub(end + TRAILER_HEADER_LEN) > MAX_AUTH_DATA {
                return Err(Error::AuthDataTooLong);
            }
        }
        let mut auth = self.auth;
        if let Some(end) = self.entries_end {
            if b.len() < end + TRAILER_HEADER_LEN {
                return Err(Error::Truncated);
            }
            let data = &b[end + TRAILER_HEADER_LEN..];
            if let Some(Auth::Crypto(c)) = &mut auth {
                let declared = usize::from(c.data_len);
                if declared != data.len() && declared != data.len() + TRAILER_HEADER_LEN {
                    return Err(Error::AuthDataLen {
                        declared: c.data_len,
                        actual: data.len(),
                    });
                }
                c.data = data.to_vec();
            }
        } else if HEADER_LEN + self.entry * ENTRY_LEN != b.len() {
            return Err(Error::Truncated);
        }
        if self.entry == 0 {
            return Err(Error::NoEntries);
        }
        let entries = if self.whole {
            Entries::WholeTable
        } else {
            Entries::Routes(self.routes)
        };
        Ok((
            Message {
                command,
                version,
                auth,
                entries,
            },
            self.skipped,
        ))
    }

    /// Reads entry number `self.entry`, the 20 bytes `e` at offset `at`.
    fn entry_at(
        &mut self,
        command: Command,
        version: Version,
        at: usize,
        e: &[u8],
    ) -> Result<(), Error> {
        let entry = self.entry;
        let fam = be16(e, 0).ok_or(Error::Truncated)?;
        if version == Version::V1 && (fam == family::WHOLE_TABLE || fam == family::INET) {
            for (off, len) in [(2, 2), (8, 4), (12, 4)] {
                if e[off..off + len].iter().any(|&x| x != 0) {
                    return Err(Error::MustBeZero { offset: at + off });
                }
            }
        }
        match fam {
            family::AUTH if version == Version::V2 => {
                if entry != 0 {
                    return Err(Error::AuthPlace { entry });
                }
                let kind = be16(e, 2).ok_or(Error::Truncated)?;
                let mut data = [0u8; 16];
                data.copy_from_slice(&e[4..20]);
                self.auth = Some(match kind {
                    auth_type::PASSWORD => Auth::Password(data),
                    auth_type::CRYPTO => {
                        let packet_len = be16(e, 4).ok_or(Error::Truncated)?;
                        let n = usize::from(packet_len);
                        let ok = n >= HEADER_LEN + ENTRY_LEN
                            && (n - HEADER_LEN).is_multiple_of(ENTRY_LEN)
                            && n <= HEADER_LEN + MAX_ENTRIES * ENTRY_LEN;
                        if !ok {
                            return Err(Error::PacketLength(packet_len));
                        }
                        self.entries_end = Some(n);
                        Auth::Crypto(Crypto {
                            key_id: e[6],
                            data_len: e[7],
                            sequence: be32(e, 8).ok_or(Error::Truncated)?,
                            data: Vec::new(),
                        })
                    }
                    _ => Auth::Other { kind, data },
                });
            }
            family::WHOLE_TABLE => {
                // RFC 2453 names only the family and the metric, so the
                // other fields are ignored. It must be the first entry
                // after any authentication entry.
                let first = entry == usize::from(self.auth.is_some());
                if command != Command::Request
                    || self.whole
                    || !first
                    || be32(e, 16).ok_or(Error::Truncated)? != u32::from(INFINITY)
                {
                    return Err(Error::WholeTable { entry });
                }
                self.whole = true;
            }
            family::INET => {
                if self.whole {
                    return Err(Error::WholeTable { entry });
                }
                let mask = be32(e, 8).ok_or(Error::Truncated)?;
                if !contiguous(mask) {
                    return Err(Error::Mask { entry });
                }
                let metric = be32(e, 16).ok_or(Error::Truncated)?;
                if !command.allows_metric(metric) {
                    return Err(Error::Metric { entry, metric });
                }
                self.routes.push(RouteEntry {
                    tag: be16(e, 2).ok_or(Error::Truncated)?,
                    address: Ipv4Addr::from(be32(e, 4).ok_or(Error::Truncated)?),
                    mask: Ipv4Addr::from(mask),
                    next_hop: Ipv4Addr::from(be32(e, 12).ok_or(Error::Truncated)?),
                    // Checked above to be at most 16.
                    metric: metric as u8,
                });
            }
            _ => return Err(Error::Family { entry, family: fam }),
        }
        Ok(())
    }
}

/// A message read as a receiving router reads it, with the entries it
/// skipped. See [`Message::receive`] and [`NgMessage::receive`].
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Received<M> {
    /// The message, without the entries skipped. Its routes may be empty
    /// even with no authentication entry, so [`Message::to_bytes`] or
    /// [`NgMessage::to_bytes`] may fail on it with [`Error::NoEntries`].
    pub message: M,
    /// Why each skipped entry was skipped, in order. Each error names its
    /// entry, counted as on the wire.
    pub skipped: Vec<Error>,
}

/// One RIPng route.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct NgRoute {
    /// The destination prefix.
    pub prefix: Ipv6Addr,
    /// A value the router passes along unchanged.
    pub tag: u16,
    /// How many leading bits of the prefix count: 0 to 128.
    pub prefix_len: u8,
    /// Hops to the destination: 1 to 16 in a response, 0 to 16 in a
    /// request.
    pub metric: u8,
}

/// One RIPng entry.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum NgEntry {
    /// A route.
    Route(NgRoute),
    /// A next hop for the routes after it, up to the next next hop entry.
    /// `::` means the router that sent the message. It is always `::` or a
    /// link-local address (`fe80::/10`): RFC 2080 2.1.1 says a received
    /// next hop that is not link-local is read as `::`, and readers do so.
    /// A writer fails with [`Error::Unwritable`] on any other
    /// address. On the wire its metric is [`NEXT_HOP_METRIC`] and its tag
    /// and prefix length are zero.
    NextHop(Ipv6Addr),
}

/// What a RIPng message carries.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum NgEntries {
    /// A request for the whole table: one route `::/0` with metric 16.
    /// Only a request carries it. Its tag is ignored when read and written
    /// as zero.
    WholeTable,
    /// Routes and next hops, at least one. A request that holds only
    /// `::/0` with metric 16, whatever its tag, is
    /// [`NgEntries::WholeTable`] instead.
    Entries(Vec<NgEntry>),
}

/// A RIPng message, the payload of a UDP datagram on port [`NG_PORT`].
/// Its version is always 1.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct NgMessage {
    /// Request or response.
    pub command: Command,
    /// The entries, or a request for all routes.
    pub entries: NgEntries,
}

const WHOLE_TABLE_NG: NgRoute = NgRoute {
    prefix: Ipv6Addr::UNSPECIFIED,
    tag: 0,
    prefix_len: 0,
    metric: INFINITY,
};

impl NgMessage {
    /// A request for the whole table.
    pub fn whole_table_request() -> NgMessage {
        NgMessage {
            command: Command::Request,
            entries: NgEntries::WholeTable,
        }
    }

    /// Reads a message as a receiving router does: a route with a prefix
    /// length above 128 or a metric out of range is skipped, and the rest
    /// of the message is read (RFC 2080 2.4.2). Any other broken rule fails
    /// the whole message, as in [`NgMessage::parse`], which this matches on
    /// every message that passes it. Whether a prefix is one a router
    /// should accept (not multicast or link-local, say) is left to world
    /// code.
    pub fn receive(b: &[u8]) -> Result<Received<NgMessage>, Error> {
        let mut skipped = Vec::new();
        let message = scan_ng(b, Some(&mut skipped))?;
        Ok(Received { message, skipped })
    }
}

/// Reads a complete RIPng header. Refuses an invalid command or version
/// and a header shorter than [`HEADER_LEN`].
fn ng_header(b: &[u8]) -> Result<Command, Error> {
    let &c = b.first().ok_or(Error::Truncated)?;
    let command = Command::from_code(c)?;
    let &v = b.get(1).ok_or(Error::Truncated)?;
    if v != 1 {
        return Err(Error::Version(v));
    }
    if b.len() < HEADER_LEN {
        return Err(Error::Truncated);
    }
    Ok(command)
}

/// Reads RIPng entry number `entry`, the 20 bytes `e`.
fn ng_entry(command: Command, entry: usize, e: &[u8]) -> Result<NgEntry, Error> {
    if entry >= MAX_NG_ENTRIES {
        return Err(Error::TooManyEntries);
    }
    let mut a = [0u8; 16];
    a.copy_from_slice(&e[..16]);
    let prefix = Ipv6Addr::from(a);
    let metric = e[19];
    if metric == NEXT_HOP_METRIC {
        // RFC 2080 2.1.1: a next hop that is not link-local means the
        // sender, as :: does.
        let link_local = prefix.segments()[0] & 0xffc0 == 0xfe80;
        return Ok(NgEntry::NextHop(if link_local {
            prefix
        } else {
            Ipv6Addr::UNSPECIFIED
        }));
    }
    let prefix_len = e[18];
    if prefix_len > MAX_PREFIX_LEN {
        return Err(Error::PrefixLength {
            entry,
            len: prefix_len,
        });
    }
    if !command.allows_metric(u32::from(metric)) {
        return Err(Error::Metric {
            entry,
            metric: u32::from(metric),
        });
    }
    Ok(NgEntry::Route(NgRoute {
        prefix,
        tag: be16(e, 16).ok_or(Error::Truncated)?,
        prefix_len,
        metric,
    }))
}

/// Whether a route asks for the whole table when it is a request's only
/// entry: RFC 2080 names the prefix, prefix length and metric, not the tag.
fn is_whole_table_ng(r: NgRoute) -> bool {
    r.prefix == Ipv6Addr::UNSPECIFIED && r.prefix_len == 0 && r.metric == INFINITY
}

/// Reads a whole RIPng message, checking it in byte order, so the first
/// rule a prefix breaks is the first rule the whole message breaks. With
/// `skip`, a route with a bad prefix length or metric is left out and its
/// error added there instead.
fn scan_ng(b: &[u8], mut skip: Option<&mut Vec<Error>>) -> Result<NgMessage, Error> {
    let command = ng_header(b)?;
    let mut entries = Vec::new();
    let mut count = 0;
    let mut at = HEADER_LEN;
    while let Some(e) = b.get(at..at + ENTRY_LEN) {
        match ng_entry(command, count, e) {
            Ok(entry) => entries.push(entry),
            Err(err @ (Error::PrefixLength { .. } | Error::Metric { .. })) if skip.is_some() => {
                if let Some(s) = skip.as_mut() {
                    s.push(err);
                }
            }
            Err(err) => return Err(err),
        }
        count += 1;
        at += ENTRY_LEN;
    }
    if at != b.len() {
        return Err(Error::Truncated);
    }
    if count == 0 {
        return Err(Error::NoEntries);
    }
    let whole = command == Command::Request
        && count == 1
        && matches!(entries[..], [NgEntry::Route(r)] if is_whole_table_ng(r));
    let entries = if whole {
        NgEntries::WholeTable
    } else {
        NgEntries::Entries(entries)
    };
    Ok(NgMessage { command, entries })
}

impl Wire for Message {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads a complete UDP payload. Refuses invalid header, route,
    /// authentication, and length fields.
    fn parse(b: &[u8]) -> Result<Self, Error> {
        Routes::default().read(b).map(|(m, _)| m)
    }

    /// Appends a message. Refuses invalid fields, excessive route or digest
    /// lengths, and values that would read back differently. Preserves all
    /// parsed messages. Leaves the destination unchanged on error.
    fn write(&self, destination: &mut Vec<u8>) -> Result<(), Error> {
        let routes = match &self.entries {
            Entries::WholeTable => 1,
            Entries::Routes(r) => r.len(),
        };
        if routes.saturating_add(usize::from(self.auth.is_some())) > MAX_ENTRIES {
            return Err(Error::TooManyEntries);
        }
        let mut out = Vec::with_capacity(MAX_MESSAGE);
        out.extend_from_slice(&[self.command.code(), self.version.code(), 0, 0]);
        let mut trailer: Option<&[u8]> = None;
        match &self.auth {
            None => {}
            Some(Auth::Password(p)) => {
                out.extend_from_slice(&family::AUTH.to_be_bytes());
                out.extend_from_slice(&auth_type::PASSWORD.to_be_bytes());
                out.extend_from_slice(p);
            }
            Some(Auth::Other { kind, data }) => {
                if *kind == auth_type::PASSWORD || *kind == auth_type::CRYPTO {
                    return Err(Error::Unwritable);
                }
                out.extend_from_slice(&family::AUTH.to_be_bytes());
                out.extend_from_slice(&kind.to_be_bytes());
                out.extend_from_slice(data);
            }
            Some(Auth::Crypto(c)) => {
                if c.data.len() > MAX_AUTH_DATA {
                    return Err(Error::AuthDataTooLong);
                }
                // At most 25 entries, so this fits in 16 bits.
                let packet_len = (HEADER_LEN + (1 + routes) * ENTRY_LEN) as u16;
                out.extend_from_slice(&family::AUTH.to_be_bytes());
                out.extend_from_slice(&auth_type::CRYPTO.to_be_bytes());
                out.extend_from_slice(&packet_len.to_be_bytes());
                out.push(c.key_id);
                out.push(c.data_len);
                out.extend_from_slice(&c.sequence.to_be_bytes());
                out.extend_from_slice(&[0; 8]);
                trailer = Some(&c.data);
            }
        }
        match &self.entries {
            Entries::WholeTable => {
                out.extend_from_slice(&[0; 16]);
                out.extend_from_slice(&u32::from(INFINITY).to_be_bytes());
            }
            Entries::Routes(routes) => {
                for r in routes {
                    out.extend_from_slice(&family::INET.to_be_bytes());
                    out.extend_from_slice(&r.tag.to_be_bytes());
                    out.extend_from_slice(&r.address.octets());
                    out.extend_from_slice(&r.mask.octets());
                    out.extend_from_slice(&r.next_hop.octets());
                    out.extend_from_slice(&u32::from(r.metric).to_be_bytes());
                }
            }
        }
        if let Some(data) = trailer {
            out.extend_from_slice(&[0xff, 0xff, 0, 1]);
            out.extend_from_slice(data);
        }
        if Message::parse(&out)? != *self {
            return Err(Error::Unwritable);
        }
        if out.len() > MAX_MESSAGE {
            return Err(Error::TooManyEntries);
        }
        destination.extend_from_slice(&out);
        Ok(())
    }
}

impl Wire for NgMessage {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads a complete RIPng UDP payload. Refuses an invalid command or
    /// version, missing or partial entries, excessive entry counts, invalid
    /// prefix lengths, and metrics outside the command's range.
    fn parse(b: &[u8]) -> Result<Self, Error> {
        scan_ng(b, None)
    }

    /// Appends a RIPng message. Refuses missing or excessive entries, invalid
    /// prefix lengths or metrics, and next hops or whole-table forms that
    /// would read back differently. Leaves the destination unchanged on error.
    fn write(&self, destination: &mut Vec<u8>) -> Result<(), Error> {
        let one = [NgEntry::Route(WHOLE_TABLE_NG)];
        let entries: &[NgEntry] = match &self.entries {
            NgEntries::WholeTable => &one,
            NgEntries::Entries(e) => e,
        };
        if entries.len() > MAX_NG_ENTRIES {
            return Err(Error::TooManyEntries);
        }
        let mut out = Vec::with_capacity(HEADER_LEN + entries.len() * ENTRY_LEN);
        out.extend_from_slice(&[self.command.code(), 1, 0, 0]);
        for e in entries {
            match e {
                NgEntry::Route(r) => {
                    out.extend_from_slice(&r.prefix.octets());
                    out.extend_from_slice(&r.tag.to_be_bytes());
                    out.push(r.prefix_len);
                    out.push(r.metric);
                }
                NgEntry::NextHop(a) => {
                    out.extend_from_slice(&a.octets());
                    out.extend_from_slice(&[0, 0, 0, NEXT_HOP_METRIC]);
                }
            }
        }
        if NgMessage::parse(&out)? != *self {
            return Err(Error::Unwritable);
        }
        destination.extend_from_slice(&out);
        Ok(())
    }
}

