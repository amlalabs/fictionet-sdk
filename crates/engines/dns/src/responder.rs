//! The DNS server: an authoritative responder for the zones it holds
//! (RFC 1034 section 4.3.2, RFC 1035, RFC 2181, RFC 2308, RFC 4592,
//! RFC 6672), answering over UDP with truncation and over TCP (RFC 1035
//! section 4.2, RFC 7766), with EDNS (RFC 6891) and the Blocked extended
//! error for names it refuses to resolve (RFC 8914).
//!
//! [`Server::builder`] makes a server. The zones, their records, the blocked
//! names and every octet they hold live in tables sized once from the
//! [`Limits`]: on the heap ([`Builder::build`]) or in memory the program
//! declares ([`Builder::build_in`]). No table grows later.
//!
//! No I/O. A query is read in place by the codec's reader (`ReadMessage`),
//! answered from the zones, and the reply is written by the codec's encoder
//! (`Message::emitter`) into the caller's buffer.
//!
//! The zone data is kept valid as it is added: every zone has its SOA and
//! NS records at its origin (RFC 1035 section 4.2.1, RFC 2181 section
//! 6.1), a CNAME owner holds no other data (RFC 1034 section 3.6.2, RFC
//! 2181 section 10.1), nothing is below a DNAME (RFC 6672 section 2.4),
//! the TTLs of an RRSet are equal (RFC 2181 section 5.2), and a name's data
//! is in one zone only (RFC 2181 section 6).

mod builder;
pub use builder::{BuildError, Builder, Table};
mod data;
mod names;
mod owned;
pub use owned::Owned;
pub mod rate;
pub(crate) mod read;
mod resolve;
mod store;
pub use store::Zone;
pub mod stream;
pub mod udp;
mod write;

use core::error::Error;
use core::fmt;

use crate::Name;
use fictionet_proto_dns::dns_message::{Record, Scratch};

/// One zone: where its origin's name is in the octets arena, and its class.
/// The zone's SOA record is row `soa` of the record arena.
#[derive(Clone, Copy, Debug)]
pub struct ZoneRow {
    pub origin: usize,
    pub origin_len: usize,
    pub class: u16,
    pub soa: usize,
}

impl ZoneRow {
    /// The value of a row not yet written.
    pub const EMPTY: Self = Self {
        origin: 0,
        origin_len: 0,
        class: 0,
        soa: 0,
    };
}

/// One resource record of a zone (RFC 1035 section 3.2.1): its zone, where
/// its owner name and its RDATA are in the octets arena, and its fixed
/// fields. Names in the RDATA are in line.
#[derive(Clone, Copy, Debug)]
pub struct RecordRow {
    pub zone: usize,
    pub owner: usize,
    pub owner_len: usize,
    pub kind: u16,
    pub class: u16,
    pub ttl: u32,
    pub data: usize,
    pub data_len: usize,
    /// For an NS record: whether its owner is a cut of its zone, strictly below
    /// the origin with no other NS record of the zone between them. It is
    /// worked out when the zone is loaded, so that a query need not.
    pub cut: bool,
}

impl RecordRow {
    /// The value of a row not yet written.
    pub const EMPTY: Self = Self {
        zone: 0,
        owner: 0,
        owner_len: 0,
        kind: 0,
        class: 0,
        ttl: 0,
        data: 0,
        data_len: 0,
        cut: false,
    };
}

/// A name blocked with every name below it (`Server::block`): where it is in
/// the octets arena.
#[derive(Clone, Copy, Debug)]
pub struct BlockedRow {
    pub name: usize,
    pub len: usize,
}

impl BlockedRow {
    /// The value of a row not yet written.
    pub const EMPTY: Self = Self { name: 0, len: 0 };
}

/// Every arena of one server, named by one type.
pub trait Memory: Sized {
    /// The zones.
    type Zones: AsRef<[ZoneRow]> + AsMut<[ZoneRow]>;
    /// The records of every zone.
    type Records: AsRef<[RecordRow]> + AsMut<[RecordRow]>;
    /// The blocked names.
    type Blocked: AsRef<[BlockedRow]> + AsMut<[BlockedRow]>;
    /// The names and RDATA of the zones and the blocked names.
    type Octets: AsRef<[u8]> + AsMut<[u8]>;
    /// The names and RDATA of one reply, before it is encoded.
    type Stage: AsRef<[u8]> + AsMut<[u8]>;
    /// The records of one reply, before it is encoded.
    type Sections: AsRef<[Record]> + AsMut<[Record]>;
}

/// How much the server holds. While these limits have room for all that was
/// loaded, no load is refused with [`Refusal::NoRoom`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Limits {
    pub zones: usize,
    /// Rows of records: 3 for each zone (its SOA record, and its NS record on
    /// both sides of the cut), 1 for each record, and 1 more for each NS
    /// record, which may stand on both sides of a cut.
    pub records: usize,
    pub blocked: usize,
    /// Octets of names and RDATA: for each zone twice its origin and the data
    /// of its SOA and NS records, for each record its owner and its data, and
    /// for each blocked name the name. A name takes the octets that it has in
    /// a message where it is not compressed.
    pub octets: usize,
    /// Records one reply may carry, with the addresses it must add for the
    /// targets of its records (RFC 3596 section 3). A reply that would need
    /// more is answered SERVFAIL with no data (RFC 1035 section 4.1.1: "the name
    /// server was unable to process this query").
    pub reply_records: usize,
}

/// What [`Limits`] need: the rows and octets of each arena.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Layout {
    pub zones: usize,
    pub records: usize,
    pub blocked: usize,
    pub octets: usize,
    pub stage: usize,
    pub sections: usize,
}

/// Why a server can't have these [`Limits`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum LayoutError {
    /// [`Limits::reply_records`] is out of its range.
    ReplyRecords {
        records: usize,
        least: usize,
        most: usize,
    },
    /// [`Limits::octets`] is more than the machine can address.
    Octets { octets: usize, most: usize },
}

impl fmt::Display for LayoutError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        match self {
            Self::ReplyRecords {
                records,
                least,
                most,
            } => write!(
                f,
                "{records} records in a reply, where {least} to {most} are possible"
            ),
            Self::Octets { octets, most } => {
                write!(f, "{octets} octets of zone data, where {most} is the most")
            }
        }
    }
}

impl Error for LayoutError {}

/// The most records a section of a reply counts (RFC 1035 section 4.1.1).
const REPLY_RECORDS_MOST: usize = 65_535;

/// With this many octets of zone data the stage of any reply still ends
/// [`STAGE_HEADROOM`] octets before the largest `usize`.
const OCTETS_MOST: usize =
    (usize::MAX - STAGE_HEADROOM - STAGE_FIXED - REPLY_RECORDS_MOST * 2 * names::NAME_MAX) / 2;

/// What `limits` need.
///
/// # Errors
///
/// The [`LayoutError`] of a limit out of its range.
pub const fn layout(limits: &Limits) -> Result<Layout, LayoutError> {
    if (limits.reply_records < 1) | (limits.reply_records > REPLY_RECORDS_MOST) {
        return Err(LayoutError::ReplyRecords {
            records: limits.reply_records,
            least: 1,
            most: REPLY_RECORDS_MOST,
        });
    }
    if limits.octets > OCTETS_MOST {
        return Err(LayoutError::Octets {
            octets: limits.octets,
            most: OCTETS_MOST,
        });
    }
    // A reply's records are copies of zone records and records it makes: a
    // CNAME from a DNAME (RFC 6672 section 3.2, two names) or a record whose
    // owner a wildcard gives (RFC 4592 section 2.1, one name). Each of those
    // takes at most two names of `NAME_MAX` octets beside its zone record's
    // octets. A zone record comes at most twice: at the name asked for, and as
    // an address that another record asks for. A wildcard's record is a
    // different record in each of the two places.
    Ok(Layout {
        zones: limits.zones,
        records: limits.records,
        blocked: limits.blocked,
        octets: limits.octets,
        stage: limits.octets * 2 + limits.reply_records * 2 * names::NAME_MAX + STAGE_FIXED,
        sections: limits.reply_records + 1,
    })
}

/// Octets of a staged reply beside its records: the question's name and
/// the OPT record's owner and option.
const STAGE_FIXED: usize = names::NAME_MAX + 16;

/// Octets past the end of the stage that the reply encoder's position
/// arithmetic over the staged octets reaches (`Message::emitter`): a name
/// or RDATA read there ends at most this far beyond the stage's length.
const STAGE_HEADROOM: usize = 65_600;

/// One value of each arena of `M`, handed to the server once.
pub struct Arenas<M: Memory> {
    pub zones: M::Zones,
    pub records: M::Records,
    pub blocked: M::Blocked,
    pub octets: M::Octets,
    pub stage: M::Stage,
    pub sections: M::Sections,
}

impl<M: Memory> Clone for Arenas<M>
where
    M::Zones: Clone,
    M::Records: Clone,
    M::Blocked: Clone,
    M::Octets: Clone,
    M::Stage: Clone,
    M::Sections: Clone,
{
    fn clone(&self) -> Self {
        Self {
            zones: self.zones.clone(),
            records: self.records.clone(),
            blocked: self.blocked.clone(),
            octets: self.octets.clone(),
            stage: self.stage.clone(),
            sections: self.sections.clone(),
        }
    }
}

/// The settings, as [`Builder`] checked them.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Config {
    /// [`Builder::udp_payload_bytes`].
    pub(crate) udp_payload: u16,
    /// [`Builder::udp_reply_bytes`]. BIND's `nocookie-udp-size`, for every
    /// client: the server keeps no cookies (RFC 7873).
    pub(crate) udp_reply_bytes: u16,
}

/// The transport a query came on (RFC 7766 section 5: the reply goes back
/// on the same one).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Transport {
    Udp,
    Tcp,
}

/// Whether a name that does not exist is answered at once, or handed to
/// the caller first.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Ask {
    /// Answer NXDOMAIN (RFC 1034 section 4.3.2 step 3c).
    Never,
    /// Hand the name to the caller ([`Outcome::Missing`]), which may add
    /// data for it and ask again.
    Missing,
}

/// What one query did.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Outcome {
    /// No reply: not a query (RFC 1035 section 4.1.1, QR set), shorter than a
    /// header, or too short for the reply of [`Server::answer_truncated`].
    Dropped,
    /// Nothing was answered: the output buffer is too small, and `length`
    /// octets are enough. Ask again with more room, or over UDP with
    /// [`Server::answer_truncated`], which tells the client to come back
    /// over TCP.
    NoRoom { length: usize },
    /// Send the first `length` octets of the output buffer back on the
    /// transport and between the endpoints the query came on.
    Reply { length: usize },
    /// This name does not exist (asked with [`Ask::Missing`]). Nothing was
    /// answered.
    Missing(Name),
}

/// A zone of a server, from [`Server::add_zone`].
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct ZoneId(usize);

/// Why data was not added.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Refusal {
    /// An arena is full.
    NoRoom,
    /// The RDATA is not valid for its TYPE, or the TYPE, CLASS or TTL may
    /// not be held in a zone.
    Data,
    /// No such zone.
    Zone,
    /// The owner is not in the zone, or is in another zone, or a DS
    /// record's owner is not a cut of the zone (RFC 4034 section 5).
    Outside,
    /// The data would break a rule of the zone: CNAME exclusivity, nothing
    /// below a DNAME, one SOA, one NXT, no DS below a cut (RFC 2181
    /// sections 5.3.2, 10.1, RFC 6672 section 2.4, RFC 4034 section 5).
    Conflict,
    /// The record's TTL differs from its RRSet's (RFC 2181 section 5.2).
    Ttl,
    /// The name is blocked, or data exists where a block was asked.
    Blocked,
}

impl fmt::Display for Refusal {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        f.write_str(match self {
            Self::NoRoom => "a table of the server is full",
            Self::Data => "record data, type, class or TTL that a zone does not hold",
            Self::Zone => "no such zone",
            Self::Outside => "the owner is not in this zone, or not where its type belongs",
            Self::Conflict => "a record that the zone's other records rule out",
            Self::Ttl => "a TTL other than that of the records of the same name and type",
            Self::Blocked => "a blocked name, or a name to block that has data",
        })
    }
}

impl Error for Refusal {}

/// Whether a reply is truncated only when it is longer than its channel
/// takes, or always.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub(crate) enum Truncate {
    AsNeeded,
    Always,
}

/// The server.
pub struct Server<M: Memory> {
    zones_len: usize,
    records_len: usize,
    blocked_len: usize,
    octets_len: usize,
    config: Config,
    arenas: Arenas<M>,
    scratch: Scratch,
}

impl<M: Memory> Clone for Server<M>
where
    Arenas<M>: Clone,
{
    fn clone(&self) -> Self {
        Self {
            zones_len: self.zones_len,
            records_len: self.records_len,
            blocked_len: self.blocked_len,
            octets_len: self.octets_len,
            config: self.config,
            arenas: self.arenas.clone(),
            scratch: self.scratch.clone(),
        }
    }
}

impl<M: Memory> Server<M> {
    /// The zones held.
    pub fn zones(&self) -> usize {
        self.zones_len
    }

    /// The records held, over all zones.
    pub fn records(&self) -> usize {
        self.records_len
    }
}
