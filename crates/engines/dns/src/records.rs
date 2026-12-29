//! Resource records as a program writes them.

use core::net::{Ipv4Addr, Ipv6Addr};

use crate::Name;

/// The TYPE of a record (RFC 1035 section 3.2.2).
///
/// The common types have a name here. Any other is its number:
/// `RecordType(257)` is CAA.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct RecordType(pub u16);

impl RecordType {
    /// An IPv4 address.
    pub const A: Self = Self(1);
    /// The name of a server for the zone.
    pub const NS: Self = Self(2);
    /// Another name for the owner.
    pub const CNAME: Self = Self(5);
    /// The start of a zone.
    pub const SOA: Self = Self(6);
    /// The name an address belongs to.
    pub const PTR: Self = Self(12);
    /// A mail server for the owner.
    pub const MX: Self = Self(15);
    /// Text.
    pub const TXT: Self = Self(16);
    /// An IPv6 address (RFC 3596).
    pub const AAAA: Self = Self(28);
    /// Where a service is offered (RFC 2782).
    pub const SRV: Self = Self(33);
    /// Another name for the tree below the owner (RFC 6672).
    pub const DNAME: Self = Self(39);
    /// The digest of a key of the zone below (RFC 4034).
    pub const DS: Self = Self(43);
}

/// The CLASS of a record (RFC 1035 section 3.2.4).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Class(pub u16);

impl Class {
    /// The Internet.
    pub const IN: Self = Self(1);
    /// Chaosnet. Servers answer `version.bind.` in it.
    pub const CH: Self = Self(3);
}

/// The data of a record, which also says its type.
#[derive(Clone, Copy, Debug)]
pub enum Data<'a> {
    /// An IPv4 address.
    A(Ipv4Addr),
    /// An IPv6 address.
    Aaaa(Ipv6Addr),
    /// The name of a server for the zone the owner starts.
    Ns(&'a Name),
    /// The name the owner stands for.
    Cname(&'a Name),
    /// The name an address belongs to.
    Ptr(&'a Name),
    /// A mail server for the owner. The lowest `preference` is tried first.
    Mx { preference: u16, exchange: &'a Name },
    /// Where a service is offered. The lowest `priority` is tried first, and
    /// among equals each server gets a share by its `weight`.
    Srv {
        priority: u16,
        weight: u16,
        port: u16,
        target: &'a Name,
    },
    /// One or more texts of at most 255 octets each.
    Txt(&'a [&'a [u8]]),
    /// The data of any type as its octets on the wire, with every name in it
    /// uncompressed.
    Other { kind: RecordType, octets: &'a [u8] },
}

impl Data<'_> {
    /// The type of the record this is the data of.
    #[must_use]
    pub const fn kind(&self) -> RecordType {
        match self {
            Self::A(_) => RecordType::A,
            Self::Aaaa(_) => RecordType::AAAA,
            Self::Ns(_) => RecordType::NS,
            Self::Cname(_) => RecordType::CNAME,
            Self::Ptr(_) => RecordType::PTR,
            Self::Mx { .. } => RecordType::MX,
            Self::Srv { .. } => RecordType::SRV,
            Self::Txt(_) => RecordType::TXT,
            Self::Other { kind, .. } => *kind,
        }
    }
}

/// One record.
#[derive(Clone, Copy, Debug)]
pub struct Record<'a> {
    /// The name the record belongs to.
    pub owner: &'a Name,
    /// How many seconds another server may keep a copy, below 2^31.
    pub ttl_s: u32,
    /// The data, which also says the type.
    pub data: Data<'a>,
}

/// The data of the SOA record that starts a zone (RFC 1035 section 3.3.13).
#[derive(Clone, Copy, Debug)]
pub struct Soa<'a> {
    /// The server the zone's data comes from.
    pub primary: &'a Name,
    /// The mailbox of the person responsible, with its `@` written as a dot:
    /// `admin.example.` is `admin@example`.
    pub mailbox: &'a Name,
    /// The version of the zone. It goes up with every change.
    pub serial: u32,
    /// How often a secondary server asks for the serial.
    pub refresh_s: u32,
    /// How long it waits after a failure to ask again.
    pub retry_s: u32,
    /// How long it goes on answering without an update.
    pub expire_s: u32,
    /// How long others may remember that a name or type does not exist (RFC
    /// 2308 section 4).
    pub minimum_s: u32,
}
