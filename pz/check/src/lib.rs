//! Structs that use every feature of the `fictionet-pz` derives, translated
//! and proved like a protocol crate (`verification/`): bit fields read and
//! set, a struct nested in another, octet arrays longer than eight, checked
//! reads with several checks, and a type-length-value record whose value is
//! cut with [`fictionet_pz::take`].
#![no_std]

use fictionet_pz::network_endian::{U16, U32, U64};
use fictionet_pz::{FromBytes, Immutable, IntoBytes, KnownLayout, Unaligned};

/// Failure of a checked read.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// Fewer octets than the struct takes.
    Short,
    /// The IPv4 version is not 4 (RFC 791 3.1).
    Version,
    /// The IPv4 header length is below five words (RFC 791 3.1).
    HeaderLength,
    /// The IPv4 total length is below the header's twenty octets.
    TotalLength,
    /// An option's length is below its own two octets.
    OptionLength,
    /// An option's length runs past the octets there are.
    OptionCut,
}

/// The TCP fixed header (RFC 9293 3.1), with Data Offset, the reserved
/// bits and the control bits as bit fields of one 16-bit word.
#[derive(
    FromBytes, IntoBytes, KnownLayout, Immutable, Unaligned, Clone, Copy, Debug, PartialEq, Eq,
)]
#[repr(C)]
pub struct TcpHeader {
    /// Source port.
    pub src_port: U16,
    /// Destination port.
    pub dst_port: U16,
    /// Sequence number.
    pub seq: U32,
    /// Acknowledgment number.
    pub ack: U32,
    /// Data Offset (4 bits), reserved (3), control bits (9).
    #[pz(bits(data_offset: 4, reserved: 3, flags: 9))]
    pub off_flags: U16,
    /// Window.
    pub window: U16,
    /// Checksum.
    pub checksum: U16,
    /// Urgent pointer.
    pub urgent: U16,
}

/// The word of the TCP header after the Acknowledgment Number (RFC 9293
/// 3.1): Data Offset, the reserved bits and the control bits, each inside one
/// octet, so each is read from its octet.
#[derive(
    FromBytes, IntoBytes, KnownLayout, Immutable, Unaligned, Clone, Copy, Debug, PartialEq, Eq,
)]
#[repr(C)]
pub struct OffsetWord {
    /// Data Offset (4 bits), reserved (4), control bits (8).
    #[pz(bits(data_offset: 4, reserved: 4, flags: 8))]
    pub word: U16,
}

/// A 32-bit word of fields that each lie inside one octet.
#[derive(
    FromBytes, IntoBytes, KnownLayout, Immutable, Unaligned, Clone, Copy, Debug, PartialEq, Eq,
)]
#[repr(C)]
pub struct Packed32 {
    /// Four fields of 4, 4, 8, 3 and 5 bits and a last octet.
    #[pz(bits(high: 4, next: 4, second: 8, third: 3, fourth: 5, last: 8))]
    pub word: U32,
}

/// A 64-bit word of fields that each lie inside one octet.
#[derive(
    FromBytes, IntoBytes, KnownLayout, Immutable, Unaligned, Clone, Copy, Debug, PartialEq, Eq,
)]
#[repr(C)]
pub struct Packed64 {
    /// A bit, seven bits, an octet, two and six bits, then five octets.
    #[pz(bits(
        top: 1,
        rest: 7,
        second: 8,
        third: 2,
        fourth: 6,
        o4: 8,
        o5: 8,
        o6: 8,
        o7: 8,
        o8: 8
    ))]
    pub word: U64,
}

/// An Ethernet II header: two 6-octet addresses and the `EtherType`.
#[derive(
    FromBytes, IntoBytes, KnownLayout, Immutable, Unaligned, Clone, Copy, Debug, PartialEq, Eq,
)]
#[repr(C)]
pub struct Ethernet {
    /// Destination address.
    pub destination: [u8; 6],
    /// Source address.
    pub source: [u8; 6],
    /// The `EtherType`.
    pub ether_type: U16,
}

/// The IPv4 fixed header (RFC 791 3.1), with its version and length checks.
#[derive(
    FromBytes, IntoBytes, KnownLayout, Immutable, Unaligned, Clone, Copy, Debug, PartialEq, Eq,
)]
#[repr(C)]
#[pz(error = Error, short = Error::Short)]
pub struct Ipv4 {
    /// Version (high four bits) and IHL (low four), in words: version 4
    /// and at least five words.
    #[pz(check(>= 0x40, else Error::Version))]
    #[pz(check(< 0x50, else Error::Version))]
    #[pz(check(>= 0x45, else Error::HeaderLength))]
    pub version_ihl: u8,
    /// Type of service.
    pub tos: u8,
    /// Total length, header included.
    #[pz(check(>= 20, else Error::TotalLength))]
    pub total_length: U16,
    /// Identification.
    pub id: U16,
    /// Flags (3 bits) and fragment offset (13).
    #[pz(bits(flags: 3, fragment_offset: 13))]
    pub fragment: U16,
    /// Time to live.
    pub ttl: u8,
    /// Protocol.
    pub protocol: u8,
    /// Header checksum.
    pub checksum: U16,
    /// Source address.
    pub source: [u8; 4],
    /// Destination address.
    pub destination: [u8; 4],
}

/// An Ethernet frame's headers up to IPv4: one struct nested in another.
#[derive(
    FromBytes, IntoBytes, KnownLayout, Immutable, Unaligned, Clone, Copy, Debug, PartialEq, Eq,
)]
#[repr(C)]
pub struct EthernetIpv4 {
    /// The Ethernet header.
    #[pz(size = 14)]
    pub ethernet: Ethernet,
    /// The IPv4 header.
    #[pz(size = 20)]
    pub ip: Ipv4,
}

/// A record of long octet arrays: a 6-octet kind, a 32-octet key and a
/// 64-octet signature.
#[derive(
    FromBytes, IntoBytes, KnownLayout, Immutable, Unaligned, Clone, Copy, Debug, PartialEq, Eq,
)]
#[repr(C)]
pub struct Signed {
    /// Kind.
    pub kind: [u8; 6],
    /// Key.
    pub key: [u8; 32],
    /// Signature.
    pub signature: [u8; 64],
}

/// The two octets that start a type-length-value option; the length counts
/// them.
#[derive(
    FromBytes, IntoBytes, KnownLayout, Immutable, Unaligned, Clone, Copy, Debug, PartialEq, Eq,
)]
#[repr(C)]
#[pz(error = Error, short = Error::OptionCut)]
pub struct OptionHead {
    /// Kind.
    pub kind: u8,
    /// Length of the whole option.
    #[pz(check(>= 2, else Error::OptionLength))]
    pub length: u8,
}

/// One type-length-value option at the front of `source`: its head, its
/// value, and the octets after it.
///
/// # Errors
///
/// `OptionCut` when the head or the value runs past `source`, and
/// `OptionLength` for a length below two.
#[inline]
pub fn option(source: &[u8]) -> Result<(OptionHead, &[u8], &[u8]), Error> {
    match OptionHead::parse(source) {
        Ok((head, rest)) => {
            let count = usize::from(head.length - 2);
            match fictionet_pz::take(rest, count) {
                Some((value, after)) => Ok((head, value, after)),
                None => Err(Error::OptionCut),
            }
        }
        Err(e) => Err(e),
    }
}
