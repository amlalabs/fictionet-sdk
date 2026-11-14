//! MPTCP: reading and writing the TCP options of Multipath TCP, and the
//! keys, tokens and HMACs its handshakes use, with no I/O.
//!
//! [`MptcpOption`] reads and writes one option through `Wire`. [`token`],
//! [`idsn`] and [`join_hmac`] compute what RFC 8684 derives from the keys,
//! and [`dss_checksum`] the checksum of a mapping. There is no data level,
//! path manager, server layer, or live transport here.
//!
//! Multipath TCP lets one connection use several paths at once, such as
//! Wi-Fi and a mobile network. The first TCP connection, the first
//! subflow, opens with MP_CAPABLE in its SYN, SYN/ACK and ACK, which
//! exchanges a 64-bit key from each host. Each later subflow opens with
//! MP_JOIN, which names the connection by a 32-bit token hashed from the
//! listener's key, and proves the keys are known with an HMAC. Data is
//! placed in one connection-level sequence space with DSS options.
//! ADD_ADDR and REMOVE_ADDR announce and withdraw addresses, MP_PRIO marks
//! a subflow as a backup, MP_FAIL and MP_FASTCLOSE end things abruptly,
//! and MP_TCPRST says why a subflow was reset. Linux has spoken MPTCP
//! since 5.6. This module follows RFC 8684, version 1 of the protocol.
//!
//! Every MPTCP option is TCP option kind 30 ([`KIND`]). Its first 4 bits
//! are a subtype, and the subtype and the option's Length say what
//! follows. [`MptcpOption::parse`] reads the option's data, the bytes
//! after Kind and Length, as a TCP header's option list hands them over,
//! and [`MptcpOption::write`] writes them back. The option's Length is
//! that data's length plus 2. Errors give lengths as the option's Length,
//! as the RFC's figures do.
//!
//! The reader is strict. It refuses a Length the subtype does not define,
//! the unassigned subtypes 0x9 to 0xe and the experimental 0xf, an option
//! longer than the 40 bytes a TCP header has room for, and an MP_CAPABLE
//! that names no crypto algorithm (bits D to H all clear), which RFC 8684
//! says is invalid. Reserved bits are ignored on receipt and written as
//! zero, so an option read and written again may differ from its bytes
//! only in those bits. MP_CAPABLE keeps its version and all its flags.
//!
//! MP_CAPABLE version 0 (RFC 6824) has the same layout, with the
//! sender's key in the SYN too, so the reader takes it at Lengths 12 and
//! 20 only. Bit C, which RFC 6824 left to crypto algorithms that were
//! never assigned, reads as [`Capable::no_new_subflows`]. Version 0's own
//! ADD_ADDR and MP_PRIO layouts are not read here: they fail as Lengths
//! version 1 does not define.
//!
//! The caller knows what this module does not: whether the segment is a
//! SYN, a SYN/ACK or an ACK, which keys belong to which connection, and
//! whether checksums were negotiated. A listener answers an MP_CAPABLE
//! SYN with a SYN/ACK carrying [`Keys::Sender`] and its own random key,
//! checks the keys echoed in the third ACK, and finds a joining subflow's
//! connection by its [`token`].
//!
//! ```
//! use fictionet_protocols::codec::Wire;
//! use fictionet_protocols::mptcp::{
//!     Capable, KIND, Keys, MptcpOption, algorithm, token,
//! };
//!
//! // A Linux client's SYN carries MP_CAPABLE version 1: Kind 30,
//! // Length 4, subtype 0 and version 1, then flag H (HMAC-SHA256). It
//! // sets flag A, for checksums, only when net.mptcp.checksum_enabled
//! // is on, which it is not by default.
//! let syn = [KIND, 4, 0x01, 0x01];
//! let MptcpOption::Capable(offer) = MptcpOption::parse(&syn[2..]).unwrap() else {
//!     unreachable!()
//! };
//! assert_eq!((offer.version, offer.keys), (1, Keys::Absent));
//! assert!(!offer.checksum_required);
//!
//! // The listener picks a key and sends it back in the SYN/ACK, choosing
//! // HMAC-SHA256.
//! let key = 0x0123_4567_89ab_cdef;
//! let answer = MptcpOption::Capable(Capable {
//!     algorithms: algorithm::HMAC_SHA256,
//!     keys: Keys::Sender(key),
//!     ..offer
//! });
//! let data = answer.to_bytes().unwrap();
//! assert_eq!(data.len() + 2, 12);
//! assert_eq!(data[..2], [0x01, 0x01]);
//!
//! // A joining subflow names this connection by the key's token.
//! assert_eq!(token(key), 0x55c5_3f5d);
//! ```

use core::net::{IpAddr, Ipv4Addr, Ipv6Addr};

use crate::codec::{Reader, Truncated, Wire};

/// The TCP option kind every MPTCP option has (RFC 8684 section 7.1).
pub const KIND: u8 = 30;
/// The MPTCP version this module follows, RFC 8684's.
pub const VERSION: u8 = 1;
/// The longest option Length: a TCP header has 40 bytes for options.
pub const MAX_LEN: usize = 40;
/// The most Address IDs one REMOVE_ADDR can carry, in the longest option.
pub const MAX_REMOVE_IDS: usize = MAX_LEN - 3;

/// The subtype in the first 4 bits of every MPTCP option (RFC 8684
/// section 7.2). 0x9 to 0xe are unassigned.
pub mod subtype {
    /// Multipath Capable: opens the first subflow.
    pub const MP_CAPABLE: u8 = 0x0;
    /// Join Connection: opens another subflow.
    pub const MP_JOIN: u8 = 0x1;
    /// Data Sequence Signal: data acknowledgment and mapping.
    pub const DSS: u8 = 0x2;
    /// Add Address.
    pub const ADD_ADDR: u8 = 0x3;
    /// Remove Address.
    pub const REMOVE_ADDR: u8 = 0x4;
    /// Change Subflow Priority.
    pub const MP_PRIO: u8 = 0x5;
    /// Fallback.
    pub const MP_FAIL: u8 = 0x6;
    /// Fast Close.
    pub const MP_FASTCLOSE: u8 = 0x7;
    /// Subflow Reset.
    pub const MP_TCPRST: u8 = 0x8;
    /// Reserved for private experiments. Readers refuse it, since no
    /// layout is defined.
    pub const MP_EXPERIMENTAL: u8 = 0xf;
}

/// Bits D to H of MP_CAPABLE, which negotiate the crypto algorithm
/// (RFC 8684 section 7.3). The initiator sets one bit for each algorithm
/// it supports, and the responder answers with the one it chose.
pub mod algorithm {
    /// Bit H: HMAC-SHA256, the only algorithm RFC 8684 assigns. In
    /// version 0 (RFC 6824) the same bit meant HMAC-SHA1.
    pub const HMAC_SHA256: u8 = 0x01;
    /// All of bits D to H.
    pub const ALL: u8 = 0x1f;
}

/// MP_TCPRST reason codes (RFC 8684 section 3.6). Readers keep any
/// value as given.
pub mod reason {
    /// Unspecified error: the subflow is no longer available.
    pub const UNSPECIFIED: u8 = 0x00;
    /// An error in processing MPTCP options.
    pub const MPTCP_SPECIFIC: u8 = 0x01;
    /// The sender lacks resources for the subflow.
    pub const LACK_OF_RESOURCES: u8 = 0x02;
    /// The sender's policy prohibits the subflow.
    pub const ADMINISTRATIVELY_PROHIBITED: u8 = 0x03;
    /// Too much data outstanding on the subflow.
    pub const TOO_MUCH_OUTSTANDING_DATA: u8 = 0x04;
    /// The subflow performed too poorly.
    pub const UNACCEPTABLE_PERFORMANCE: u8 = 0x05;
    /// A middlebox interfered with MPTCP signaling.
    pub const MIDDLEBOX_INTERFERENCE: u8 = 0x06;
}

/// One MPTCP option (RFC 8684 section 3), from its subtype on.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum MptcpOption {
    /// MP_CAPABLE (section 3.1), on the first subflow's handshake and,
    /// with data parameters, on the initiator's first data.
    Capable(Capable),
    /// MP_JOIN (section 3.2), on a later subflow's handshake.
    Join(Join),
    /// DSS (section 3.3).
    Dss(Dss),
    /// ADD_ADDR (section 3.4.1).
    AddAddr(AddAddr),
    /// REMOVE_ADDR (section 3.4.2): the Address IDs withdrawn, at least
    /// one and at most [`MAX_REMOVE_IDS`].
    RemoveAddr {
        /// The Address IDs, in the order sent.
        address_ids: Vec<u8>,
    },
    /// MP_PRIO (section 3.3.8): changes the backup flag of the subflow
    /// it is sent on.
    Prio {
        /// The B flag: the sender asks that this subflow carry data only
        /// when no subflow without it is usable.
        backup: bool,
    },
    /// MP_FAIL (section 3.7): the data sequence number at the start of
    /// the mapping whose checksum failed.
    Fail {
        /// The full 64-bit data sequence number.
        data_sequence_number: DataSequence,
    },
    /// MP_FASTCLOSE (section 3.5): closes the whole connection at once.
    FastClose {
        /// The key of the host receiving the option, as it declared it
        /// in MP_CAPABLE.
        receiver_key: u64,
    },
    /// MP_TCPRST (section 3.6), on a RST: why the subflow was reset.
    TcpRst {
        /// The T flag: the error is transient, so the peer may try the
        /// path again.
        transient: bool,
        /// One of the [`reason`] codes, or another byte.
        reason: u8,
    },
}

/// MP_CAPABLE (RFC 8684 section 3.1, figure 4): the version, the flags
/// and the keys the option's Length says are there.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct Capable {
    /// The MPTCP version, 4 bits: [`VERSION`] for RFC 8684, 0 for RFC
    /// 6824. Writers refuse a value above 15.
    pub version: u8,
    /// Flag A: checksums required.
    pub checksum_required: bool,
    /// Flag B: the extensibility flag, which RFC 8684 says to send as 0.
    /// A host that does not understand it ignores the option.
    pub extensibility: bool,
    /// Flag C: the sender accepts no more subflows to the source address
    /// and port of this packet.
    pub no_new_subflows: bool,
    /// Flags D to H, the crypto algorithms offered or chosen, as the low
    /// 5 bits: see [`algorithm`]. Never 0, and writers refuse a value
    /// above [`algorithm::ALL`].
    pub algorithms: u8,
    /// The keys and data parameters.
    pub keys: Keys,
}

/// What follows MP_CAPABLE's flags, which its Length decides. "Sender"
/// and "receiver" are those of the packet the option is on.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Keys {
    /// Nothing (Length 4): a version 1 SYN.
    Absent,
    /// The sender's key (Length 12): a SYN/ACK, or a version 0 SYN.
    Sender(u64),
    /// Both keys (Length 20): the initiator's key, then the listener's,
    /// on the third ACK.
    Both {
        /// The sender's key.
        sender: u64,
        /// The receiver's key, echoed back.
        receiver: u64,
    },
    /// Both keys and the first data's parameters (Length 22, or 24 with
    /// a checksum): the initiator's first data. Version 1 only.
    Data {
        /// The sender's key.
        sender: u64,
        /// The receiver's key, echoed back.
        receiver: u64,
        /// How many bytes of the segment's payload the mapping covers.
        data_level_length: u16,
        /// The DSS checksum, present when checksums were negotiated.
        checksum: Option<u16>,
    },
}

/// MP_JOIN (RFC 8684 section 3.2), in the form for each packet of a new
/// subflow's handshake. The option's Length tells the forms apart.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Join {
    /// On the SYN (Length 12, figure 5).
    Syn {
        /// The B flag: the sender wants this subflow kept as a backup.
        backup: bool,
        /// The sender's identifier for its source address.
        address_id: u8,
        /// The receiver's [`token`], naming the connection to join.
        token: u32,
        /// The sender's random number.
        random: u32,
    },
    /// On the SYN/ACK (Length 16, figure 6).
    SynAck {
        /// The B flag, as on the SYN.
        backup: bool,
        /// The sender's identifier for its source address.
        address_id: u8,
        /// The leftmost 64 bits of the sender's [`join_hmac`].
        hmac: [u8; 8],
        /// The sender's random number.
        random: u32,
    },
    /// On the initiator's first ACK (Length 24, figure 7).
    Ack {
        /// The leftmost 160 bits of the sender's [`join_hmac`].
        hmac: [u8; 20],
    },
}

/// A full MPTCP data sequence number, modulo 2^64.
///
/// Serial ordering is defined only within a half-space. In particular,
/// numbers exactly 2^63 apart have no order. There is deliberately no `Ord`:
/// sequence numbers cannot be sorted as ordinary integers.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct DataSequence(u64);

impl DataSequence {
    /// Reads the bits of a full data sequence number from the wire or digest.
    pub const fn new(bits: u64) -> Self {
        Self(bits)
    }

    /// The bits to write to a full-width wire field.
    pub const fn to_bits(self) -> u64 {
        self.0
    }

    /// The low 32 bits used by a short DSS field.
    pub const fn short(self) -> u32 {
        self.0 as u32
    }

    /// Advances within the serial half-space, wrapping at 2^64.
    ///
    /// Panics if the increment is at least 2^63, whose order is undefined.
    pub fn advance(self, bytes: u64) -> Self {
        assert!(
            bytes <= i64::MAX as u64,
            "data sequence increment exceeds half-space"
        );
        Self(self.0.wrapping_add(bytes))
    }

    /// Signed serial displacement from `other`, or `None` at exactly 2^63.
    pub fn offset_from(self, other: Self) -> Option<i64> {
        let distance = self.0.wrapping_sub(other.0) as i64;
        (distance != i64::MIN).then_some(distance)
    }

    /// Whether this number is at or before `other` in serial order.
    /// An ambiguous half-space distance returns false.
    pub fn at_or_before(self, other: Self) -> bool {
        self.offset_from(other)
            .is_some_and(|distance| distance <= 0)
    }

    /// Expands a DSS field near this position. A short field exactly half
    /// its 32-bit space away goes backward; a full field is already expanded.
    pub fn expand(self, sequence: Sequence) -> Self {
        match sequence {
            Sequence::Long(full) => full,
            Sequence::Short(low) => {
                let distance = low.wrapping_sub(self.short()) as i32;
                Self(self.0.wrapping_add_signed(i64::from(distance)))
            }
        }
    }
}

/// A data sequence number or Data ACK in DSS, which a flag makes 4 or 8
/// octets long. The default is the 8-octet 0.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Sequence {
    /// A 4-octet number: the low 32 bits of the 64-bit one.
    Short(u32),
    /// An 8-octet number.
    Long(DataSequence),
}

impl Default for Sequence {
    fn default() -> Sequence {
        Sequence::Long(DataSequence::new(0))
    }
}

/// DSS (RFC 8684 section 3.3, figure 9): a Data ACK, a mapping, both or
/// neither, and the DATA_FIN flag. The default has neither.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct Dss {
    /// Flag A, with flag a giving the size: the next data sequence
    /// number the sender expects.
    pub data_ack: Option<Sequence>,
    /// Flag M, with flag m giving the size of its data sequence number.
    pub mapping: Option<Mapping>,
    /// Flag F: DATA_FIN, the mapping covers the sender's last data.
    pub data_fin: bool,
}

/// A data sequence mapping (RFC 8684 section 3.3.1): which bytes of the
/// subflow carry which bytes of the connection.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
pub struct Mapping {
    /// The data sequence number of the first byte mapped.
    pub data_sequence_number: Sequence,
    /// The subflow sequence number of the first byte, relative to the
    /// subflow's SYN.
    pub subflow_sequence_number: u32,
    /// How many bytes the mapping covers. 0 is the infinite mapping a
    /// host falls back to TCP with.
    pub data_level_length: u16,
    /// The DSS checksum, present when checksums were negotiated. The
    /// option's Length tells whether it is there.
    pub checksum: Option<u16>,
}

/// ADD_ADDR (RFC 8684 section 3.4.1, figure 12): an address, and maybe a
/// port, on which the sender can be reached.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub struct AddAddr {
    /// The sender's identifier for the address.
    pub address_id: u8,
    /// The address, IPv4 or IPv6.
    pub address: IpAddr,
    /// The port, when it differs from the current subflow's.
    pub port: Option<u16>,
    /// The rightmost 64 bits of the sender's HMAC over the Address ID,
    /// address and port. `None` is an echo (flag E), which acknowledges
    /// an ADD_ADDR received and carries no HMAC.
    pub hmac: Option<[u8; 8]>,
}

/// Why an MPTCP option cannot be read or written. A host that cannot
/// read an option ignores it, which for MP_CAPABLE means falling back to
/// plain TCP.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Error {
    /// The value cannot be written without changing it.
    Unwritable,
    /// The option had no data, so no subtype (Length 2).
    NoSubtype,
    /// The option's Length was over [`MAX_LEN`], more than a TCP header
    /// holds. It holds the Length.
    TooLong(usize),
    /// An unassigned subtype, or [`subtype::MP_EXPERIMENTAL`]. It holds
    /// the subtype.
    Subtype(u8),
    /// A Length the subtype does not define with these flags or this
    /// version.
    Length {
        /// The subtype.
        subtype: u8,
        /// The option's Length.
        length: usize,
    },
    /// MP_CAPABLE with flags D to H all clear, which names no crypto
    /// algorithm. RFC 8684 section 3.1 says to treat it as invalid.
    NoAlgorithm,
}

impl std::fmt::Display for Error {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        match self {
            Error::Unwritable => f.write_str("value cannot be written without changing it"),
            Error::NoSubtype => f.write_str("MPTCP option with no subtype"),
            Error::TooLong(n) => write!(f, "MPTCP option of length {n}, over {MAX_LEN}"),
            Error::Subtype(s) => write!(f, "MPTCP subtype {s:#x} has no defined layout"),
            Error::Length { subtype, length } => {
                write!(
                    f,
                    "MPTCP subtype {subtype:#x} does not define length {length}"
                )
            }
            Error::NoAlgorithm => f.write_str("MP_CAPABLE names no crypto algorithm"),
        }
    }
}

impl std::error::Error for Error {}

impl MptcpOption {
    /// The option's subtype, one of the [`subtype`] values.
    pub fn subtype(&self) -> u8 {
        match self {
            MptcpOption::Capable(_) => subtype::MP_CAPABLE,
            MptcpOption::Join(_) => subtype::MP_JOIN,
            MptcpOption::Dss(_) => subtype::DSS,
            MptcpOption::AddAddr(_) => subtype::ADD_ADDR,
            MptcpOption::RemoveAddr { .. } => subtype::REMOVE_ADDR,
            MptcpOption::Prio { .. } => subtype::MP_PRIO,
            MptcpOption::Fail { .. } => subtype::MP_FAIL,
            MptcpOption::FastClose { .. } => subtype::MP_FASTCLOSE,
            MptcpOption::TcpRst { .. } => subtype::MP_TCPRST,
        }
    }
}

/// DSS flag bits, in the option's second byte.
const DSS_DATA_FIN: u8 = 0x10;
const DSS_LONG_DSN: u8 = 0x08;
const DSS_MAPPING: u8 = 0x04;
const DSS_LONG_ACK: u8 = 0x02;
const DSS_ACK: u8 = 0x01;

/// MP_CAPABLE flag bits A, B and C.
const CAPABLE_A: u8 = 0x80;
const CAPABLE_B: u8 = 0x40;
const CAPABLE_C: u8 = 0x20;

/// The lowest bit of the subtype's nibble: B in MP_JOIN and MP_PRIO, E in
/// ADD_ADDR, T in MP_TCPRST.
const LOW_FLAG: u8 = 0x01;

impl Wire for MptcpOption {
    type ParseError = Error;
    type WriteError = Error;

    /// Reads one option from its data, the bytes after Kind and Length.
    /// Refuses unassigned subtypes and Lengths the subtype does not
    /// define. Reads the whole input.
    fn parse(data: &[u8]) -> Result<MptcpOption, Error> {
        let length = data.len() + 2;
        if length > MAX_LEN {
            return Err(Error::TooLong(length));
        }
        let Some((&first, rest)) = data.split_first() else {
            return Err(Error::NoSubtype);
        };
        let sub = first >> 4;
        let low = first & 0x0f;
        let bad = Error::Length {
            subtype: sub,
            length,
        };
        // Every read below is within a length checked first, so a short
        // read cannot happen. It still fails as the Length, not a panic.
        let mut r = Reader::new(rest);
        let short = |_: Truncated| bad;
        let option = match sub {
            subtype::MP_CAPABLE => {
                let flags = r.u8().map_err(short)?;
                let keys = match rest.len() {
                    1 => Keys::Absent,
                    9 => Keys::Sender(r.u64_be().map_err(short)?),
                    17 => Keys::Both {
                        sender: r.u64_be().map_err(short)?,
                        receiver: r.u64_be().map_err(short)?,
                    },
                    19 | 21 => Keys::Data {
                        sender: r.u64_be().map_err(short)?,
                        receiver: r.u64_be().map_err(short)?,
                        data_level_length: r.u16_be().map_err(short)?,
                        checksum: match r.remaining() {
                            0 => None,
                            _ => Some(r.u16_be().map_err(short)?),
                        },
                    },
                    _ => return Err(bad),
                };
                if low == 0 && !matches!(keys, Keys::Sender(_) | Keys::Both { .. }) {
                    return Err(bad);
                }
                let algorithms = flags & algorithm::ALL;
                if algorithms == 0 {
                    return Err(Error::NoAlgorithm);
                }
                MptcpOption::Capable(Capable {
                    version: low,
                    checksum_required: flags & CAPABLE_A != 0,
                    extensibility: flags & CAPABLE_B != 0,
                    no_new_subflows: flags & CAPABLE_C != 0,
                    algorithms,
                    keys,
                })
            }
            subtype::MP_JOIN => {
                let backup = low & LOW_FLAG != 0;
                MptcpOption::Join(match length {
                    12 => Join::Syn {
                        backup,
                        address_id: r.u8().map_err(short)?,
                        token: r.u32_be().map_err(short)?,
                        random: r.u32_be().map_err(short)?,
                    },
                    16 => Join::SynAck {
                        backup,
                        address_id: r.u8().map_err(short)?,
                        hmac: r.array().map_err(short)?,
                        random: r.u32_be().map_err(short)?,
                    },
                    24 => {
                        r.skip(1).map_err(short)?;
                        Join::Ack {
                            hmac: r.array().map_err(short)?,
                        }
                    }
                    _ => return Err(bad),
                })
            }
            subtype::DSS => {
                let flags = r.u8().map_err(short)?;
                let ack_len = match (flags & DSS_ACK != 0, flags & DSS_LONG_ACK != 0) {
                    (false, _) => 0,
                    (true, false) => 4,
                    (true, true) => 8,
                };
                let dsn_len = match (flags & DSS_MAPPING != 0, flags & DSS_LONG_DSN != 0) {
                    (false, _) => None,
                    (true, false) => Some(4),
                    (true, true) => Some(8),
                };
                // The mapping is the DSN, 4 octets of subflow sequence
                // number and 2 of data-level length, then maybe 2 of
                // checksum.
                let checksum = match dsn_len {
                    None if rest.len() == 1 + ack_len => false,
                    Some(n) if rest.len() == 1 + ack_len + n + 6 => false,
                    Some(n) if rest.len() == 1 + ack_len + n + 8 => true,
                    _ => return Err(bad),
                };
                let data_ack = match ack_len {
                    0 => None,
                    4 => Some(Sequence::Short(r.u32_be().map_err(short)?)),
                    _ => Some(Sequence::Long(DataSequence::new(
                        r.u64_be().map_err(short)?,
                    ))),
                };
                let mapping = match dsn_len {
                    None => None,
                    Some(n) => Some(Mapping {
                        data_sequence_number: if n == 4 {
                            Sequence::Short(r.u32_be().map_err(short)?)
                        } else {
                            Sequence::Long(DataSequence::new(r.u64_be().map_err(short)?))
                        },
                        subflow_sequence_number: r.u32_be().map_err(short)?,
                        data_level_length: r.u16_be().map_err(short)?,
                        checksum: if checksum {
                            Some(r.u16_be().map_err(short)?)
                        } else {
                            None
                        },
                    }),
                };
                MptcpOption::Dss(Dss {
                    data_ack,
                    mapping,
                    data_fin: flags & DSS_DATA_FIN != 0,
                })
            }
            subtype::ADD_ADDR => {
                let echo = low & LOW_FLAG != 0;
                let address_id = r.u8().map_err(short)?;
                // After the Address ID: the address, 2 octets of port if
                // given, and 8 of HMAC unless this is an echo.
                let hmac_len = if echo { 0 } else { 8 };
                let after = rest.len().saturating_sub(1).saturating_sub(hmac_len);
                let (v6, port) = match after {
                    4 => (false, false),
                    6 => (false, true),
                    16 => (true, false),
                    18 => (true, true),
                    _ => return Err(bad),
                };
                if rest.len() != 1 + after + hmac_len {
                    return Err(bad);
                }
                let address = if v6 {
                    IpAddr::V6(Ipv6Addr::from(r.array::<16>().map_err(short)?))
                } else {
                    IpAddr::V4(Ipv4Addr::from(r.array::<4>().map_err(short)?))
                };
                MptcpOption::AddAddr(AddAddr {
                    address_id,
                    address,
                    port: if port {
                        Some(r.u16_be().map_err(short)?)
                    } else {
                        None
                    },
                    hmac: if echo {
                        None
                    } else {
                        Some(r.array().map_err(short)?)
                    },
                })
            }
            subtype::REMOVE_ADDR => {
                if rest.is_empty() {
                    return Err(bad);
                }
                MptcpOption::RemoveAddr {
                    address_ids: r.rest().to_vec(),
                }
            }
            subtype::MP_PRIO => {
                if !rest.is_empty() {
                    return Err(bad);
                }
                MptcpOption::Prio {
                    backup: low & LOW_FLAG != 0,
                }
            }
            subtype::MP_FAIL | subtype::MP_FASTCLOSE => {
                if length != 12 {
                    return Err(bad);
                }
                r.skip(1).map_err(short)?;
                let value = r.u64_be().map_err(short)?;
                if sub == subtype::MP_FAIL {
                    MptcpOption::Fail {
                        data_sequence_number: DataSequence::new(value),
                    }
                } else {
                    MptcpOption::FastClose {
                        receiver_key: value,
                    }
                }
            }
            subtype::MP_TCPRST => {
                if length != 4 {
                    return Err(bad);
                }
                MptcpOption::TcpRst {
                    transient: low & LOW_FLAG != 0,
                    reason: r.u8().map_err(short)?,
                }
            }
            other => return Err(Error::Subtype(other)),
        };
        r.finish().map_err(|_| bad)?;
        Ok(option)
    }

    /// Appends the option's data, the bytes after Kind and Length.
    /// Refuses an MP_CAPABLE version above 15, algorithms that are 0 or
    /// above [`algorithm::ALL`], version 0 keys that RFC 6824 does not
    /// define, and a REMOVE_ADDR with no Address IDs or more than
    /// [`MAX_REMOVE_IDS`]. Leaves the destination unchanged on error.
    fn write(&self, dst: &mut Vec<u8>) -> Result<(), Error> {
        let mut b = Vec::with_capacity(MAX_LEN - 2);
        let sub = self.subtype() << 4;
        match self {
            MptcpOption::Capable(c) => {
                if c.version > 0x0f || c.algorithms == 0 || c.algorithms > algorithm::ALL {
                    return Err(Error::Unwritable);
                }
                if c.version == 0 && !matches!(c.keys, Keys::Sender(_) | Keys::Both { .. }) {
                    return Err(Error::Unwritable);
                }
                let mut flags = c.algorithms;
                if c.checksum_required {
                    flags |= CAPABLE_A;
                }
                if c.extensibility {
                    flags |= CAPABLE_B;
                }
                if c.no_new_subflows {
                    flags |= CAPABLE_C;
                }
                b.extend_from_slice(&[sub | c.version, flags]);
                match c.keys {
                    Keys::Absent => {}
                    Keys::Sender(key) => b.extend_from_slice(&key.to_be_bytes()),
                    Keys::Both { sender, receiver } => {
                        b.extend_from_slice(&sender.to_be_bytes());
                        b.extend_from_slice(&receiver.to_be_bytes());
                    }
                    Keys::Data {
                        sender,
                        receiver,
                        data_level_length,
                        checksum,
                    } => {
                        b.extend_from_slice(&sender.to_be_bytes());
                        b.extend_from_slice(&receiver.to_be_bytes());
                        b.extend_from_slice(&data_level_length.to_be_bytes());
                        if let Some(sum) = checksum {
                            b.extend_from_slice(&sum.to_be_bytes());
                        }
                    }
                }
            }
            MptcpOption::Join(Join::Syn {
                backup,
                address_id,
                token,
                random,
            }) => {
                b.extend_from_slice(&[sub | u8::from(*backup), *address_id]);
                b.extend_from_slice(&token.to_be_bytes());
                b.extend_from_slice(&random.to_be_bytes());
            }
            MptcpOption::Join(Join::SynAck {
                backup,
                address_id,
                hmac,
                random,
            }) => {
                b.extend_from_slice(&[sub | u8::from(*backup), *address_id]);
                b.extend_from_slice(hmac);
                b.extend_from_slice(&random.to_be_bytes());
            }
            MptcpOption::Join(Join::Ack { hmac }) => {
                b.extend_from_slice(&[sub, 0]);
                b.extend_from_slice(hmac);
            }
            MptcpOption::Dss(d) => {
                let mut flags = 0;
                if d.data_fin {
                    flags |= DSS_DATA_FIN;
                }
                if let Some(ack) = d.data_ack {
                    flags |= DSS_ACK;
                    if matches!(ack, Sequence::Long(_)) {
                        flags |= DSS_LONG_ACK;
                    }
                }
                if let Some(m) = d.mapping {
                    flags |= DSS_MAPPING;
                    if matches!(m.data_sequence_number, Sequence::Long(_)) {
                        flags |= DSS_LONG_DSN;
                    }
                }
                b.extend_from_slice(&[sub, flags]);
                if let Some(ack) = d.data_ack {
                    write_sequence(ack, &mut b);
                }
                if let Some(m) = d.mapping {
                    write_sequence(m.data_sequence_number, &mut b);
                    b.extend_from_slice(&m.subflow_sequence_number.to_be_bytes());
                    b.extend_from_slice(&m.data_level_length.to_be_bytes());
                    if let Some(sum) = m.checksum {
                        b.extend_from_slice(&sum.to_be_bytes());
                    }
                }
            }
            MptcpOption::AddAddr(a) => {
                b.extend_from_slice(&[sub | u8::from(a.hmac.is_none()), a.address_id]);
                match a.address {
                    IpAddr::V4(v4) => b.extend_from_slice(&v4.octets()),
                    IpAddr::V6(v6) => b.extend_from_slice(&v6.octets()),
                }
                if let Some(port) = a.port {
                    b.extend_from_slice(&port.to_be_bytes());
                }
                if let Some(hmac) = a.hmac {
                    b.extend_from_slice(&hmac);
                }
            }
            MptcpOption::RemoveAddr { address_ids } => {
                if address_ids.is_empty() || address_ids.len() > MAX_REMOVE_IDS {
                    return Err(Error::Unwritable);
                }
                b.push(sub);
                b.extend_from_slice(address_ids);
            }
            MptcpOption::Prio { backup } => b.push(sub | u8::from(*backup)),
            MptcpOption::Fail {
                data_sequence_number,
            } => {
                b.extend_from_slice(&[sub, 0]);
                b.extend_from_slice(&data_sequence_number.to_bits().to_be_bytes());
            }
            MptcpOption::FastClose {
                receiver_key: value,
            } => {
                b.extend_from_slice(&[sub, 0]);
                b.extend_from_slice(&value.to_be_bytes());
            }
            MptcpOption::TcpRst { transient, reason } => {
                b.extend_from_slice(&[sub | u8::from(*transient), *reason]);
            }
        }
        dst.extend_from_slice(&b);
        Ok(())
    }
}

fn write_sequence(s: Sequence, b: &mut Vec<u8>) {
    match s {
        Sequence::Short(n) => b.extend_from_slice(&n.to_be_bytes()),
        Sequence::Long(n) => b.extend_from_slice(&n.to_bits().to_be_bytes()),
    }
}

/// The SHA-256 digest of a key in network byte order, as RFC 8684
/// section 3.1 hashes it.
fn key_digest(key: u64) -> [u8; 32] {
    let digest = ring::digest::digest(&ring::digest::SHA256, &key.to_be_bytes());
    let mut out = [0; 32];
    out.copy_from_slice(digest.as_ref());
    out
}

/// A key's token (RFC 8684 section 3.1): the most significant 32 bits of
/// its SHA-256 hash. MP_JOIN names a connection by the receiver's token.
///
/// ```
/// use fictionet_protocols::mptcp::token;
/// assert_eq!(token(0xfedc_ba98_7654_3210), 0x18f9_781b);
/// ```
pub fn token(key: u64) -> u32 {
    let d = key_digest(key);
    u32::from_be_bytes([d[0], d[1], d[2], d[3]])
}

/// A key's initial data sequence number (RFC 8684 section 3.1): the least
/// significant 64 bits of its SHA-256 hash. The SYN takes the first data
/// sequence number, so a host's first data byte is IDSN + 1.
///
/// ```
/// use fictionet_protocols::mptcp::idsn;
/// assert_eq!(idsn(0xfedc_ba98_7654_3210).to_bits(), 0x2808_18bf_0fa7_e28e);
/// ```
pub fn idsn(key: u64) -> DataSequence {
    let d = key_digest(key);
    let mut low = [0; 8];
    low.copy_from_slice(&d[24..]);
    DataSequence::new(u64::from_be_bytes(low))
}

/// The HMAC-SHA256 a host sends in MP_JOIN (RFC 8684 section 3.2): keyed
/// with its own key then its peer's, over its own random number then its
/// peer's. [`Join::SynAck`] carries the leftmost 8 bytes and [`Join::Ack`]
/// the leftmost 20.
///
/// ```
/// use fictionet_protocols::mptcp::join_hmac;
/// // The listener B answers a join from A: HMAC-B uses Key-B + Key-A
/// // and R-B + R-A.
/// let (key_a, key_b) = (0x0123_4567_89ab_cdef, 0xfedc_ba98_7654_3210);
/// let hmac_b = join_hmac(key_b, key_a, 0xaabb_ccdd, 0x1122_3344);
/// assert_eq!(hmac_b[..8], [0x3b, 0xae, 0x5a, 0xbc, 0x81, 0x0a, 0x33, 0xc2]);
/// ```
pub fn join_hmac(own_key: u64, peer_key: u64, own_random: u32, peer_random: u32) -> [u8; 32] {
    let mut key = [0; 16];
    key[..8].copy_from_slice(&own_key.to_be_bytes());
    key[8..].copy_from_slice(&peer_key.to_be_bytes());
    let mut message = [0; 8];
    message[..4].copy_from_slice(&own_random.to_be_bytes());
    message[4..].copy_from_slice(&peer_random.to_be_bytes());
    let tag = ring::hmac::sign(
        &ring::hmac::Key::new(ring::hmac::HMAC_SHA256, &key),
        &message,
    );
    let mut out = [0; 32];
    out.copy_from_slice(tag.as_ref());
    out
}

/// The DSS checksum of a mapping (RFC 8684 section 3.3.1): the Internet
/// checksum of a pseudo-header, which holds the full 64-bit data sequence
/// number, the relative subflow sequence number, the Data-Level Length and
/// two zero bytes, followed by the bytes the mapping covers. A DATA_FIN
/// with no data covers no bytes.
///
/// ```
/// use fictionet_protocols::mptcp::{DataSequence, dss_checksum};
/// let sum = dss_checksum(DataSequence::new(0x0102_0304_0506_0708), 1, 2, b"hi");
/// assert_eq!(sum, 0x877f);
/// ```
pub fn dss_checksum(
    data_sequence_number: DataSequence,
    subflow_sequence_number: u32,
    data_level_length: u16,
    data: &[u8],
) -> u16 {
    use crate::ip;
    let mut header = [0; 16];
    header[..8].copy_from_slice(&data_sequence_number.to_bits().to_be_bytes());
    header[8..12].copy_from_slice(&subflow_sequence_number.to_be_bytes());
    header[12..14].copy_from_slice(&data_level_length.to_be_bytes());
    ip::fold(ip::sum(ip::sum(0, &header), data))
}

