//! Messages: MP_CAPABLE, MP_JOIN, DSS, ADD_ADDR, REMOVE_ADDR, MP_PRIO,
//! MP_FAIL, MP_FASTCLOSE, MP_TCPRST and MP_EXPERIMENTAL, after RFC 8684.
//! MP_CAPABLE also reads the key forms of RFC 6824.
//!
//! Each parser reads one complete TCP option, including Kind and Length.
//! The octets are kept as they arrive, in the forty a TCP option can have,
//! and decoded when Length of them are in; address identifiers and the
//! experimental payload are a codec span into the original option, suitable
//! for inspecting captured packets.
//! The emitter derives Length and flags from the fields and clears reserved
//! bits. Checksums and authentication fields are carried, not calculated:
//! verifying them needs the connection's keys, mapping and payload.

use fictionet_codec::parse::Bytewise;
use fictionet_codec::view::{Name, Place, Value as ViewValue, View};

use fictionet_codec::parse::Span;
use fictionet_codec::{Emit, Fed, Parse};
use fictionet_codec::{SM, Source};
use fictionet_core::Time;

/// The TCP option kind every MPTCP option has.
pub const KIND: u8 = 30;
/// The version specified by RFC 8684.
pub const VERSION: u8 = 1;
/// The most bytes in one TCP option.
pub const MAX_LEN: usize = 40;
/// The most identifiers in REMOVE_ADDR.
pub const MAX_REMOVE_IDS: usize = MAX_LEN - 3;

/// MPTCP option subtypes.
pub mod subtype {
    #![allow(missing_docs)]
    pub const MP_CAPABLE: u8 = 0x0;
    pub const MP_JOIN: u8 = 0x1;
    pub const DSS: u8 = 0x2;
    pub const ADD_ADDR: u8 = 0x3;
    pub const REMOVE_ADDR: u8 = 0x4;
    pub const MP_PRIO: u8 = 0x5;
    pub const MP_FAIL: u8 = 0x6;
    pub const MP_FASTCLOSE: u8 = 0x7;
    pub const MP_TCPRST: u8 = 0x8;
    pub const MP_EXPERIMENTAL: u8 = 0xf;
}

/// MP_CAPABLE algorithm bits.
pub mod algorithm {
    #![allow(missing_docs)]
    pub const HMAC_SHA256: u8 = 0x01;
    /// Bits D to H, the crypto bits of RFC 8684 §3.1.
    pub const ALL: u8 = 0x1f;
    /// Bits C to H, the crypto bits of RFC 6824 §3.1 (version 0).
    pub const ALL_V0: u8 = 0x3f;
}

/// MP_TCPRST reason codes.
pub mod reason {
    #![allow(missing_docs)]
    pub const UNSPECIFIED: u8 = 0x00;
    pub const MPTCP_SPECIFIC: u8 = 0x01;
    pub const LACK_OF_RESOURCES: u8 = 0x02;
    pub const ADMINISTRATIVELY_PROHIBITED: u8 = 0x03;
    pub const TOO_MUCH_OUTSTANDING_DATA: u8 = 0x04;
    pub const UNACCEPTABLE_PERFORMANCE: u8 = 0x05;
    pub const MIDDLEBOX_INTERFERENCE: u8 = 0x06;
}

const DSS_DATA_FIN: u8 = 0x10;
const DSS_LONG_DSN: u8 = 0x08;
const DSS_MAPPING: u8 = 0x04;
const DSS_LONG_ACK: u8 = 0x02;
const DSS_ACK: u8 = 0x01;
const CAPABLE_A: u8 = 0x80;
const CAPABLE_B: u8 = 0x40;
const CAPABLE_C: u8 = 0x20;
const LOW_FLAG: u8 = 0x01;

/// A malformed option or a value with no defined encoding.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Error {
    /// Input ended inside an option.
    Cut,
    /// Kind is not MPTCP.
    Kind,
    /// Length does not describe this subtype and its flags.
    Length,
    /// The subtype has no defined layout.
    Subtype,
    /// MP_CAPABLE names no algorithm, or a value exceeds its field.
    Value,
    /// A span is outside the supplied backing bytes.
    Span,
    /// MP_CAPABLE sets the extensibility bit B, for which no layout is
    /// defined (RFC 8684 §3.1, RFC 6824 §3.1).
    Extensibility,
    /// MP_CAPABLE names a version above 1 outside the SYN's form: only a SYN
    /// proposes a higher version (RFC 8684 §3.1).
    Version,
}

/// Whether two optional 16-bit fields are equal, written out: the standard
/// library's `Option::eq` translates to an axiom.
const fn same_u16(a: Option<u16>, b: Option<u16>) -> bool {
    match (a, b) {
        (Some(a), Some(b)) => a == b,
        (None, None) => true,
        _ => false,
    }
}

/// Key fields selected by MP_CAPABLE's length.
#[derive(Clone, Copy, Debug, Eq)]
pub enum Keys {
    Absent,
    Sender(u64),
    Both {
        sender: u64,
        receiver: u64,
    },
    Data {
        sender: u64,
        receiver: u64,
        data_level_length: u16,
        checksum: Option<u16>,
    },
}

/// Written out: the derived `PartialEq` compares the `Option` field with the
/// standard library's `Option::eq`, which Aeneas translates to an axiom.
impl PartialEq for Keys {
    fn eq(&self, other: &Self) -> bool {
        match (*self, *other) {
            (Self::Absent, Self::Absent) => true,
            (Self::Sender(a), Self::Sender(b)) => a == b,
            (
                Self::Both {
                    sender: a_sender,
                    receiver: a_receiver,
                },
                Self::Both {
                    sender: b_sender,
                    receiver: b_receiver,
                },
            ) => a_sender == b_sender && a_receiver == b_receiver,
            (
                Self::Data {
                    sender: a_sender,
                    receiver: a_receiver,
                    data_level_length: a_length,
                    checksum: a_checksum,
                },
                Self::Data {
                    sender: b_sender,
                    receiver: b_receiver,
                    data_level_length: b_length,
                    checksum: b_checksum,
                },
            ) => {
                a_sender == b_sender
                    && a_receiver == b_receiver
                    && a_length == b_length
                    && same_u16(a_checksum, b_checksum)
            }
            _ => false,
        }
    }
}

/// MP_CAPABLE version, capability bits and keys. The extensibility bit B
/// is no field: an option with B set has no defined layout and is refused
/// (`Error::Extensibility`).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Capable {
    pub version: u8,
    pub checksum_required: bool,
    pub no_new_subflows: bool,
    pub algorithms: u8,
    pub keys: Keys,
}

/// The three MP_JOIN handshake forms.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Join {
    Syn {
        backup: bool,
        address_id: u8,
        token: u32,
        random: u32,
    },
    SynAck {
        backup: bool,
        address_id: u8,
        hmac: [u8; 8],
        random: u32,
    },
    Ack {
        hmac: [u8; 20],
    },
}

/// A sequence field's width is part of its wire representation.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Sequence {
    Short(u32),
    Long(u64),
}

impl Sequence {
    fn width(self) -> u8 {
        match self {
            Self::Short(_) => 4,
            Self::Long(_) => 8,
        }
    }

    fn push_byte(&mut self, byte: u8) {
        match self {
            Self::Short(value) => *value = (*value << 8) | u32::from(byte),
            Self::Long(value) => *value = (*value << 8) | u64::from(byte),
        }
    }
}

/// A DSS mapping. The checksum is present only when negotiated.
#[derive(Clone, Copy, Debug, Eq)]
pub struct Mapping {
    pub data_sequence_number: Sequence,
    pub subflow_sequence_number: u32,
    pub data_level_length: u16,
    pub checksum: Option<u16>,
}

/// Written out: the derived `PartialEq` compares the `Option` field with the
/// standard library's `Option::eq`, which Aeneas translates to an axiom.
impl PartialEq for Mapping {
    fn eq(&self, other: &Self) -> bool {
        self.data_sequence_number == other.data_sequence_number
            && self.subflow_sequence_number == other.subflow_sequence_number
            && self.data_level_length == other.data_level_length
            && same_u16(self.checksum, other.checksum)
    }
}

/// Data acknowledgment, mapping and DATA_FIN.
#[derive(Clone, Copy, Debug, Eq)]
pub struct Dss {
    pub data_ack: Option<Sequence>,
    pub mapping: Option<Mapping>,
    pub data_fin: bool,
}

/// Written out: the derived `PartialEq` compares the `Option` fields with the
/// standard library's `Option::eq`, which Aeneas translates to an axiom.
impl PartialEq for Dss {
    fn eq(&self, other: &Self) -> bool {
        let same_ack = match (self.data_ack, other.data_ack) {
            (Some(a), Some(b)) => a == b,
            (None, None) => true,
            _ => false,
        };
        let same_mapping = match (self.mapping, other.mapping) {
            (Some(a), Some(b)) => a == b,
            (None, None) => true,
            _ => false,
        };
        same_ack && same_mapping && self.data_fin == other.data_fin
    }
}

impl Capable {
    /// Whether a sender may write this MP_CAPABLE (RFC 8684 §3.1, RFC 6824
    /// §3.1): version 1, or version 0 with one key or both, and only bit H,
    /// the one algorithm either version defines. Version 0 has no "no new
    /// subflows" bit: there C is a crypto bit.
    const fn sendable(&self) -> bool {
        let v0 = self.version == 0;
        let v0_keys = matches!(self.keys, Keys::Sender(_) | Keys::Both { .. });
        (self.version <= VERSION)
            & (self.algorithms == algorithm::HMAC_SHA256)
            & !(v0 & self.no_new_subflows)
            & !(v0 & !v0_keys)
    }
}

impl Dss {
    fn valid_fin(&self) -> bool {
        if self.data_fin {
            match self.mapping {
                Some(mapping) => mapping.data_level_length != 0,
                None => false,
            }
        } else {
            true
        }
    }
}

/// Network order address octets, whose family is determined by Length.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Address {
    V4([u8; 4]),
    V6([u8; 16]),
}

/// An advertised address; no HMAC means an echo.
#[derive(Clone, Copy, Debug, Eq)]
pub struct AddAddr {
    pub address_id: u8,
    pub address: Address,
    pub port: Option<u16>,
    pub hmac: Option<[u8; 8]>,
}

/// Written out: the derived `PartialEq` compares the `Option` fields with the
/// standard library's `Option::eq`, which Aeneas translates to an axiom.
impl PartialEq for AddAddr {
    fn eq(&self, other: &Self) -> bool {
        let same_hmac = match (self.hmac, other.hmac) {
            (Some(a), Some(b)) => a == b,
            (None, None) => true,
            _ => false,
        };
        self.address_id == other.address_id
            && self.address == other.address
            && same_u16(self.port, other.port)
            && same_hmac
    }
}

/// One complete MPTCP option. REMOVE_ADDR spans count from Kind.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MptcpOption {
    Capable(Capable),
    Join(Join),
    Dss(Dss),
    AddAddr(AddAddr),
    RemoveAddr {
        address_ids: Span,
    },
    Prio {
        backup: bool,
    },
    Fail {
        data_sequence_number: u64,
    },
    FastClose {
        receiver_key: u64,
    },
    TcpRst {
        transient: bool,
        reason: u8,
    },
    /// MP_EXPERIMENTAL (subtype 0xf, RFC 8684 §7.2), reserved for private
    /// use: the low nibble of the subtype octet and the octets after it,
    /// counted from Kind. No layout is defined.
    Experimental {
        low_nibble: u8,
        payload: Span,
    },
}

/// Reads an option into the forty octets a TCP option can have, without
/// holding its input, and decodes it once Length octets have arrived.
#[derive(Clone, Copy, Debug)]
pub struct Parser {
    at: u8,
    length: u8,
    bytes: [u8; MAX_LEN],
    done: bool,
    out: Option<Result<Fed<MptcpOption>, Error>>,
}

impl MptcpOption {
    /// A parser at Kind.
    pub const fn parser() -> Parser {
        Parser {
            at: 0,
            length: 0,
            bytes: [0; MAX_LEN],
            done: false,
            out: None,
        }
    }

    /// Writes a complete option. Spans refer to `bytes`.
    pub fn emitter(&self, bytes: &[u8]) -> Result<Encoder, Error> {
        let mut out = Encoder {
            bytes: [0; MAX_LEN],
            length: 0,
            at: 0,
        };
        out.put(&[KIND, 0])?;
        match *self {
            Self::Capable(c) => {
                if !c.sendable() {
                    return Err(Error::Value);
                }
                let flags = c.algorithms
                    | if c.checksum_required { CAPABLE_A } else { 0 }
                    | if c.no_new_subflows { CAPABLE_C } else { 0 };
                out.put(&[c.version, flags])?;
                match c.keys {
                    Keys::Absent => {}
                    Keys::Sender(sender) => out.put(&sender.to_be_bytes())?,
                    Keys::Both { sender, receiver } => {
                        out.put(&sender.to_be_bytes())?;
                        out.put(&receiver.to_be_bytes())?;
                    }
                    Keys::Data {
                        sender,
                        receiver,
                        data_level_length,
                        checksum,
                    } => {
                        out.put(&sender.to_be_bytes())?;
                        out.put(&receiver.to_be_bytes())?;
                        out.put(&data_level_length.to_be_bytes())?;
                        if let Some(sum) = checksum {
                            out.put(&sum.to_be_bytes())?;
                        }
                    }
                }
            }
            Self::Join(Join::Syn {
                backup,
                address_id,
                token,
                random,
            }) => {
                out.put(&[0x10 | u8::from(backup), address_id])?;
                out.put(&token.to_be_bytes())?;
                out.put(&random.to_be_bytes())?;
            }
            Self::Join(Join::SynAck {
                backup,
                address_id,
                hmac,
                random,
            }) => {
                out.put(&[0x10 | u8::from(backup), address_id])?;
                out.put(&hmac)?;
                out.put(&random.to_be_bytes())?;
            }
            Self::Join(Join::Ack { hmac }) => {
                out.put(&[0x10, 0])?;
                out.put(&hmac)?;
            }
            Self::Dss(d) => {
                if !d.valid_fin() {
                    return Err(Error::Value);
                }
                let mut flags = if d.data_fin { DSS_DATA_FIN } else { 0 };
                if let Some(ack) = d.data_ack {
                    flags |= DSS_ACK;
                    if ack.width() == 8 {
                        flags |= DSS_LONG_ACK;
                    }
                }
                if let Some(mapping) = d.mapping {
                    flags |= DSS_MAPPING;
                    if mapping.data_sequence_number.width() == 8 {
                        flags |= DSS_LONG_DSN;
                    }
                }
                out.put(&[0x20, flags])?;
                if let Some(ack) = d.data_ack {
                    out.sequence(ack)?;
                }
                if let Some(m) = d.mapping {
                    out.sequence(m.data_sequence_number)?;
                    out.put(&m.subflow_sequence_number.to_be_bytes())?;
                    out.put(&m.data_level_length.to_be_bytes())?;
                    if let Some(sum) = m.checksum {
                        out.put(&sum.to_be_bytes())?;
                    }
                }
            }
            Self::AddAddr(a) => {
                out.put(&[0x30 | u8::from(a.hmac.is_none()), a.address_id])?;
                match a.address {
                    Address::V4(v) => out.put(&v)?,
                    Address::V6(v) => out.put(&v)?,
                }
                if let Some(port) = a.port {
                    out.put(&port.to_be_bytes())?;
                }
                if let Some(hmac) = a.hmac {
                    out.put(&hmac)?;
                }
            }
            Self::RemoveAddr { address_ids } => {
                let ids = address_ids.of(bytes).ok_or(Error::Span)?;
                if ids.is_empty() || ids.len() > MAX_REMOVE_IDS {
                    return Err(Error::Length);
                }
                out.put(&[0x40])?;
                out.put(ids)?;
            }
            Self::Prio { backup } => out.put(&[0x50 | u8::from(backup)])?,
            Self::Fail {
                data_sequence_number,
            } => {
                out.put(&[0x60, 0])?;
                out.put(&data_sequence_number.to_be_bytes())?;
            }
            Self::FastClose { receiver_key } => {
                out.put(&[0x70, 0])?;
                out.put(&receiver_key.to_be_bytes())?;
            }
            Self::TcpRst { transient, reason } => out.put(&[0x80 | u8::from(transient), reason])?,
            Self::Experimental {
                low_nibble,
                payload,
            } => {
                let payload = payload.of(bytes).ok_or(Error::Span)?;
                if low_nibble > 15 {
                    return Err(Error::Value);
                }
                out.put(&[0xf0 | low_nibble])?;
                out.put(payload)?;
            }
        }
        out.finish()
    }
}

/// The octet of `bytes` at `at`; past the buffer, zero.
const fn octet(bytes: &[u8; MAX_LEN], at: usize) -> u8 {
    if at < MAX_LEN { bytes[at] } else { 0 }
}

/// The big-endian value of `width` octets of `bytes` from `start`, at most
/// eight; octets past the buffer read as zero.
fn be(bytes: &[u8; MAX_LEN], start: usize, width: usize) -> u64 {
    let mut value = 0u64;
    let mut i = 0;
    while i < width {
        value = (value << 8) | u64::from(octet(bytes, start.saturating_add(i)));
        i += 1;
    }
    value
}

/// `N` octets of `bytes` from `start`; octets past the buffer read as zero.
fn octets<const N: usize>(bytes: &[u8; MAX_LEN], start: usize) -> [u8; N] {
    let mut out = [0; N];
    let mut i = 0;
    while i < N {
        out[i] = octet(bytes, start.saturating_add(i));
        i += 1;
    }
    out
}

/// A 4- or 8-octet sequence number from `start` (RFC 8684 §3.3, flags "a"
/// and "m").
fn sequence(bytes: &[u8; MAX_LEN], start: usize, long: bool) -> Sequence {
    if long {
        Sequence::Long(be(bytes, start, 8))
    } else {
        Sequence::Short(be(bytes, start, 4) as u32)
    }
}

/// MP_CAPABLE, RFC 8684 §3.1 and RFC 6824 §3.1: the keys its Length
/// selects.
fn capable(bytes: &[u8; MAX_LEN], length: u8, version: u8, flags: u8) -> Result<Capable, Error> {
    // RFC 6824 §3.1: in v0, C through H are all crypto bits. RFC 8684 §3.1
    // takes C for "no new subflows" and leaves D to H.
    let v0 = version == 0;
    let algorithms = flags
        & if v0 {
            algorithm::ALL_V0
        } else {
            algorithm::ALL
        };
    if flags & CAPABLE_B != 0 {
        return Err(Error::Extensibility);
    }
    if algorithms == 0 {
        return Err(Error::Value);
    }
    if (version > VERSION) & (length != 4) {
        return Err(Error::Version);
    }
    let keys = match length {
        4 => Keys::Absent,
        12 => Keys::Sender(be(bytes, 4, 8)),
        20 => Keys::Both {
            sender: be(bytes, 4, 8),
            receiver: be(bytes, 12, 8),
        },
        22 | 24 => Keys::Data {
            sender: be(bytes, 4, 8),
            receiver: be(bytes, 12, 8),
            data_level_length: be(bytes, 20, 2) as u16,
            checksum: if length == 24 {
                Some(be(bytes, 22, 2) as u16)
            } else {
                None
            },
        },
        _ => return Err(Error::Length),
    };
    capable_keys(version, flags, algorithms, keys)
}

/// The rest of MP_CAPABLE once its keys are read: v0 has only the one-key
/// and two-key forms (RFC 6824 §3.1), and no "no new subflows" bit.
const fn capable_keys(
    version: u8,
    flags: u8,
    algorithms: u8,
    keys: Keys,
) -> Result<Capable, Error> {
    let v0_keys = matches!(keys, Keys::Sender(_) | Keys::Both { .. });
    if (version == 0) & !v0_keys {
        return Err(Error::Length);
    }
    Ok(Capable {
        version,
        checksum_required: flags & CAPABLE_A != 0,
        no_new_subflows: (version != 0) & (flags & CAPABLE_C != 0),
        algorithms,
        keys,
    })
}

/// MP_JOIN, RFC 8684 §3.2: the SYN, SYN/ACK or ACK form its Length selects.
fn join(bytes: &[u8; MAX_LEN], length: u8, backup: bool, address_id: u8) -> Result<Join, Error> {
    match length {
        12 => Ok(Join::Syn {
            backup,
            address_id,
            token: be(bytes, 4, 4) as u32,
            random: be(bytes, 8, 4) as u32,
        }),
        16 => Ok(Join::SynAck {
            backup,
            address_id,
            hmac: octets(bytes, 4),
            random: be(bytes, 12, 4) as u32,
        }),
        24 => Ok(Join::Ack {
            hmac: octets(bytes, 4),
        }),
        _ => Err(Error::Length),
    }
}

/// DSS, RFC 8684 §3.3 Figure 9: "a" and "m" count only with "A" and "M",
/// and the checksum is there when Length leaves room for it.
fn dss(bytes: &[u8; MAX_LEN], length: u8, flags: u8) -> Result<Dss, Error> {
    let has_ack = flags & DSS_ACK != 0;
    let long_ack = flags & DSS_LONG_ACK != 0;
    let ack_width: u8 = if has_ack {
        if long_ack { 8 } else { 4 }
    } else {
        0
    };
    let data_ack = if has_ack {
        Some(sequence(bytes, 4, long_ack))
    } else {
        None
    };
    // RFC 8684 §3.3: F without M is a valid option, and its Data ACK
    // stands. It carries no DATA_FIN, since a DATA_FIN needs a data
    // sequence number to sit at (§3.3.3); only the emitter refuses to write
    // one (`Dss::valid_fin`).
    let data_fin = flags & DSS_DATA_FIN != 0;
    let base = 4 + ack_width;
    if flags & DSS_MAPPING == 0 {
        if length != base {
            return Err(Error::Length);
        }
        return Ok(Dss {
            data_ack,
            mapping: None,
            data_fin,
        });
    }
    let long_dsn = flags & DSS_LONG_DSN != 0;
    let dsn_width: u8 = if long_dsn { 8 } else { 4 };
    let mapped = base + dsn_width + 6;
    if (length != mapped) & (length != mapped + 2) {
        return Err(Error::Length);
    }
    let at = usize::from(base);
    let dsn_end = at + usize::from(dsn_width);
    Ok(Dss {
        data_ack,
        mapping: Some(Mapping {
            data_sequence_number: sequence(bytes, at, long_dsn),
            subflow_sequence_number: be(bytes, dsn_end, 4) as u32,
            data_level_length: be(bytes, dsn_end + 4, 2) as u16,
            checksum: if length == mapped {
                None
            } else {
                Some(be(bytes, dsn_end + 6, 2) as u16)
            },
        }),
        data_fin,
    })
}

/// ADD_ADDR, RFC 8684 §3.4.1 Figure 12: Length tells the address family
/// and the port; the truncated HMAC is there unless E marks an echo.
fn add_addr(
    bytes: &[u8; MAX_LEN],
    length: u8,
    echo: bool,
    address_id: u8,
) -> Result<AddAddr, Error> {
    let hmac_width = if echo { 0 } else { 8 };
    let Some(address_port) = length.checked_sub(4 + hmac_width) else {
        return Err(Error::Length);
    };
    let v6 = address_port >= 16;
    let address_width = if v6 { 16 } else { 4 };
    if (address_port != address_width) & (address_port != address_width + 2) {
        return Err(Error::Length);
    }
    let address = if v6 {
        Address::V6(octets(bytes, 4))
    } else {
        Address::V4(octets(bytes, 4))
    };
    let port_at = 4 + usize::from(address_width);
    let port = if address_port == address_width {
        None
    } else {
        Some(be(bytes, port_at, 2) as u16)
    };
    let hmac = if echo {
        None
    } else {
        Some(octets(bytes, 4 + usize::from(address_port)))
    };
    Ok(AddAddr {
        address_id,
        address,
        port,
        hmac,
    })
}

/// The option of `length` octets in `bytes`, Kind and Length checked.
fn decode(bytes: &[u8; MAX_LEN], length: u8) -> Result<MptcpOption, Error> {
    let prefix = bytes[2];
    // Length 3 has no fourth octet: the buffer holds 0 there.
    let flags = bytes[3];
    let low = prefix & LOW_FLAG != 0;
    match prefix >> 4 {
        subtype::MP_CAPABLE => match capable(bytes, length, prefix & 15, flags) {
            Ok(c) => Ok(MptcpOption::Capable(c)),
            Err(e) => Err(e),
        },
        subtype::MP_JOIN => match join(bytes, length, low, flags) {
            Ok(j) => Ok(MptcpOption::Join(j)),
            Err(e) => Err(e),
        },
        subtype::DSS => match dss(bytes, length, flags) {
            Ok(d) => Ok(MptcpOption::Dss(d)),
            Err(e) => Err(e),
        },
        subtype::ADD_ADDR => match add_addr(bytes, length, low, flags) {
            Ok(a) => Ok(MptcpOption::AddAddr(a)),
            Err(e) => Err(e),
        },
        subtype::REMOVE_ADDR => {
            if length < 4 {
                return Err(Error::Length);
            }
            Ok(MptcpOption::RemoveAddr {
                address_ids: Span {
                    start: 3,
                    end: usize::from(length),
                },
            })
        }
        subtype::MP_PRIO => {
            if length != 3 {
                return Err(Error::Length);
            }
            Ok(MptcpOption::Prio { backup: low })
        }
        subtype::MP_FAIL => {
            if length != 12 {
                return Err(Error::Length);
            }
            Ok(MptcpOption::Fail {
                data_sequence_number: be(bytes, 4, 8),
            })
        }
        subtype::MP_FASTCLOSE => {
            if length != 12 {
                return Err(Error::Length);
            }
            Ok(MptcpOption::FastClose {
                receiver_key: be(bytes, 4, 8),
            })
        }
        subtype::MP_TCPRST => {
            if length != 4 {
                return Err(Error::Length);
            }
            Ok(MptcpOption::TcpRst {
                transient: low,
                reason: flags,
            })
        }
        subtype::MP_EXPERIMENTAL => Ok(MptcpOption::Experimental {
            low_nibble: prefix & 15,
            payload: Span {
                start: 3,
                end: usize::from(length),
            },
        }),
        _ => Err(Error::Subtype),
    }
}

impl Parser {
    fn advance_byte(&mut self, byte: u8) -> Result<(), Error> {
        if self.at == 0 {
            if byte != KIND {
                return Err(Error::Kind);
            }
        } else if self.at == 1 {
            if (byte < 3) | (byte > MAX_LEN as u8) {
                return Err(Error::Length);
            }
            self.length = byte;
        }
        self.store(byte)
    }

    fn store(&mut self, byte: u8) -> Result<(), Error> {
        let Some(slot) = self.bytes.get_mut(usize::from(self.at)) else {
            return Err(Error::Length);
        };
        *slot = byte;
        self.at += 1;
        if self.at == self.length {
            self.out = Some(match decode(&self.bytes, self.length) {
                Ok(value) => Ok(Fed::Last(value)),
                Err(error) => Err(error),
            });
            self.done = true;
        }
        Ok(())
    }
}
impl Bytewise for Parser {
    fn full(&self) -> bool {
        self.done || self.out.is_some()
    }

    fn byte(&mut self, byte: u8) {
        if self.full() {
            return;
        }
        if let Err(error) = self.advance_byte(byte) {
            self.out = Some(Err(error));
            self.done = true;
        }
    }
}
impl SM<u8> for Parser {
    fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        fictionet_codec::parse::pull(self, now, inputs)
    }
}
impl Source<Result<Fed<MptcpOption>, Error>> for Parser {
    fn next(&mut self) -> Option<Result<Fed<MptcpOption>, Error>> {
        self.out.take()
    }
}
impl Parse for Parser {
    type Out = MptcpOption;
    type Error = Error;
    fn end(&mut self) -> Result<(), Error> {
        if self.done || self.at == 0 {
            Ok(())
        } else {
            Err(Error::Cut)
        }
    }
    fn reset(&mut self) {
        *self = MptcpOption::parser();
    }
    fn show<V: View>(&self, found: &MptcpOption, place: Place<'_>, view: &mut V) {
        match found {
            MptcpOption::Capable(capable) => {
                view.open(Name::Is("capable"), place.at);
                view.field(
                    Name::Is("version"),
                    place.at,
                    ViewValue::Number(u128::from(capable.version)),
                );
                view.field(
                    Name::Is("algorithms"),
                    place.at,
                    ViewValue::Number(u128::from(capable.algorithms)),
                );
                view.field(
                    Name::Is("checksum_required"),
                    place.at,
                    ViewValue::Flag(capable.checksum_required),
                );
                view.field(
                    Name::Is("no_new_subflows"),
                    place.at,
                    ViewValue::Flag(capable.no_new_subflows),
                );
                match capable.keys {
                    Keys::Absent => {
                        view.field(Name::Is("keys"), place.at, ViewValue::Word("absent"));
                    }
                    Keys::Sender(sender) => {
                        view.field(
                            Name::Is("sender"),
                            place.at,
                            ViewValue::Number(u128::from(sender)),
                        );
                    }
                    Keys::Both { sender, receiver } => {
                        view.field(
                            Name::Is("sender"),
                            place.at,
                            ViewValue::Number(u128::from(sender)),
                        );
                        view.field(
                            Name::Is("receiver"),
                            place.at,
                            ViewValue::Number(u128::from(receiver)),
                        );
                    }
                    Keys::Data {
                        sender,
                        receiver,
                        data_level_length,
                        checksum,
                    } => {
                        view.field(
                            Name::Is("sender"),
                            place.at,
                            ViewValue::Number(u128::from(sender)),
                        );
                        view.field(
                            Name::Is("receiver"),
                            place.at,
                            ViewValue::Number(u128::from(receiver)),
                        );
                        view.field(
                            Name::Is("data_level_length"),
                            place.at,
                            ViewValue::Number(u128::from(data_level_length)),
                        );
                        if let Some(checksum) = checksum {
                            view.field(
                                Name::Is("checksum"),
                                place.at,
                                ViewValue::Number(u128::from(checksum)),
                            );
                        }
                    }
                }
                view.close();
            }
            MptcpOption::Join(join) => match join {
                Join::Syn {
                    backup,
                    address_id,
                    token,
                    random,
                } => {
                    view.open(Name::Is("syn"), place.at);
                    view.field(Name::Is("backup"), place.at, ViewValue::Flag(*backup));
                    view.field(
                        Name::Is("address_id"),
                        place.at,
                        ViewValue::Number(u128::from(*address_id)),
                    );
                    view.field(
                        Name::Is("token"),
                        place.at,
                        ViewValue::Number(u128::from(*token)),
                    );
                    view.field(
                        Name::Is("random"),
                        place.at,
                        ViewValue::Number(u128::from(*random)),
                    );
                    view.close();
                }
                Join::SynAck {
                    backup,
                    address_id,
                    hmac,
                    random,
                } => {
                    view.open(Name::Is("syn_ack"), place.at);
                    view.field(Name::Is("backup"), place.at, ViewValue::Flag(*backup));
                    view.field(
                        Name::Is("address_id"),
                        place.at,
                        ViewValue::Number(u128::from(*address_id)),
                    );
                    view.field(
                        Name::Is("random"),
                        place.at,
                        ViewValue::Number(u128::from(*random)),
                    );
                    view.field(Name::Is("hmac"), place.at, ViewValue::Bytes(hmac));
                    view.close();
                }
                Join::Ack { hmac } => {
                    view.field(Name::Is("hmac"), place.at, ViewValue::Bytes(hmac));
                }
            },
            MptcpOption::Dss(dss) => {
                view.open(Name::Is("dss"), place.at);
                view.field(
                    Name::Is("data_fin"),
                    place.at,
                    ViewValue::Flag(dss.data_fin),
                );
                if let Some(ack) = dss.data_ack {
                    match ack {
                        Sequence::Short(value) => {
                            view.field(
                                Name::Is("data_ack"),
                                place.at,
                                ViewValue::Number(u128::from(value)),
                            );
                        }
                        Sequence::Long(value) => {
                            view.field(
                                Name::Is("data_ack"),
                                place.at,
                                ViewValue::Number(u128::from(value)),
                            );
                        }
                    }
                }
                if let Some(mapping) = dss.mapping {
                    match mapping.data_sequence_number {
                        Sequence::Short(value) => {
                            view.field(
                                Name::Is("data_sequence_number"),
                                place.at,
                                ViewValue::Number(u128::from(value)),
                            );
                        }
                        Sequence::Long(value) => {
                            view.field(
                                Name::Is("data_sequence_number"),
                                place.at,
                                ViewValue::Number(u128::from(value)),
                            );
                        }
                    }
                    view.field(
                        Name::Is("subflow_sequence_number"),
                        place.at,
                        ViewValue::Number(u128::from(mapping.subflow_sequence_number)),
                    );
                    view.field(
                        Name::Is("data_level_length"),
                        place.at,
                        ViewValue::Number(u128::from(mapping.data_level_length)),
                    );
                    if let Some(checksum) = mapping.checksum {
                        view.field(
                            Name::Is("checksum"),
                            place.at,
                            ViewValue::Number(u128::from(checksum)),
                        );
                    }
                }
                view.close();
            }
            MptcpOption::AddAddr(address) => {
                view.open(Name::Is("add_addr"), place.at);
                view.field(
                    Name::Is("address_id"),
                    place.at,
                    ViewValue::Number(u128::from(address.address_id)),
                );
                match &address.address {
                    Address::V4(bytes) => {
                        view.field(Name::Is("ipv4"), place.at, ViewValue::Bytes(bytes));
                    }
                    Address::V6(bytes) => {
                        view.field(Name::Is("ipv6"), place.at, ViewValue::Bytes(bytes));
                    }
                }
                if let Some(port) = address.port {
                    view.field(
                        Name::Is("port"),
                        place.at,
                        ViewValue::Number(u128::from(port)),
                    );
                }
                if let Some(hmac) = &address.hmac {
                    view.field(Name::Is("hmac"), place.at, ViewValue::Bytes(hmac));
                }
                view.close();
            }
            MptcpOption::RemoveAddr { address_ids } => {
                let span = place.span(*address_ids);
                view.field(Name::Is("address_ids"), span, place.bytes(span));
            }
            MptcpOption::Prio { backup } => {
                view.field(Name::Is("backup"), place.at, ViewValue::Flag(*backup));
            }
            MptcpOption::Fail {
                data_sequence_number,
            } => {
                view.field(
                    Name::Is("data_sequence_number"),
                    place.at,
                    ViewValue::Number(u128::from(*data_sequence_number)),
                );
            }
            MptcpOption::FastClose { receiver_key } => {
                view.field(
                    Name::Is("receiver_key"),
                    place.at,
                    ViewValue::Number(u128::from(*receiver_key)),
                );
            }
            MptcpOption::TcpRst { transient, reason } => {
                view.field(Name::Is("transient"), place.at, ViewValue::Flag(*transient));
                view.field(
                    Name::Is("reason"),
                    place.at,
                    ViewValue::Number(u128::from(*reason)),
                );
            }
            MptcpOption::Experimental {
                low_nibble,
                payload,
            } => {
                view.field(
                    Name::Is("low_nibble"),
                    place.at,
                    ViewValue::Number(u128::from(*low_nibble)),
                );
                let span = place.span(*payload);
                view.field(Name::Is("payload"), span, place.bytes(span));
            }
        }
    }
}

/// Emits an option with at most forty bytes of fixed scratch.
#[derive(Clone, Debug)]
pub struct Encoder {
    bytes: [u8; MAX_LEN],
    length: u8,
    at: u8,
}

impl Encoder {
    fn finish(mut self) -> Result<Self, Error> {
        let Some(length) = self.bytes.get_mut(1) else {
            return Err(Error::Length);
        };
        *length = self.length;
        Ok(self)
    }

    fn put(&mut self, bytes: &[u8]) -> Result<(), Error> {
        let start = usize::from(self.length);
        let end = start.checked_add(bytes.len()).ok_or(Error::Length)?;
        let Some(target) = self.bytes.get_mut(start..end) else {
            return Err(Error::Length);
        };
        target.copy_from_slice(bytes);
        // The successful range check bounds end by the 40-byte array.
        self.length = end as u8;
        Ok(())
    }

    fn sequence(&mut self, sequence: Sequence) -> Result<(), Error> {
        match sequence {
            Sequence::Short(v) => self.put(&v.to_be_bytes()),
            Sequence::Long(v) => self.put(&v.to_be_bytes()),
        }
    }
}

impl Emit for Encoder {
    fn emit(&mut self, out: &mut [u8]) -> (usize, bool) {
        let remaining = self
            .bytes
            .get(usize::from(self.at)..usize::from(self.length));
        let Some(remaining) = remaining else {
            return (0, true);
        };
        let count = remaining.len().min(out.len());
        let mut copied = 0;
        while copied < count {
            if let (Some(to), Some(from)) = (out.get_mut(copied), remaining.get(copied)) {
                *to = *from;
            }
            copied += 1;
        }
        self.at = self.at.saturating_add(count as u8);
        (count, self.at == self.length)
    }
}

impl SM<u8> for Sequence {
    fn step<I: Source<u8>>(&mut self, now: Time, inputs: &mut I) -> Option<Time> {
        let mut did = false;
        while let Some(byte) = inputs.next() {
            self.push_byte(byte);
            did = true;
        }
        if did { Some(now) } else { None }
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::drive::{emit_in, same_however_cut};
    use fictionet_core::Piece;
    use std::vec::Vec;
    fn samples() -> Vec<(MptcpOption, Vec<u8>)> {
        let mut values = Vec::new();
        for n in [0, 0x1234_5678_9abc_def0, u64::MAX] {
            for keys in [
                Keys::Absent,
                Keys::Sender(n),
                Keys::Both {
                    sender: n,
                    receiver: !n,
                },
                Keys::Data {
                    sender: n,
                    receiver: !n,
                    data_level_length: n as u16,
                    checksum: None,
                },
                Keys::Data {
                    sender: n,
                    receiver: !n,
                    data_level_length: n as u16,
                    checksum: Some(n as u16),
                },
            ] {
                values.push((
                    MptcpOption::Capable(Capable {
                        version: VERSION,
                        checksum_required: n != 0,
                        no_new_subflows: n == 0,
                        algorithms: algorithm::HMAC_SHA256,
                        keys,
                    }),
                    vec![],
                ));
            }
            for backup in [false, true] {
                values.push((
                    MptcpOption::Join(Join::Syn {
                        backup,
                        address_id: n as u8,
                        token: n as u32,
                        random: !n as u32,
                    }),
                    vec![],
                ));
                values.push((
                    MptcpOption::Join(Join::SynAck {
                        backup,
                        address_id: n as u8,
                        hmac: n.to_be_bytes(),
                        random: !n as u32,
                    }),
                    vec![],
                ));
                values.push((MptcpOption::Prio { backup }, vec![]));
                values.push((
                    MptcpOption::TcpRst {
                        transient: backup,
                        reason: n as u8,
                    },
                    vec![],
                ));
            }
            values.push((
                MptcpOption::Join(Join::Ack {
                    hmac: core::array::from_fn(|i| (n >> (i % 8)) as u8),
                }),
                vec![],
            ));
            values.push((
                MptcpOption::Fail {
                    data_sequence_number: n,
                },
                vec![],
            ));
            values.push((MptcpOption::FastClose { receiver_key: n }, vec![]));
            for address in [
                Address::V4((n as u32).to_be_bytes()),
                Address::V6(u128::from(n).to_be_bytes()),
            ] {
                for port in [None, Some(0), Some(u16::MAX)] {
                    for hmac in [None, Some(n.to_be_bytes())] {
                        values.push((
                            MptcpOption::AddAddr(AddAddr {
                                address_id: n as u8,
                                address,
                                port,
                                hmac,
                            }),
                            vec![],
                        ));
                    }
                }
            }
            for ack in [
                None,
                Some(Sequence::Short(n as u32)),
                Some(Sequence::Long(n)),
            ] {
                values.push((
                    MptcpOption::Dss(Dss {
                        data_ack: ack,
                        mapping: None,
                        data_fin: false,
                    }),
                    vec![],
                ));
                for dsn in [Sequence::Short(n as u32), Sequence::Long(n)] {
                    for checksum in [None, Some(n as u16)] {
                        for data_fin in [false, true] {
                            values.push((
                                MptcpOption::Dss(Dss {
                                    data_ack: ack,
                                    data_fin,
                                    mapping: Some(Mapping {
                                        data_sequence_number: dsn,
                                        subflow_sequence_number: !n as u32,
                                        data_level_length: if data_fin {
                                            (n as u16).max(1)
                                        } else {
                                            n as u16
                                        },
                                        checksum,
                                    }),
                                }),
                                vec![],
                            ));
                        }
                    }
                }
            }
        }
        for count in [1, 2, MAX_REMOVE_IDS] {
            let mut source = vec![0; 3];
            source.extend((0..count).map(|i| i as u8));
            values.push((
                MptcpOption::RemoveAddr {
                    address_ids: Span {
                        start: 3,
                        end: source.len(),
                    },
                },
                source,
            ));
        }
        for (low_nibble, count) in [(0, 0), (9, 1), (15, MAX_LEN - 3)] {
            let mut source = vec![0; 3];
            source.extend((0..count).map(|i| i as u8));
            values.push((
                MptcpOption::Experimental {
                    low_nibble,
                    payload: Span {
                        start: 3,
                        end: source.len(),
                    },
                },
                source,
            ));
        }
        for keys in [
            Keys::Sender(7),
            Keys::Both {
                sender: 7,
                receiver: 8,
            },
        ] {
            values.push((
                MptcpOption::Capable(Capable {
                    version: 0,
                    checksum_required: true,
                    no_new_subflows: false,
                    algorithms: algorithm::HMAC_SHA256,
                    keys,
                }),
                vec![],
            ));
        }
        values
    }

    /// The written-out `PartialEq`s (`Keys`, `Mapping`, `Dss`, `AddAddr`)
    /// agree with field-by-field equality, read from the derived `Debug`,
    /// which prints every field.
    #[test]
    fn written_out_equality_compares_every_field() {
        let options: Vec<MptcpOption> = samples().into_iter().map(|(value, _)| value).collect();
        let mut equal_pairs = 0usize;
        for a in &options {
            for b in &options {
                let same = std::format!("{a:?}") == std::format!("{b:?}");
                assert_eq!(a == b, same, "{a:?} against {b:?}");
                equal_pairs += usize::from(same);
            }
        }
        assert!(equal_pairs < options.len() * options.len());
    }

    #[test]
    fn subtypes_preserve_fields_at_every_cut_and_stop_at_the_next_option() -> Result<(), Error> {
        for (value, backing) in samples() {
            let bytes = emit_in(value.emitter(&backing)?, 1);
            let mut tree = crate::drive::Tree::default();
            assert!(
                fictionet_codec::view::read(&mut MptcpOption::parser(), &bytes, 0, &mut tree)?
                    == bytes.len()
            );
            tree.closed();
            assert!(
                same_however_cut(MptcpOption::parser, &bytes)?
                    .into_iter()
                    .all(|fed| fed.found() == value)
            );
            for cut in 1..bytes.len() {
                let mut parser = MptcpOption::parser();
                parser.step(
                    Time(0),
                    &mut Piece::new(bytes.get(..cut).ok_or(Error::Length)?),
                );
                assert!(parser.end().is_err());
            }
            let mut repeated = bytes.clone();
            repeated.extend(&bytes);
            let mut piece = Piece::new(repeated);
            let mut parser = MptcpOption::parser();
            parser.step(Time(0), &mut piece);
            assert!(piece.len() == bytes.len());
            let before = piece.start();
            assert!(parser.step(Time(0), &mut piece).is_none());
            assert!(piece.start() == before);
            assert!(parser.next().is_some());
            parser.reset();
            parser.step(Time(0), &mut piece);
            assert!(piece.is_empty());
            assert!(parser.next().is_some());
        }
        Ok(())
    }

    #[test]
    fn option_kind_lengths_and_unknown_subtypes_are_rejected() -> Result<(), Error> {
        for (value, backing) in samples() {
            let bytes = emit_in(value.emitter(&backing)?, 7);
            let mut bad = bytes.clone();
            *bad.first_mut().ok_or(Error::Length)? ^= 1;
            assert!(same_however_cut(MptcpOption::parser, &bad).is_err());
            for length in [0, 1, 2, 41, 255] {
                *bad.first_mut().ok_or(Error::Length)? = KIND;
                *bad.get_mut(1).ok_or(Error::Length)? = length;
                assert!(same_however_cut(MptcpOption::parser, &bad).is_err());
            }
        }
        // RFC 8684 §7.2: 0x9 to 0xe are unassigned.
        for subtype in 9..=14 {
            assert!(same_however_cut(MptcpOption::parser, &[KIND, 4, subtype << 4, 0]).is_err());
        }
        // RFC 8684 §3.1: only a SYN, Length 4, proposes a version above 1.
        for length in [12u8, 20, 22, 24] {
            let mut bytes = vec![0; usize::from(length)];
            bytes[0] = KIND;
            bytes[1] = length;
            bytes[2] = 2;
            bytes[3] = 1;
            assert!(matches!(
                same_however_cut(MptcpOption::parser, &bytes),
                Err(Error::Version)
            ));
        }
        assert!(same_however_cut(MptcpOption::parser, &[KIND, 4, 2, 1]).is_ok());
        Ok(())
    }

    #[test]
    fn reserved_bits_are_ignored_and_capable_extensibility_is_refused() -> Result<(), Error> {
        for (value, backing) in samples() {
            let mask = match value {
                MptcpOption::Capable(_) | MptcpOption::Experimental { .. } => 0,
                MptcpOption::Join(_)
                | MptcpOption::Prio { .. }
                | MptcpOption::TcpRst { .. }
                | MptcpOption::AddAddr(_) => 14,
                _ => 15,
            };
            let mut bytes = emit_in(value.emitter(&backing)?, 1);
            *bytes.get_mut(2).ok_or(Error::Length)? |= mask;
            assert!(
                same_however_cut(MptcpOption::parser, &bytes)?
                    .into_iter()
                    .all(|fed| fed.found() == value)
            );
        }
        // RFC 8684 §3.1 and RFC 6824 §3.1: B = 1 has no defined layout.
        for (version, keys) in [(1, Keys::Absent), (0, Keys::Sender(7))] {
            let capable = MptcpOption::Capable(Capable {
                version,
                checksum_required: false,
                no_new_subflows: false,
                algorithms: 1,
                keys,
            });
            let mut bytes = emit_in(capable.emitter(&[])?, 1);
            *bytes.get_mut(3).ok_or(Error::Length)? |= CAPABLE_B;
            assert!(matches!(
                same_however_cut(MptcpOption::parser, &bytes),
                Err(Error::Extensibility)
            ));
        }
        Ok(())
    }

    #[test]
    fn capable_and_data_fin_constraints_are_enforced() {
        // RFC 8684 §3.1: a sender writes version 1 and bit H alone.
        for version in [0, 1, 2, 15, 16] {
            for algorithms in [0, 1, 3, 31, 32] {
                let value = MptcpOption::Capable(Capable {
                    version,
                    algorithms,
                    checksum_required: false,
                    no_new_subflows: false,
                    keys: Keys::Absent,
                });
                assert!(value.emitter(&[]).is_ok() == (version == 1 && algorithms == 1));
            }
        }
        // RFC 6824 §3.1: v0 has no "no new subflows" bit, and its SHA1-only
        // sender sets H alone.
        for algorithms in [0, 1, 32, 63, 64] {
            for no_new_subflows in [false, true] {
                let value = MptcpOption::Capable(Capable {
                    version: 0,
                    algorithms,
                    checksum_required: false,
                    no_new_subflows,
                    keys: Keys::Sender(7),
                });
                assert!(value.emitter(&[]).is_ok() == (algorithms == 1 && !no_new_subflows));
            }
        }
        // RFC 8684 §7.2: the low nibble fits the subtype octet, and the
        // payload the 40 octets of a TCP option.
        let source = [0u8; 41];
        for (low_nibble, end, ok) in [(15, 40, true), (16, 3, false), (0, 41, false)] {
            let value = MptcpOption::Experimental {
                low_nibble,
                payload: Span { start: 3, end },
            };
            assert!(value.emitter(&source).is_ok() == ok);
        }
        let value = MptcpOption::Dss(Dss {
            data_ack: None,
            mapping: None,
            data_fin: true,
        });
        assert!(value.emitter(&[]).is_err());
        let infinite = Mapping {
            data_sequence_number: Sequence::Long(1),
            subflow_sequence_number: 1,
            data_level_length: 0,
            checksum: None,
        };
        let value = MptcpOption::Dss(Dss {
            data_ack: None,
            mapping: Some(infinite),
            data_fin: true,
        });
        assert!(matches!(value.emitter(&[]), Err(Error::Value)));
        // RFC 8684 §3.3: F with no mapping is read; the emitter never writes it.
        for fed in same_however_cut(MptcpOption::parser, &[KIND, 4, 0x20, DSS_DATA_FIN])
            .unwrap_or_default()
        {
            assert_eq!(
                fed.found(),
                MptcpOption::Dss(Dss {
                    data_ack: None,
                    mapping: None,
                    data_fin: true,
                })
            );
        }
        assert!(same_however_cut(MptcpOption::parser, &[KIND, 4, 0x20, DSS_DATA_FIN]).is_ok());
        for flags in [DSS_LONG_ACK, DSS_LONG_DSN, DSS_LONG_ACK | DSS_LONG_DSN] {
            assert!(same_however_cut(MptcpOption::parser, &[KIND, 4, 0x20, flags]).is_ok());
        }
    }
}
