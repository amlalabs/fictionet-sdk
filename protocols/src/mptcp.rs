//! Messages: MP_CAPABLE, MP_JOIN, DSS, ADD_ADDR, REMOVE_ADDR, MP_PRIO,
//! MP_FAIL, MP_FASTCLOSE and MP_TCPRST, after RFC 8684. MP_CAPABLE also
//! reads the key forms of RFC 6824.
//!
//! Each parser reads one complete TCP option, including Kind and Length.
//! Fields are assembled as bytes arrive; address identifiers are a codec
//! span into the original option, suitable for inspecting captured packets.
//! The emitter derives Length and flags from the fields and clears reserved
//! bits. Checksums and authentication fields are carried, not calculated:
//! verifying them needs the connection's keys, mapping and payload.

use fictionet_codec::view::{Name, Place, Value as ViewValue, View};

use fictionet_codec::parse::Span;
use fictionet_codec::{Emit, Fed, Parse};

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
    pub const ALL: u8 = 0x1f;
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
}

/// Key fields selected by MP_CAPABLE's length.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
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

/// MP_CAPABLE version, capability bits and keys.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Capable {
    pub version: u8,
    pub checksum_required: bool,
    pub extensibility: bool,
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

    fn push(&mut self, byte: u8) {
        match self {
            Self::Short(value) => *value = (*value << 8) | u32::from(byte),
            Self::Long(value) => *value = (*value << 8) | u64::from(byte),
        }
    }
}

/// A DSS mapping. The checksum is present only when negotiated.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Mapping {
    pub data_sequence_number: Sequence,
    pub subflow_sequence_number: u32,
    pub data_level_length: u16,
    pub checksum: Option<u16>,
}

/// Data acknowledgment, mapping and DATA_FIN.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Dss {
    pub data_ack: Option<Sequence>,
    pub mapping: Option<Mapping>,
    pub data_fin: bool,
}

/// Network order address octets, whose family is determined by Length.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Address {
    V4([u8; 4]),
    V6([u8; 16]),
}

/// An advertised address; no HMAC means an echo.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct AddAddr {
    pub address_id: u8,
    pub address: Address,
    pub port: Option<u16>,
    pub hmac: Option<[u8; 8]>,
}

/// One complete MPTCP option. REMOVE_ADDR spans count from Kind.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum MptcpOption {
    Capable(Capable),
    Join(Join),
    Dss(Dss),
    AddAddr(AddAddr),
    RemoveAddr { address_ids: Span },
    Prio { backup: bool },
    Fail { data_sequence_number: u64 },
    FastClose { receiver_key: u64 },
    TcpRst { transient: bool, reason: u8 },
}

/// Reads an option without holding its input or allocating scratch.
#[derive(Clone, Copy, Debug)]
pub struct Parser {
    at: u8,
    length: u8,
    prefix: u8,
    value: MptcpOption,
    done: bool,
}

impl MptcpOption {
    /// A parser at Kind.
    pub const fn parser() -> Parser {
        Parser {
            at: 0,
            length: 0,
            prefix: 0,
            value: Self::Prio { backup: false },
            done: false,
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
                if c.version > 15
                    || c.extensibility
                    || c.algorithms == 0
                    || c.algorithms > algorithm::ALL
                    || (c.version == 0 && !matches!(c.keys, Keys::Sender(_) | Keys::Both { .. }))
                {
                    return Err(Error::Value);
                }
                let flags = c.algorithms
                    | if c.checksum_required { CAPABLE_A } else { 0 }
                    | if c.extensibility { CAPABLE_B } else { 0 }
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
                if d.data_fin && d.mapping.is_none() {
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
        }
        *out.bytes.get_mut(1).ok_or(Error::Length)? = out.length;
        Ok(out)
    }
}

impl Parser {
    fn start(&mut self, flags: u8) -> Result<(), Error> {
        let low = self.prefix & LOW_FLAG != 0;
        let seq = |long| {
            if long {
                Sequence::Long(0)
            } else {
                Sequence::Short(0)
            }
        };
        self.value = match self.prefix >> 4 {
            subtype::MP_CAPABLE => {
                if flags & algorithm::ALL == 0 {
                    return Err(Error::Value);
                }
                let keys = match self.length {
                    4 => Keys::Absent,
                    12 => Keys::Sender(0),
                    20 => Keys::Both {
                        sender: 0,
                        receiver: 0,
                    },
                    22 | 24 => Keys::Data {
                        sender: 0,
                        receiver: 0,
                        data_level_length: 0,
                        checksum: if self.length == 24 { Some(0) } else { None },
                    },
                    _ => return Err(Error::Length),
                };
                let version = self.prefix & 15;
                if version == 0 && !matches!(keys, Keys::Sender(_) | Keys::Both { .. }) {
                    return Err(Error::Length);
                }
                MptcpOption::Capable(Capable {
                    version,
                    checksum_required: flags & CAPABLE_A != 0,
                    extensibility: flags & CAPABLE_B != 0,
                    no_new_subflows: flags & CAPABLE_C != 0,
                    algorithms: flags & algorithm::ALL,
                    keys,
                })
            }
            subtype::MP_JOIN => MptcpOption::Join(match self.length {
                12 => Join::Syn {
                    backup: low,
                    address_id: flags,
                    token: 0,
                    random: 0,
                },
                16 => Join::SynAck {
                    backup: low,
                    address_id: flags,
                    hmac: [0; 8],
                    random: 0,
                },
                24 => Join::Ack { hmac: [0; 20] },
                _ => return Err(Error::Length),
            }),
            subtype::DSS => {
                let data_ack = (flags & DSS_ACK != 0).then(|| seq(flags & DSS_LONG_ACK != 0));
                let ack_len = data_ack.map_or(0, Sequence::width);
                let has_mapping = flags & DSS_MAPPING != 0;
                let dsn = seq(flags & DSS_LONG_DSN != 0);
                let base = 4u8.saturating_add(ack_len);
                let mapped = base.saturating_add(dsn.width()).saturating_add(6);
                let checksum = match (has_mapping, self.length) {
                    (false, n) if n == base => None,
                    (true, n) if n == mapped => None,
                    (true, n) if n == mapped.saturating_add(2) => Some(0),
                    _ => return Err(Error::Length),
                };
                let data_fin = flags & DSS_DATA_FIN != 0;
                if data_fin && !has_mapping {
                    return Err(Error::Value);
                }
                MptcpOption::Dss(Dss {
                    data_ack,
                    data_fin,
                    mapping: has_mapping.then_some(Mapping {
                        data_sequence_number: dsn,
                        subflow_sequence_number: 0,
                        data_level_length: 0,
                        checksum,
                    }),
                })
            }
            subtype::ADD_ADDR => {
                let hmac = if low { None } else { Some([0; 8]) };
                let address_len = self
                    .length
                    .checked_sub(if low { 4 } else { 12 })
                    .ok_or(Error::Length)?;
                let (address, port) = match address_len {
                    4 => (Address::V4([0; 4]), None),
                    6 => (Address::V4([0; 4]), Some(0)),
                    16 => (Address::V6([0; 16]), None),
                    18 => (Address::V6([0; 16]), Some(0)),
                    _ => return Err(Error::Length),
                };
                MptcpOption::AddAddr(AddAddr {
                    address_id: flags,
                    address,
                    port,
                    hmac,
                })
            }
            subtype::REMOVE_ADDR => {
                if self.length < 4 {
                    return Err(Error::Length);
                }
                MptcpOption::RemoveAddr {
                    address_ids: Span {
                        start: 3,
                        end: usize::from(self.length),
                    },
                }
            }
            subtype::MP_PRIO => match self.length {
                3 => MptcpOption::Prio { backup: low },
                _ => return Err(Error::Length),
            },
            subtype::MP_FAIL => match self.length {
                12 => MptcpOption::Fail {
                    data_sequence_number: 0,
                },
                _ => return Err(Error::Length),
            },
            subtype::MP_FASTCLOSE => match self.length {
                12 => MptcpOption::FastClose { receiver_key: 0 },
                _ => return Err(Error::Length),
            },
            subtype::MP_TCPRST => match self.length {
                4 => MptcpOption::TcpRst {
                    transient: low,
                    reason: flags,
                },
                _ => return Err(Error::Length),
            },
            _ => return Err(Error::Subtype),
        };
        Ok(())
    }

    fn body(&mut self, byte: u8) -> Result<(), Error> {
        let pos = self.at.checked_sub(4).ok_or(Error::Length)?;
        match &mut self.value {
            MptcpOption::Capable(c) => match &mut c.keys {
                Keys::Absent => return Err(Error::Length),
                Keys::Sender(sender) => *sender = (*sender << 8) | u64::from(byte),
                Keys::Both { sender, receiver } => {
                    let field = if pos < 8 { sender } else { receiver };
                    *field = (*field << 8) | u64::from(byte);
                }
                Keys::Data {
                    sender,
                    receiver,
                    data_level_length,
                    checksum,
                } => match pos {
                    0..=7 => *sender = (*sender << 8) | u64::from(byte),
                    8..=15 => *receiver = (*receiver << 8) | u64::from(byte),
                    16..=17 => *data_level_length = (*data_level_length << 8) | u16::from(byte),
                    _ => {
                        let sum = checksum.as_mut().ok_or(Error::Length)?;
                        *sum = (*sum << 8) | u16::from(byte);
                    }
                },
            },
            MptcpOption::Join(Join::Syn { token, random, .. }) => {
                let field = if pos < 4 { token } else { random };
                *field = (*field << 8) | u32::from(byte);
            }
            MptcpOption::Join(Join::SynAck { hmac, random, .. }) => {
                if pos < 8 {
                    *hmac.get_mut(usize::from(pos)).ok_or(Error::Length)? = byte;
                } else {
                    *random = (*random << 8) | u32::from(byte);
                }
            }
            MptcpOption::Join(Join::Ack { hmac }) => {
                *hmac.get_mut(usize::from(pos)).ok_or(Error::Length)? = byte;
            }
            MptcpOption::Dss(d) => {
                let ack_len = d.data_ack.map_or(0, Sequence::width);
                if pos < ack_len {
                    d.data_ack.as_mut().ok_or(Error::Length)?.push(byte);
                } else {
                    let m = d.mapping.as_mut().ok_or(Error::Length)?;
                    let pos = pos.saturating_sub(ack_len);
                    let width = m.data_sequence_number.width();
                    if pos < width {
                        m.data_sequence_number.push(byte);
                    } else if pos < width.saturating_add(4) {
                        m.subflow_sequence_number =
                            (m.subflow_sequence_number << 8) | u32::from(byte);
                    } else if pos < width.saturating_add(6) {
                        m.data_level_length = (m.data_level_length << 8) | u16::from(byte);
                    } else {
                        let sum = m.checksum.as_mut().ok_or(Error::Length)?;
                        *sum = (*sum << 8) | u16::from(byte);
                    }
                }
            }
            MptcpOption::AddAddr(a) => {
                let octets: &mut [u8] = match &mut a.address {
                    Address::V4(v) => v,
                    Address::V6(v) => v,
                };
                let pos = usize::from(pos);
                if let Some(slot) = octets.get_mut(pos) {
                    *slot = byte;
                } else {
                    let pos = pos.saturating_sub(octets.len());
                    if a.port.is_some() && pos < 2 {
                        let port = a.port.as_mut().ok_or(Error::Length)?;
                        *port = (*port << 8) | u16::from(byte);
                    } else {
                        let pos = pos.saturating_sub(if a.port.is_some() { 2 } else { 0 });
                        *a.hmac
                            .as_mut()
                            .and_then(|h| h.get_mut(pos))
                            .ok_or(Error::Length)? = byte;
                    }
                }
            }
            MptcpOption::Fail {
                data_sequence_number: value,
            }
            | MptcpOption::FastClose {
                receiver_key: value,
            } => {
                *value = (*value << 8) | u64::from(byte);
            }
            MptcpOption::RemoveAddr { .. } => {}
            _ => return Err(Error::Length),
        }
        Ok(())
    }
}

impl Parse for Parser {
    type Out<'a> = MptcpOption;
    type Error = Error;

    fn feed(&mut self, input: &[u8]) -> Result<(usize, Fed<MptcpOption>), Error> {
        if self.done {
            return Ok((0, Fed::Nothing));
        }
        for (used, byte) in input.iter().copied().enumerate() {
            match self.at {
                0 if byte != KIND => return Err(Error::Kind),
                0 => {}
                1 => {
                    if !(3..=40).contains(&byte) {
                        return Err(Error::Length);
                    }
                    self.length = byte;
                }
                2 => {
                    self.prefix = byte;
                    if self.length == 3 {
                        self.start(0)?;
                    }
                }
                3 => self.start(byte)?,
                _ => self.body(byte)?,
            }
            self.at = self.at.checked_add(1).ok_or(Error::Length)?;
            if self.at == self.length {
                self.done = true;
                return Ok((used.saturating_add(1), Fed::Last(self.value)));
            }
        }
        Ok((input.len(), Fed::Nothing))
    }

    fn end(&mut self) -> Result<Option<MptcpOption>, Error> {
        if self.done || self.at == 0 {
            Ok(None)
        } else {
            Err(Error::Cut)
        }
    }

    fn reset(&mut self) {
        *self = MptcpOption::parser();
    }

    fn show<V: View>(&self, found: &Self::Out<'_>, place: Place<'_>, view: &mut V) {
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
                    Name::Is("extensibility"),
                    place.at,
                    ViewValue::Flag(capable.extensibility),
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
    fn put(&mut self, bytes: &[u8]) -> Result<(), Error> {
        let start = usize::from(self.length);
        let end = start.checked_add(bytes.len()).ok_or(Error::Length)?;
        self.bytes
            .get_mut(start..end)
            .ok_or(Error::Length)?
            .copy_from_slice(bytes);
        self.length = u8::try_from(end).map_err(|_| Error::Length)?;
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
        for (to, from) in out.iter_mut().zip(remaining) {
            *to = *from;
        }
        self.at = self.at.saturating_add(count as u8);
        (count, self.at == self.length)
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::drive::{Token, emit_in, same_however_cut};
    use mptcp_rs::wire::mptcp as independent;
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
                        extensibility: false,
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
                                        data_level_length: n as u16,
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
        values
    }

    fn parsed(bytes: &[u8]) -> Result<MptcpOption, Error> {
        let mut p = MptcpOption::parser();
        let (used, fed) = p.feed(bytes)?;
        match fed {
            Fed::Last(value) if used == bytes.len() => Ok(value),
            _ => {
                p.end()?;
                Err(Error::Length)
            }
        }
    }

    #[test]
    fn mptcp_fields_round_trip_in_every_input_and_output_partition() {
        for (value, source) in samples() {
            let bytes = emit_in(value.emitter(&source).expect("valid fields"), 4096);
            for room in [1, 2, 7, 4096] {
                assert_eq!(
                    emit_in(value.emitter(&source).expect("valid fields"), room),
                    bytes
                );
            }
            assert_eq!(parsed(&bytes), Ok(value));
            same_however_cut(MptcpOption::parser, &bytes, |_, _, found, _, out| {
                out.push(Token::Mark(format!("{found:?}")));
            })
            .expect("all partitions parse");
        }
    }

    #[test]
    fn mptcp_length_counts_kind_length_and_all_fields() {
        for (value, source) in samples() {
            let bytes = emit_in(value.emitter(&source).expect("valid fields"), 7);
            assert_eq!(usize::from(bytes[1]), bytes.len());
            if let MptcpOption::RemoveAddr { address_ids } = parsed(&bytes).expect("an option") {
                assert_eq!(address_ids.len(), bytes.len() - 3);
                assert_eq!(
                    address_ids.of(&bytes),
                    match value {
                        MptcpOption::RemoveAddr { address_ids } => address_ids.of(&source),
                        _ => None,
                    }
                );
            }
        }
    }

    #[test]
    fn mptcp_truncated_options_never_complete_and_reset_restarts() {
        for (value, source) in samples() {
            let bytes = emit_in(value.emitter(&source).expect("valid fields"), 7);
            for cut in 1..bytes.len() {
                let mut p = MptcpOption::parser();
                assert!(matches!(p.feed(&bytes[..cut]), Ok((_, Fed::Nothing))));
                assert!(p.end().is_err());
                p.reset();
                assert_eq!(p.feed(&bytes).expect("reset parser").1, Fed::Last(value));
            }
        }
    }

    #[test]
    fn mptcp_completion_leaves_the_next_option_unconsumed() {
        for (value, source) in samples() {
            let bytes = emit_in(value.emitter(&source).expect("valid fields"), 7);
            let mut stream = bytes.clone();
            stream.extend_from_slice(&bytes);
            let mut p = MptcpOption::parser();
            let (used, found) = p.feed(&stream).expect("first option");
            assert_eq!(used, bytes.len());
            assert_eq!(found, Fed::Last(value));
            assert!(matches!(p.feed(&stream[used..]), Ok((0, Fed::Nothing))));
            assert!(p.end().expect("finished").is_none());
        }
    }

    #[test]
    fn mptcp_kind_and_option_space_are_checked() {
        for kind in 0..=u8::MAX {
            let result = parsed(&[kind, 3, 0x50]);
            assert_eq!(result.is_ok(), kind == KIND);
        }
        for length in 0..=u8::MAX {
            let mut p = MptcpOption::parser();
            assert_eq!(
                p.feed(&[KIND, length]).is_ok(),
                (3..=MAX_LEN as u8).contains(&length)
            );
        }
    }

    #[test]
    fn mptcp_capable_requires_an_algorithm_and_four_bit_version() {
        for version in 1..=15 {
            for algorithms in 0..=u8::MAX {
                let value = MptcpOption::Capable(Capable {
                    version,
                    algorithms,
                    checksum_required: false,
                    extensibility: false,
                    no_new_subflows: false,
                    keys: Keys::Absent,
                });
                assert_eq!(
                    value.emitter(&[]).is_ok(),
                    (1..=algorithm::ALL).contains(&algorithms)
                );
            }
        }
        for version in 16..=u8::MAX {
            let value = MptcpOption::Capable(Capable {
                version,
                algorithms: 1,
                checksum_required: false,
                extensibility: false,
                no_new_subflows: false,
                keys: Keys::Absent,
            });
            assert!(value.emitter(&[]).is_err());
        }
        for flags in [0, CAPABLE_A, CAPABLE_B, CAPABLE_C, CAPABLE_A | CAPABLE_C] {
            assert!(parsed(&[KIND, 4, VERSION, flags]).is_err());
        }
    }

    #[test]
    fn mptcp_capable_version_zero_has_only_sender_or_both_keys() {
        for (mut value, _) in samples() {
            if let MptcpOption::Capable(c) = &mut value {
                c.version = 0;
                let allowed = matches!(c.keys, Keys::Sender(_) | Keys::Both { .. });
                assert_eq!(value.emitter(&[]).is_ok(), allowed);
                if allowed {
                    let bytes = emit_in(value.emitter(&[]).expect("key form"), 7);
                    assert_eq!(parsed(&bytes), Ok(value));
                }
            }
        }
    }

    #[test]
    fn mptcp_capable_extensibility_is_visible_but_cannot_be_sent() {
        for flags in [
            CAPABLE_B | algorithm::HMAC_SHA256,
            CAPABLE_B | CAPABLE_A | algorithm::HMAC_SHA256,
        ] {
            let value = parsed(&[KIND, 4, VERSION, flags]).expect("inspect extension bit");
            assert!(matches!(
                value,
                MptcpOption::Capable(Capable {
                    extensibility: true,
                    ..
                })
            ));
            assert!(value.emitter(&[]).is_err());
        }
    }

    #[test]
    fn mptcp_reserved_bits_are_ignored_on_receive_and_cleared_on_send() {
        for (value, source) in samples() {
            let mut bytes = emit_in(value.emitter(&source).expect("valid fields"), 7);
            let subtype = bytes[2] >> 4;
            if subtype == subtype::MP_CAPABLE {
                continue;
            }
            let mask = match subtype {
                1 | 3 | 5 | 8 => 0x0e,
                _ => 0x0f,
            };
            assert_eq!(bytes[2] & mask, 0);
            bytes[2] |= mask;
            match value {
                MptcpOption::Dss(_) => {
                    assert_eq!(bytes[3] & 0xe0, 0);
                    bytes[3] |= 0xe0;
                }
                MptcpOption::Join(Join::Ack { .. })
                | MptcpOption::Fail { .. }
                | MptcpOption::FastClose { .. } => {
                    assert_eq!(bytes[3], 0);
                    bytes[3] = u8::MAX;
                }
                _ => {}
            }
            assert_eq!(parsed(&bytes), Ok(value));
        }
    }

    #[test]
    fn mptcp_dss_width_bits_are_ignored_without_their_presence_bits() {
        let value = MptcpOption::Dss(Dss {
            data_ack: None,
            mapping: None,
            data_fin: false,
        });
        let mut bytes = emit_in(value.emitter(&[]).expect("empty signal"), 7);
        bytes[3] |= DSS_LONG_ACK | DSS_LONG_DSN;
        assert_eq!(parsed(&bytes), Ok(value));
    }

    #[test]
    fn mptcp_data_fin_requires_a_mapping() {
        let value = MptcpOption::Dss(Dss {
            data_ack: None,
            mapping: None,
            data_fin: true,
        });
        assert!(value.emitter(&[]).is_err());
        assert!(parsed(&[KIND, 4, 0x20, DSS_DATA_FIN]).is_err());
    }

    #[test]
    fn mptcp_remove_addr_has_at_least_one_identifier_and_bounded_spans() {
        for span in [
            Span::EMPTY,
            Span { start: 3, end: 2 },
            Span {
                start: 0,
                end: MAX_REMOVE_IDS + 1,
            },
            Span {
                start: usize::MAX,
                end: usize::MAX,
            },
            Span {
                start: 0,
                end: usize::MAX,
            },
        ] {
            assert!(
                MptcpOption::RemoveAddr { address_ids: span }
                    .emitter(&[0; 40])
                    .is_err()
            );
        }
        assert!(parsed(&[KIND, 3, 0x40]).is_err());
    }

    #[test]
    fn mptcp_subtypes_without_a_layout_are_refused() {
        for subtype in 9..=15 {
            assert!(parsed(&[KIND, 4, subtype << 4, 0]).is_err());
        }
    }

    #[test]
    fn mptcp_each_subtype_accepts_only_its_defined_lengths() {
        for subtype in 0..=8 {
            for length in 3..=40 {
                let mut bytes = vec![0; length];
                bytes[0] = KIND;
                bytes[1] = length as u8;
                bytes[2] = (subtype << 4) | u8::from(subtype == 0 || subtype == 3);
                if length >= 4 && subtype == 0 {
                    bytes[3] = algorithm::HMAC_SHA256;
                }
                let allowed = match subtype {
                    0 => matches!(length, 4 | 12 | 20 | 22 | 24),
                    1 => matches!(length, 12 | 16 | 24),
                    2 => length == 4,
                    3 => matches!(length, 8 | 10 | 20 | 22),
                    4 => length >= 4,
                    5 => length == 3,
                    6 | 7 => length == 12,
                    8 => length == 4,
                    _ => false,
                };
                assert_eq!(
                    parsed(&bytes).is_ok(),
                    allowed,
                    "subtype {subtype}, length {length}"
                );
            }
        }
    }

    fn theirs(value: MptcpOption, source: &[u8]) -> independent::MptcpOption {
        use independent::{DataAck, Dsn, MpCapable, MpJoin, MptcpOption as Other};
        match value {
            MptcpOption::Capable(c) => {
                let (sender_key, receiver_key, data_len, checksum) = match c.keys {
                    Keys::Absent => (None, None, None, None),
                    Keys::Sender(s) => (Some(s), None, None, None),
                    Keys::Both { sender, receiver } => (Some(sender), Some(receiver), None, None),
                    Keys::Data {
                        sender,
                        receiver,
                        data_level_length,
                        checksum,
                    } => (
                        Some(sender),
                        Some(receiver),
                        Some(data_level_length),
                        checksum,
                    ),
                };
                Other::Capable(MpCapable {
                    version: c.version,
                    flags: c.algorithms
                        | if c.checksum_required { CAPABLE_A } else { 0 }
                        | if c.extensibility { CAPABLE_B } else { 0 }
                        | if c.no_new_subflows { CAPABLE_C } else { 0 },
                    sender_key,
                    receiver_key,
                    data_len,
                    checksum,
                })
            }
            MptcpOption::Join(j) => Other::Join(match j {
                Join::Syn {
                    backup,
                    address_id,
                    token,
                    random,
                } => MpJoin::Syn {
                    backup,
                    addr_id: address_id,
                    token,
                    nonce: random,
                },
                Join::SynAck {
                    backup,
                    address_id,
                    hmac,
                    random,
                } => MpJoin::SynAck {
                    backup,
                    addr_id: address_id,
                    hmac64: u64::from_be_bytes(hmac),
                    nonce: random,
                },
                Join::Ack { hmac } => MpJoin::Ack { hmac160: hmac },
            }),
            MptcpOption::Dss(d) => Other::Dss(independent::Dss {
                data_fin: d.data_fin,
                data_ack: d.data_ack.map(|s| match s {
                    Sequence::Short(v) => DataAck::Ack32(v),
                    Sequence::Long(v) => DataAck::Ack64(v),
                }),
                mapping: d.mapping.map(|m| independent::Mapping {
                    dsn: match m.data_sequence_number {
                        Sequence::Short(v) => Dsn::Dsn32(v),
                        Sequence::Long(v) => Dsn::Dsn64(v),
                    },
                    ssn: m.subflow_sequence_number,
                    data_len: m.data_level_length,
                    checksum: m.checksum,
                }),
            }),
            MptcpOption::AddAddr(a) => Other::AddAddr {
                echo: a.hmac.is_none(),
                id: a.address_id,
                addr: match a.address {
                    Address::V4(v) => core::net::IpAddr::V4(v.into()),
                    Address::V6(v) => core::net::IpAddr::V6(v.into()),
                },
                port: a.port,
                hmac: a.hmac.map(u64::from_be_bytes),
            },
            MptcpOption::RemoveAddr { address_ids } => Other::RemoveAddr {
                ids: independent::RemoveIds::new(address_ids.of(source).expect("identifiers"))
                    .expect("nonempty identifiers"),
            },
            MptcpOption::Prio { backup } => Other::Prio { backup },
            MptcpOption::FastClose { receiver_key } => Other::FastClose { receiver_key },
            MptcpOption::TcpRst { transient, reason } => Other::TcpRst { transient, reason },
            MptcpOption::Fail { .. } => Other::Unknown {
                subtype: subtype::MP_FAIL,
            },
        }
    }

    #[test]
    fn mptcp_agrees_with_an_independent_implementation() {
        for (value, source) in samples() {
            let bytes = emit_in(value.emitter(&source).expect("valid fields"), 7);
            let other = independent::parse(&bytes).expect("independent parser");
            assert_eq!(other, theirs(value, &source));
            if matches!(value, MptcpOption::Fail { .. }) {
                continue;
            }
            let mut encoded = [0; MAX_LEN];
            let length = independent::encode(&other, &mut encoded).expect("independent emitter");
            assert_eq!(parsed(&encoded[..length]), Ok(value));
        }
    }
}
