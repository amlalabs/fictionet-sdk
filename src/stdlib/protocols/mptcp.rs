//! The MPTCP data level, left as it was for the engine lanes: the state of
//! one connection's data sequence space over a single subflow, which holds
//! the received bytes of each mapping until they are in order. It is
//! written on the old memory types. The options it reads and writes are
//! `fictionet_protocols::mptcp`. Nothing builds this file.

use fictionet_buf::{Budget, Chunk};
use fictionet_protocols::mptcp::*;
use smoltcp::wire::TcpSeqNumber;

/// Width used for outgoing data acknowledgments.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub enum AckWidth {
    /// Use the full data sequence number.
    #[default]
    Full,
    /// Match the width of the latest peer mapping.
    MatchMapping,
}

/// The data level of a Multipath TCP connection with one subflow, at one
/// end, with no I/O (RFC 8684 section 3.3): the DSS each segment this end
/// sends carries, and whether the connection has fallen back to plain TCP
/// (section 3.7).
///
/// This end's bytes go in data sequence order as they go on the subflow:
/// its first byte is its IDSN + 1, and DATA_FIN comes with its FIN. Each
/// segment it sends maps its own bytes with a 64-bit data sequence number,
/// and acknowledges what the peer has sent so far. Data ACKs use 64 bits
/// by default; [`DataLevel::ack_width`] selects another policy.
///
/// The peer's data must come under a mapping: a DSS, or an MP_CAPABLE
/// with data, which maps the peer's first bytes from subflow sequence
/// number 1 (section 3.1). When data the peer sends is outside every
/// mapping it sent, or the peer sends an infinite mapping, the connection
/// falls back only if no data is buffered and no DATA_FIN has been accepted.
/// Otherwise it fails. Both terminal states release the MPTCP queues; a
/// failed connection retains only its error and frozen data acknowledgment.
///
/// The peer's DATA_FIN takes the last data sequence number of its mapping
/// (section 3.3.3), and the Data ACK covers it once every byte before it
/// has come. It may come on a segment with no data and no FIN, as permitted by section 3.3.3, and such a segment is
/// acknowledged at once. The peer's FIN closes only the subflow, and takes
/// no data sequence number.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct DataLevel {
    state: DataState,
    checksums: bool,
    ack_width: AckWidth,
}

impl fictionet_buf::Audit for DataLevel {
    fn audit(&self, held: &mut fictionet_buf::Held) {
        if let DataState::Receiving { receive, .. } = &self.state {
            for mapping in &receive.mappings {
                mapping.data.audit(held);
            }
            for (_, bytes) in &receive.stream.ready {
                bytes.audit(held);
            }
        }
    }
}

/// Only the receiving state owns queues and a sender. Failure retains its
/// error and frozen acknowledgment, with no ability to map or deliver data.
#[derive(Clone, Debug, PartialEq, Eq)]
enum DataState {
    Receiving { receive: Receiver, send: Sender },
    FallenBack,
    Failed { error: DataError, ack: Sequence },
}

/// Why the data level must close its subflow.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum DataError {
    /// The mapping does not match the negotiated checksum mode.
    ChecksumMode,
    /// A mapping checksum is invalid.
    Checksum,
    /// Conflicting mappings, ambiguous sequence order, or exhausted receive space.
    Mapping,
    /// A segment to send with more data, its DATA_FIN counted, than one
    /// mapping's 16-bit data-level length can cover.
    Length,
}

#[derive(Clone, Copy, Debug)]
enum Transition {
    /// The first byte of this call that belongs to plain TCP.
    Plain(usize),
    Failed(DataError),
}

impl From<DataError> for Transition {
    fn from(error: DataError) -> Self {
        Self::Failed(error)
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Sender {
    initial: DataSequence,
    state: SendState,
    iss: TcpSeqNumber,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum SendState {
    Open { next: DataSequence },
    Finished { fin: DataSequence },
}

impl SendState {
    fn next(self) -> DataSequence {
        match self {
            Self::Open { next } => next,
            Self::Finished { fin } => fin.advance(1),
        }
    }
}

impl Sender {
    fn mapping(
        &mut self,
        seq: TcpSeqNumber,
        payload: &[u8],
        fin: bool,
        checksums: bool,
    ) -> Result<Option<Mapping>, DataError> {
        let length = payload
            .len()
            .checked_add(usize::from(fin))
            .and_then(|n| u16::try_from(n).ok())
            .ok_or(DataError::Length)?;
        if length == 0 {
            return Ok(None);
        }
        let offset = seq.relative_to(self.iss);
        let low = self.initial.advance(u64::from(offset)).short();
        let start = self.state.next().expand(Sequence::Short(low));
        let range = DataRange {
            start,
            bytes: length - u16::from(fin),
            fin,
        };
        match self.state {
            SendState::Finished { fin } => range.within(fin)?,
            SendState::Open { next } => {
                if fin {
                    if !next.at_or_before(range.end()) {
                        return Err(DataError::Mapping);
                    }
                    self.state = SendState::Finished { fin: range.end() };
                } else if next.at_or_before(range.end()) {
                    self.state = SendState::Open { next: range.end() };
                }
            }
        }
        let subflow_sequence_number = if payload.is_empty() { 0 } else { offset };
        Ok(Some(Mapping {
            data_sequence_number: Sequence::Long(start),
            subflow_sequence_number,
            data_level_length: length,
            checksum: checksums
                .then(|| dss_checksum(start, subflow_sequence_number, length, payload)),
        }))
    }
}

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
struct DataRange {
    start: DataSequence,
    bytes: u16,
    fin: bool,
}

impl DataRange {
    fn end(self) -> DataSequence {
        self.start.advance(u64::from(self.bytes))
    }

    /// Both directions use this rule for a stream whose FIN is fixed.
    fn within(self, fin: DataSequence) -> Result<(), DataError> {
        let available = fin.offset_from(self.start).ok_or(DataError::Mapping)?;
        let bytes = i64::from(self.bytes);
        if bytes <= available && (!self.fin || bytes == available) {
            Ok(())
        } else {
            Err(DataError::Mapping)
        }
    }
}

/// Admission owns the fixed FIN and every data-level byte. Pending mappings
/// and completed mappings pass through the same boundary rule, since a FIN
/// can arrive between the announcement of a mapping and its completion.
#[derive(Clone, Debug, PartialEq, Eq)]
struct DataStream {
    next: DataSequence,
    fin: Option<DataSequence>,
    ready: Vec<(DataSequence, Chunk)>,
}

impl DataStream {
    fn admit(&mut self, range: DataRange, data: Option<Chunk>) -> Result<(), DataError> {
        let end = range.end();
        let skip = self
            .next
            .offset_from(range.start)
            .ok_or(DataError::Mapping)?;
        if let Some(fin) = self.fin {
            range.within(fin)?;
        }
        if range.fin
            && (!self.next.at_or_before(end)
                || self.ready.iter().any(|(start, bytes)| {
                    DataRange {
                        start: *start,
                        bytes: bytes.len() as u16,
                        fin: false,
                    }
                    .within(end)
                    .is_err()
                }))
        {
            return Err(DataError::Mapping);
        }
        if let Some(data) = data {
            if range.fin {
                self.fin = Some(end);
            }
            // Reinjection cannot deliver already acknowledged bytes again.
            if !data.is_empty() && skip < i64::from(range.bytes) {
                let skip = skip.max(0) as usize;
                self.ready.push((
                    range.start.advance(skip as u64),
                    data.slice(skip..data.len()),
                ));
            }
        }
        Ok(())
    }

    fn covering(&self, next: DataSequence) -> Option<(usize, usize)> {
        self.ready
            .iter()
            .enumerate()
            .find_map(|(index, (start, bytes))| {
                let skip = usize::try_from(next.offset_from(*start)?).ok()?;
                (skip < bytes.len()).then_some((index, skip))
            })
    }

    fn deliver(&mut self, room: usize, budget: &Budget) -> Result<Chunk, DataError> {
        let mut next = self.next;
        let mut length = 0;
        while length < room {
            let Some((index, skip)) = self.covering(next) else {
                break;
            };
            let count = (self.ready[index].1.len() - skip).min(room - length);
            length += count;
            next = next.advance(count as u64);
        }
        if length == 0 {
            return Ok(Chunk::default());
        }
        let (first, skip) = self.covering(self.next).expect("counted contiguous bytes");
        let count = (self.ready[first].1.len() - skip).min(length);
        let out = if count == length {
            None
        } else {
            Chunk::block(budget, 0, length)
        };
        let Some(mut out) = out else {
            // Deliver the paid backing directly. When adjacent mappings
            // need a copy that does not fit, the next read drains the rest.
            let (start, bytes) = &mut self.ready[first];
            let out = bytes.slice(skip..skip + count);
            self.next = self.next.advance(count as u64);
            if skip + count < bytes.len() {
                *start = start.advance((skip + count) as u64);
                *bytes = bytes.slice(skip + count..bytes.len());
            } else {
                self.ready.remove(first);
            }
            self.discard_delivered();
            return Ok(out);
        };
        while out.len() < length {
            let (index, skip) = self.covering(self.next).expect("counted contiguous bytes");
            let (start, bytes) = &mut self.ready[index];
            let count = (bytes.len() - skip).min(length - out.len());
            out.extend_within(&bytes[skip..skip + count])
                .expect("reserved output room");
            self.next = self.next.advance(count as u64);
            if skip + count < bytes.len() {
                *start = start.advance((skip + count) as u64);
                *bytes = bytes.slice(skip + count..bytes.len());
            } else {
                self.ready.remove(index);
            }
        }
        self.discard_delivered();
        Ok(out)
    }

    fn discard_delivered(&mut self) {
        self.ready.retain(|(start, bytes)| {
            self.next
                .offset_from(*start)
                .is_none_or(|skip| skip < bytes.len() as i64)
        });
    }

    fn ack(&self) -> DataSequence {
        self.next.advance(u64::from(self.fin == Some(self.next)))
    }
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct Receiver {
    initial: DataSequence,
    irs: TcpSeqNumber,
    long_ack: bool,
    mapped_until: TcpSeqNumber,
    mappings: Vec<ReceivedMapping>,
    stream: DataStream,
}

#[derive(Clone, Debug, PartialEq, Eq)]
struct ReceivedMapping {
    /// The handshake's MP_CAPABLE mapping takes its original option once.
    seeded: bool,
    start: TcpSeqNumber,
    range: DataRange,
    mapping: Mapping,
    data: Chunk,
}

impl Receiver {
    /// Pending and completed mapping records share this count cap; their
    /// payload backings are separately bounded and charged at admission.
    const MAPPINGS: usize = 256;
    const HELD: usize = 65_535;

    fn ack(&self, width: AckWidth) -> Sequence {
        let next = self.stream.ack();
        if width == AckWidth::Full || self.long_ack {
            Sequence::Long(next)
        } else {
            Sequence::Short(next.short())
        }
    }

    fn fallback(&self, offset: usize) -> Transition {
        if self.stream.fin.is_some()
            || !self.stream.ready.is_empty()
            || self.mappings.iter().any(|m| !m.data.is_empty())
        {
            Transition::Failed(DataError::Mapping)
        } else {
            Transition::Plain(offset)
        }
    }

    fn received(
        &mut self,
        seq: TcpSeqNumber,
        payload: usize,
        checksums: bool,
        options: impl IntoIterator<Item = MptcpOption>,
    ) -> Result<bool, Transition> {
        if payload > i32::MAX as usize {
            return Err(DataError::Mapping.into());
        }
        let mut answer = false;
        for option in options {
            let (mapping, fin) = match option {
                MptcpOption::Dss(Dss {
                    mapping: Some(mapping),
                    data_fin,
                    ..
                }) => (mapping, data_fin),
                MptcpOption::Capable(Capable {
                    keys:
                        Keys::Data {
                            data_level_length,
                            checksum,
                            ..
                        },
                    ..
                }) => (
                    Mapping {
                        data_sequence_number: Sequence::Long(self.initial.advance(1)),
                        subflow_sequence_number: 1,
                        data_level_length,
                        checksum,
                    },
                    false,
                ),
                _ => continue,
            };
            let length = mapping.data_level_length;
            if length == 0 {
                return Err(self.fallback(0));
            }
            if mapping.checksum.is_some() != checksums {
                return Err(DataError::ChecksumMode.into());
            }
            self.long_ack = matches!(mapping.data_sequence_number, Sequence::Long(_));
            let range = DataRange {
                start: self.stream.next.expand(mapping.data_sequence_number),
                bytes: length - u16::from(fin),
                fin,
            };
            let start = self.irs.at_offset(mapping.subflow_sequence_number);
            if range.bytes == 0 {
                if mapping.checksum.is_some_and(|sum| {
                    sum != dss_checksum(range.start, mapping.subflow_sequence_number, length, &[])
                }) {
                    return Err(DataError::Checksum.into());
                }
                self.stream.admit(range, Some(Chunk::default()))?;
            } else {
                self.stream.admit(range, None)?;
                let end = start + usize::from(range.bytes);
                if end > self.mapped_until {
                    self.mapped_until = end;
                }
                if let Some(existing) = self.mappings.iter_mut().find(|m| m.start == start) {
                    if existing.seeded {
                        existing.seeded = false;
                        existing.mapping = mapping;
                        existing.range = range;
                    } else if existing.range != range
                        || existing.mapping.checksum != mapping.checksum
                    {
                        return Err(DataError::Mapping.into());
                    }
                } else if self.mappings.iter().any(|m| {
                    start.relative_to(m.start) < u32::from(m.range.bytes)
                        || m.start.relative_to(start) < u32::from(range.bytes)
                }) || self.mappings.len() + self.stream.ready.len() >= Self::MAPPINGS
                {
                    return Err(DataError::Mapping.into());
                } else {
                    self.mappings.push(ReceivedMapping {
                        seeded: false,
                        start,
                        range,
                        mapping,
                        data: Chunk::default(),
                    });
                }
            }
            answer |= fin;
        }
        if payload > 0 && seq + payload > self.mapped_until {
            return Err(self.fallback(0));
        }
        Ok(answer)
    }

    fn arrived(
        &mut self,
        seq: TcpSeqNumber,
        data: &Chunk,
        room: usize,
        budget: &Budget,
    ) -> Result<Chunk, Transition> {
        if data.len() > i32::MAX as usize {
            return Err(DataError::Mapping.into());
        }
        let mut offset = 0;
        while offset < data.len() {
            let at = seq + offset;
            let index = self
                .mappings
                .iter()
                .position(|m| at.relative_to(m.start) < u32::from(m.range.bytes))
                .ok_or_else(|| self.fallback(offset))?;
            let held = self
                .mappings
                .iter()
                .map(|m| m.data.capacity())
                .sum::<usize>()
                + self
                    .stream
                    .ready
                    .iter()
                    .map(|(_, data)| data.capacity())
                    .sum::<usize>();
            let m = &mut self.mappings[index];
            let inside = at.relative_to(m.start) as usize;
            if inside != m.data.len() {
                return Err(DataError::Mapping.into());
            }
            let count = (usize::from(m.range.bytes) - inside).min(data.len() - offset);
            let bytes = &data[offset..offset + count];
            if inside == 0
                && count == usize::from(m.range.bytes)
                && data.is_paid_by(budget)
                && held + data.capacity() <= Self::HELD
            {
                m.data = data.slice(offset..offset + count);
            } else if m.data.extend_within(bytes).is_err() {
                // Reserve the entire mapping backing before appending. A
                // shared partial mapping needs its own charged copy.
                let capacity = usize::from(m.range.bytes);
                if held - m.data.capacity() + capacity > Self::HELD {
                    return Err(DataError::Mapping.into());
                }
                let mut block = Chunk::block(budget, 0, capacity).ok_or(DataError::Mapping)?;
                block
                    .extend_within(&m.data)
                    .expect("the mapping prefix fits");
                block
                    .extend_within(bytes)
                    .expect("the mapping contribution fits");
                m.data = block;
            }
            offset += count;
            if m.data.len() == usize::from(m.range.bytes) {
                let m = self.mappings.remove(index);
                if m.mapping.checksum.is_some_and(|sum| {
                    sum != dss_checksum(
                        m.range.start,
                        m.mapping.subflow_sequence_number,
                        m.mapping.data_level_length,
                        &m.data,
                    )
                }) {
                    return Err(DataError::Checksum.into());
                }
                self.stream.admit(m.range, Some(m.data))?;
            }
        }
        self.stream.deliver(room, budget).map_err(Into::into)
    }
}

impl DataLevel {
    /// The most option bytes a DSS uses with a full ACK, full mapping and checksum.
    pub const ROOM: usize = 28;

    /// A single-subflow connection negotiated with these keys and initial TCP
    /// sequence numbers. `first` is the MP_CAPABLE third ACK's data length.
    pub fn new(
        local_key: u64,
        remote_key: u64,
        iss: u32,
        irs: u32,
        checksums: bool,
        first: Option<u16>,
    ) -> Self {
        let local = idsn(local_key);
        let remote = idsn(remote_key);
        let irs = TcpSeqNumber::new(irs);
        Self {
            checksums,
            ack_width: AckWidth::default(),
            state: DataState::Receiving {
                send: Sender {
                    initial: local,
                    state: SendState::Open {
                        next: local.advance(1),
                    },
                    iss: TcpSeqNumber::new(iss),
                },
                receive: Receiver {
                    initial: remote,
                    irs,
                    long_ack: first.is_some(),
                    mapped_until: irs + 1 + usize::from(first.unwrap_or(0)),
                    mappings: first
                        .into_iter()
                        .filter(|n| *n > 0)
                        .map(|length| ReceivedMapping {
                            seeded: true,
                            start: irs + 1,
                            range: DataRange {
                                start: remote.advance(1),
                                bytes: length,
                                fin: false,
                            },
                            mapping: Mapping {
                                data_sequence_number: Sequence::Long(remote.advance(1)),
                                subflow_sequence_number: 1,
                                data_level_length: length,
                                checksum: None,
                            },
                            data: Chunk::default(),
                        })
                        .collect(),
                    stream: DataStream {
                        next: remote.advance(1),
                        fin: None,
                        ready: Vec::new(),
                    },
                },
            },
        }
    }

    /// Selects the width of outgoing Data ACKs.
    pub fn ack_width(mut self, width: AckWidth) -> Self {
        self.ack_width = width;
        self
    }

    /// Whether the connection has fallen back to plain TCP.
    pub fn fallen_back(&self) -> bool {
        matches!(self.state, DataState::FallenBack)
    }

    /// The error that requires a subflow reset, if any.
    pub fn error(&self) -> Option<DataError> {
        match self.state {
            DataState::Failed { error, .. } => Some(error),
            _ => None,
        }
    }

    /// The only lifecycle transition point. Terminal states never invoke the
    /// operation, and relinquish all mappings and send state.
    fn update<T>(
        &mut self,
        operation: impl FnOnce(&mut Receiver, &mut Sender) -> Result<T, Transition>,
    ) -> Result<T, Transition> {
        let (receive, send) = match &mut self.state {
            DataState::Receiving { receive, send } => (receive, send),
            DataState::FallenBack => return Err(Transition::Plain(0)),
            DataState::Failed { error, .. } => return Err(Transition::Failed(*error)),
        };
        let result = operation(receive, send);
        if let Err(exit) = result {
            self.state = match exit {
                Transition::Plain(_) => DataState::FallenBack,
                Transition::Failed(error) => DataState::Failed {
                    error,
                    ack: receive.ack(self.ack_width),
                },
            };
        }
        result
    }

    /// Takes an in-window segment's mapping options. A DATA_FIN asks for an
    /// immediate ACK. A subflow FIN alone does not close the data stream.
    pub fn received(
        &mut self,
        seq: u32,
        payload: usize,
        options: impl IntoIterator<Item = MptcpOption>,
    ) -> bool {
        let checksums = self.checksums;
        self.update(|receive, _| {
            receive.received(TcpSeqNumber::new(seq), payload, checksums, options)
        })
        .unwrap_or(false)
    }

    /// Replaces contiguous subflow bytes with completed data in data order,
    /// up to `room` bytes. Retained mapping backings are charged to `budget`
    /// before allocation and capped at one TCP window. On failure no bytes
    /// are returned. Plain TCP fallback keeps the original input chunk.
    pub fn arrived(&mut self, seq: u32, data: &mut Chunk, room: usize, budget: &Budget) {
        match self.update(|receive, _| receive.arrived(TcpSeqNumber::new(seq), data, room, budget))
        {
            Ok(out) => *data = out,
            Err(Transition::Plain(offset)) => *data = data.slice(offset..data.len()),
            Err(Transition::Failed(_)) => *data = Chunk::default(),
        }
    }

    /// Releases up to `room` ordered bytes when the application reads,
    /// without requiring another subflow segment. Output is already charged.
    pub fn drain(&mut self, room: usize, budget: &Budget) -> Chunk {
        self.update(|receive, _| receive.stream.deliver(room, budget).map_err(Into::into))
            .unwrap_or_default()
    }

    /// The outgoing DSS, or none in plain TCP. Failed connections can repeat
    /// only their frozen data ACK; they cannot create new mappings.
    pub fn sent(&mut self, seq: u32, payload: &[u8], fin: bool, acknowledge: bool) -> Option<Dss> {
        if let DataState::Failed { ack, .. } = self.state {
            return acknowledge.then_some(Dss {
                data_ack: Some(ack),
                mapping: None,
                data_fin: false,
            });
        }
        let (checksums, width) = (self.checksums, self.ack_width);
        self.update(|receive, send| {
            let mapping = send.mapping(TcpSeqNumber::new(seq), payload, fin, checksums)?;
            if (!payload.is_empty() || fin) && mapping.is_none() {
                return Ok(None);
            }
            let data_ack = acknowledge.then(|| receive.ack(width));
            Ok((mapping.is_some() || data_ack.is_some()).then_some(Dss {
                data_ack,
                mapping,
                data_fin: fin,
            }))
        })
        .ok()
        .flatten()
    }
}

#[cfg(test)]
mod tests {
    use super::*;


    const ISS: u32 = 0xffff_fff0;
    const IRS: u32 = 1000;

    fn mapping(dsn: Sequence, ssn: u32, len: u16) -> MptcpOption {
        MptcpOption::Dss(Dss {
            data_ack: None,
            mapping: Some(Mapping {
                data_sequence_number: dsn,
                subflow_sequence_number: ssn,
                data_level_length: len,
                checksum: None,
            }),
            data_fin: false,
        })
    }

    /// The listener's first bytes are IDSN + 1 on, mapped by the segment
    /// that carries them, with the peer's data acknowledged at its IDSN +
    /// 1 on, using the full sequence number.
    #[test]
    fn a_data_level_maps_what_it_sends_and_acknowledges_what_it_got() {
        let mut level = DataLevel::new(KEY_B, KEY_A, ISS, IRS, false, None);
        let first = level.sent(ISS.wrapping_add(1), b"SSH-2.0", false, true);
        assert_eq!(
            first,
            Some(Dss {
                data_ack: Some(Sequence::Long(idsn(KEY_A).advance(1))),
                mapping: Some(Mapping {
                    data_sequence_number: Sequence::Long(idsn(KEY_B).advance(1)),
                    subflow_sequence_number: 1,
                    data_level_length: 7,
                    checksum: None,
                }),
                data_fin: false,
            })
        );
        let bytes = MptcpOption::Dss(first.unwrap()).to_bytes().unwrap();
        assert!(bytes.len() + 2 <= DataLevel::ROOM);
        // The peer maps 5 bytes with a 64-bit number: the ACK now has 8
        // octets, and covers them.
        let dsn = Sequence::Long(idsn(KEY_A).advance(1));
        level.received(IRS + 1, 5, [mapping(dsn, 1, 5)]);
        {
            let mut data = Chunk::unpaid(b"hello".to_vec());
            level.arrived(IRS + 1, &mut data, usize::MAX, &Budget::unlimited());
        }
        assert_eq!(
            level.sent(ISS.wrapping_add(8), b"", false, true),
            Some(Dss {
                data_ack: Some(Sequence::Long(idsn(KEY_A).advance(6))),
                mapping: None,
                data_fin: false,
            })
        );
        // The FIN carries DATA_FIN, with no subflow bytes mapped.
        assert_eq!(
            level.sent(ISS.wrapping_add(8), b"", true, true),
            Some(Dss {
                data_ack: Some(Sequence::Long(idsn(KEY_A).advance(6))),
                mapping: Some(Mapping {
                    data_sequence_number: Sequence::Long(idsn(KEY_B).advance(8)),
                    subflow_sequence_number: 0,
                    data_level_length: 1,
                    checksum: None,
                }),
                data_fin: true,
            })
        );
        // A FIN from the peer without DATA_FIN is not data.
        level.received(IRS + 6, 0, []);
        let dss = level.sent(ISS.wrapping_add(9), b"", false, true);
        assert_eq!(
            dss.unwrap().data_ack,
            Some(Sequence::Long(idsn(KEY_A).advance(6)))
        );
        assert!(!level.fallen_back());
    }

    /// With checksums, each mapping carries the checksum of its bytes.
    #[test]
    fn a_data_level_with_checksums_sums_each_mapping() {
        let mut level = DataLevel::new(KEY_B, KEY_A, ISS, IRS, true, None);
        let dss = level
            .sent(ISS.wrapping_add(3), b"abc", false, true)
            .unwrap();
        let dsn = idsn(KEY_B).advance(3);
        let mapping = dss.mapping.unwrap();
        assert_eq!(mapping.checksum, Some(dss_checksum(dsn, 3, 3, b"abc")));
        let bytes = MptcpOption::Dss(dss).to_bytes().unwrap();
        assert_eq!(bytes.len() + 2, 28, "an 8-octet Data ACK");
    }

    /// Data from the peer outside every mapping, or an infinite mapping,
    /// makes the connection fall back: no more DSS.
    #[test]
    fn a_data_level_falls_back_on_unmapped_data() {
        let dsn = Sequence::Short(idsn(KEY_A).advance(1).short());
        // Data the MP_CAPABLE on the third ACK mapped is fine.
        let mut level = DataLevel::new(KEY_B, KEY_A, ISS, IRS, false, Some(10));
        level.received(IRS + 1, 10, []);
        assert!(!level.fallen_back());
        level.received(IRS + 11, 4, [mapping(dsn, 11, 2)]);
        assert!(level.fallen_back(), "two bytes past the mapping");
        assert_eq!(level.sent(ISS + 1, b"x", false, true), None);

        let mut level = DataLevel::new(KEY_B, KEY_A, ISS, IRS, false, None);
        level.received(IRS + 1, 1, []);
        assert!(level.fallen_back(), "data with no mapping");

        let mut level = DataLevel::new(KEY_B, KEY_A, ISS, IRS, false, None);
        level.received(IRS + 1, 0, [mapping(dsn, 1, 0)]);
        assert!(level.fallen_back(), "an infinite mapping");
    }

    /// A mapping sent again must be the same: a second DSS for the same
    /// bytes with another data sequence number violates section 3.3.1,
    /// even before those bytes come.
    #[test]
    fn a_data_level_refuses_a_conflicting_mapping() {
        let mut level = DataLevel::new(KEY_B, KEY_A, ISS, IRS, false, None);
        let dsn = |offset: u64| Sequence::Long(idsn(KEY_A).advance(offset));
        level.received(IRS + 1, 0, [mapping(dsn(1), 1, 5)]);
        level.received(IRS + 1, 0, [mapping(dsn(1), 1, 5)]);
        assert_eq!(level.error(), None, "the same mapping again");
        level.received(IRS + 1, 0, [mapping(dsn(9), 1, 5)]);
        assert_eq!(level.error(), Some(DataError::Mapping));
    }

    /// After a third ACK with no data, a Linux client that speaks first
    /// maps its first bytes with MP_CAPABLE and data (section 3.1): from
    /// its IDSN + 1, at subflow sequence number 1, in 64 bits.
    #[test]
    fn a_data_level_takes_mp_capable_with_data_as_a_mapping() {
        let mut level = DataLevel::new(KEY_B, KEY_A, ISS, IRS, false, None);
        let first = MptcpOption::Capable(Capable {
            version: 1,
            checksum_required: false,
            extensibility: false,
            no_new_subflows: false,
            algorithms: algorithm::HMAC_SHA256,
            keys: Keys::Data {
                sender: KEY_A,
                receiver: KEY_B,
                data_level_length: 5,
                checksum: None,
            },
        });
        assert!(!level.received(IRS + 1, 5, [first.clone()]));
        assert!(!level.fallen_back());
        // A retransmission carries the same immutable mapping.
        level.received(IRS + 1, 5, [first]);
        {
            let mut data = Chunk::unpaid(b"hello".to_vec());
            level.arrived(IRS + 1, &mut data, usize::MAX, &Budget::unlimited());
        }
        assert!(!level.fallen_back());
        let dss = level.sent(ISS.wrapping_add(1), b"HTTP", false, true);
        assert_eq!(
            dss.unwrap().data_ack,
            Some(Sequence::Long(idsn(KEY_A).advance(6)))
        );
        // Its mapping covers those 5 bytes and no more.
        level.received(IRS + 6, 1, []);
        assert!(level.fallen_back());
    }

    /// A DATA_FIN on a segment with no data and no FIN, as Linux sends it
    /// on shutdown, takes one data sequence number: it is acknowledged at
    /// once, and the FIN that comes later takes none.
    #[test]
    fn a_data_level_acknowledges_a_data_fin_alone() {
        for long in [true, false] {
            let at = |n: u64| {
                let dsn = idsn(KEY_A).advance(n);
                if long {
                    Sequence::Long(dsn)
                } else {
                    Sequence::Short(dsn.short())
                }
            };
            let mut level = DataLevel::new(KEY_B, KEY_A, ISS, IRS, false, None);
            assert!(!level.received(IRS + 1, 5, [mapping(at(1), 1, 5)]));
            {
                let mut data = Chunk::unpaid(b"hello".to_vec());
                level.arrived(IRS + 1, &mut data, usize::MAX, &Budget::unlimited());
            }
            let data_fin = MptcpOption::Dss(Dss {
                data_ack: None,
                mapping: Some(Mapping {
                    data_sequence_number: at(6),
                    subflow_sequence_number: 0,
                    data_level_length: 1,
                    checksum: None,
                }),
                data_fin: true,
            });
            assert!(level.received(IRS + 6, 0, [data_fin.clone()]));
            let data_ack = |level: &mut DataLevel| {
                let dss = level.sent(ISS.wrapping_add(1), b"", false, true);
                match dss.unwrap().data_ack.unwrap() {
                    Sequence::Long(n) => n,
                    Sequence::Short(_) => panic!("default Data ACKs use the full sequence number"),
                }
            };
            let after_data_fin = idsn(KEY_A).advance(7);
            let expected = after_data_fin;
            assert_eq!(data_ack(&mut level), expected);
            // Sent again, it is acknowledged again, and counts once.
            assert!(level.received(IRS + 6, 0, [data_fin]));
            assert_eq!(data_ack(&mut level), expected);
            // The subflow's FIN, without DATA_FIN.
            assert!(!level.received(IRS + 6, 0, []));
            assert_eq!(data_ack(&mut level), expected);
            assert!(!level.fallen_back());
        }
    }

    /// A DATA_FIN that comes before the data it follows is acknowledged
    /// only once that data has come.
    #[test]
    fn a_data_level_acknowledges_a_data_fin_in_order() {
        let mut level = DataLevel::new(KEY_B, KEY_A, ISS, IRS, false, None);
        let dsn = |n: u64| Sequence::Long(idsn(KEY_A).advance(n));
        // Data and DATA_FIN in one mapping, with the FIN: 3 bytes, then the
        // DATA_FIN.
        let last = MptcpOption::Dss(Dss {
            data_ack: None,
            mapping: Some(Mapping {
                data_sequence_number: dsn(3),
                subflow_sequence_number: 3,
                data_level_length: 4,
                checksum: None,
            }),
            data_fin: true,
        });
        assert!(level.received(IRS + 3, 3, [last]));
        let data_ack = |level: &mut DataLevel| {
            let dss = level.sent(ISS.wrapping_add(1), b"", false, true);
            dss.unwrap().data_ack.unwrap()
        };
        // Bytes 1 and 2 are missing: the subflow ACK stays at 1.
        assert_eq!(data_ack(&mut level), dsn(1));
        level.received(IRS + 1, 2, [mapping(dsn(1), 1, 2)]);
        {
            let mut data = Chunk::unpaid(b"hello".to_vec());
            level.arrived(IRS + 1, &mut data, usize::MAX, &Budget::unlimited());
        }
        // All 5 bytes and the FIN: the DATA_FIN is covered.
        assert_eq!(data_ack(&mut level), dsn(7));
        assert!(!level.fallen_back());
    }
    #[test]
    fn checksums_gate_delivery_until_the_whole_mapping_arrives() {
        let dsn = idsn(KEY_A).advance(1);
        for checksum in [None, Some(0), Some(dss_checksum(dsn, 1, 5, b"hello"))] {
            let mut level = DataLevel::new(KEY_B, KEY_A, ISS, IRS, true, None);
            let option = MptcpOption::Dss(Dss {
                data_ack: None,
                mapping: Some(Mapping {
                    data_sequence_number: Sequence::Long(dsn),
                    subflow_sequence_number: 1,
                    data_level_length: 5,
                    checksum,
                }),
                data_fin: false,
            });
            level.received(IRS + 1, 2, [option]);
            let mut out = Vec::new();
            {
                let mut data = Chunk::unpaid(b"he".to_vec());
                level.arrived(IRS + 1, &mut data, usize::MAX, &Budget::unlimited());
                out.extend_from_slice(&data);
            }
            assert!(out.is_empty());
            {
                let mut data = Chunk::unpaid(b"llo".to_vec());
                level.arrived(IRS + 3, &mut data, usize::MAX, &Budget::unlimited());
                out.extend_from_slice(&data);
            }
            if checksum == Some(dss_checksum(dsn, 1, 5, b"hello")) {
                assert_eq!(out, b"hello");
                assert_eq!(level.error(), None);
            } else {
                assert!(out.is_empty());
                assert!(level.error().is_some());
            }
        }
        let mut level = DataLevel::new(KEY_B, KEY_A, ISS, IRS, false, None);
        level.received(
            IRS + 1,
            1,
            [MptcpOption::Dss(Dss {
                data_ack: None,
                mapping: Some(Mapping {
                    data_sequence_number: Sequence::Long(dsn),
                    subflow_sequence_number: 1,
                    data_level_length: 1,
                    checksum: Some(1),
                }),
                data_fin: false,
            })],
        );
        assert_eq!(level.error(), Some(DataError::ChecksumMode));
    }

    #[test]
    fn data_sequence_gaps_are_queued_and_acknowledged_in_full() {
        let dsn = idsn(KEY_A).advance(1);
        let mut level = DataLevel::new(KEY_B, KEY_A, ISS, IRS, false, None);
        level.received(IRS + 1, 5, [mapping(Sequence::Long(dsn.advance(5)), 1, 5)]);
        let mut out = Vec::new();
        {
            let mut data = Chunk::unpaid(b"world".to_vec());
            level.arrived(IRS + 1, &mut data, usize::MAX, &Budget::unlimited());
            out.extend_from_slice(&data);
        }
        assert!(out.is_empty());
        assert_eq!(
            level.sent(ISS + 1, b"", false, true).unwrap().data_ack,
            Some(Sequence::Long(dsn))
        );
        level.received(IRS + 6, 5, [mapping(Sequence::Short(dsn.short()), 6, 5)]);
        {
            let mut data = Chunk::unpaid(b"hello".to_vec());
            level.arrived(IRS + 6, &mut data, usize::MAX, &Budget::unlimited());
            out.extend_from_slice(&data);
        }
        assert_eq!(out, b"helloworld");
        assert_eq!(
            level.sent(ISS + 1, b"", false, true).unwrap().data_ack,
            Some(Sequence::Long(dsn.advance(10)))
        );
        assert_eq!(level.error(), None);
    }
    #[test]
    fn a_filled_gap_delivers_only_the_receive_room() {
        let dsn = idsn(KEY_A).advance(1);
        let mut level = DataLevel::new(KEY_B, KEY_A, ISS, IRS, false, None);
        let payload = vec![7; 4096];
        level.received(
            IRS + 1,
            payload.len(),
            [mapping(Sequence::Long(dsn.advance(1)), 1, 4096)],
        );
        let mut out = Vec::new();
        {
            let mut data = Chunk::unpaid(payload.to_vec());
            level.arrived(IRS + 1, &mut data, 4096, &Budget::unlimited());
            out.extend_from_slice(&data);
        }
        assert!(out.is_empty());
        level.received(IRS + 4097, 1, [mapping(Sequence::Long(dsn), 4097, 1)]);
        {
            let mut data = Chunk::unpaid([9].to_vec());
            level.arrived(IRS + 4097, &mut data, 4096, &Budget::unlimited());
            out.extend_from_slice(&data);
        }
        assert!(out.len() <= 4096);
        out.extend_from_slice(&level.drain(4096, &Budget::unlimited()));
        assert_eq!(out, [&[9][..], &payload].concat());
    }

    #[test]
    fn paid_mapping_delivery_needs_no_second_allocation() {
        let budget = Budget::new(16);
        let dsn = idsn(KEY_A).advance(1);
        let mut level = DataLevel::new(KEY_B, KEY_A, ISS, IRS, false, None);
        level.received(IRS + 1, 16, [mapping(Sequence::Long(dsn), 1, 16)]);
        let mut data = Chunk::copy_of(&budget, &[7; 16]).unwrap();
        level.arrived(IRS + 1, &mut data, 4, &budget);
        assert_eq!(&data[..], &[7; 4]);
        assert_eq!(budget.used(), 16);
        assert_eq!(level.error(), None);
        drop(data);
        let rest = level.drain(16, &budget);
        assert_eq!(&rest[..], &[7; 12]);
        assert_eq!(budget.used(), 16);
        drop(rest);
        assert_eq!(budget.used(), 0);
    }

    #[test]
    fn adjacent_paid_mappings_drain_without_copy_room() {
        let budget = Budget::new(10);
        let dsn = idsn(KEY_A).advance(1);
        let mut level = DataLevel::new(KEY_B, KEY_A, ISS, IRS, false, None);
        level.received(IRS + 1, 5, [mapping(Sequence::Long(dsn.advance(5)), 1, 5)]);
        let mut data = Chunk::copy_of(&budget, b"world").unwrap();
        level.arrived(IRS + 1, &mut data, 10, &budget);
        assert!(data.is_empty());
        level.received(IRS + 6, 5, [mapping(Sequence::Long(dsn), 6, 5)]);
        data = Chunk::copy_of(&budget, b"hello").unwrap();
        level.arrived(IRS + 6, &mut data, 10, &budget);
        assert_eq!(&data[..], b"hello");
        assert_eq!(budget.used(), 10);
        let rest = level.drain(10, &budget);
        assert_eq!(&rest[..], b"world");
        assert_eq!(level.error(), None);
        assert_eq!(
            level.sent(ISS + 1, b"", false, true).unwrap().data_ack,
            Some(Sequence::Long(dsn.advance(10)))
        );
        drop((data, rest));
        assert_eq!(budget.used(), 0);
    }

    #[test]
    fn held_mapping_bytes_use_the_supplied_budget() {
        let budget = Budget::new(32);
        let dsn = idsn(KEY_A).advance(1);
        for deliver in [false, true] {
            let mut level = DataLevel::new(KEY_B, KEY_A, ISS, IRS, false, None);
            level.received(
                IRS + 1,
                16,
                [mapping(Sequence::Long(dsn.advance(1)), 1, 16)],
            );
            let mut data = Chunk::unpaid(vec![7; 16]);
            level.arrived(IRS + 1, &mut data, 16, &budget);
            assert!(data.is_empty());
            assert!(budget.used() >= 16);
            if deliver {
                level.received(IRS + 17, 1, [mapping(Sequence::Long(dsn), 17, 1)]);
                data = Chunk::unpaid(vec![9]);
                level.arrived(IRS + 17, &mut data, 1, &budget);
                assert_eq!(&data[..], &[9]);
                drop(data);
                let rest = level.drain(16, &budget);
                assert_eq!(&rest[..], &[7; 16]);
                assert!(rest.charged() > 0);
                assert!(level.error().is_none());
                drop(rest);
                assert_eq!(budget.used(), 0);
            }
            drop(level);
            assert_eq!(budget.used(), 0);
        }
        let mut level = DataLevel::new(KEY_B, KEY_A, ISS, IRS, false, None);
        level.received(
            IRS + 1,
            33,
            [mapping(Sequence::Long(dsn.advance(1)), 1, 33)],
        );
        let mut data = Chunk::unpaid(vec![7; 33]);
        level.arrived(IRS + 1, &mut data, 4096, &budget);
        assert!(data.is_empty());
        assert!(level.error().is_some());
        assert_eq!(budget.used(), 0);
    }

    fn end_mapping(dsn: DataSequence) -> MptcpOption {
        MptcpOption::Dss(Dss {
            data_ack: None,
            data_fin: true,
            mapping: Some(Mapping {
                data_sequence_number: Sequence::Long(dsn),
                subflow_sequence_number: 0,
                data_level_length: 1,
                checksum: None,
            }),
        })
    }

    #[test]
    fn data_fin_rejects_later_data_and_fallback() {
        let first = idsn(KEY_A).advance(1);
        for mapped in [false, true] {
            let mut level = DataLevel::new(KEY_B, KEY_A, ISS, IRS, false, None);
            level.received(IRS + 1, 0, [end_mapping(first)]);
            let options = mapped.then(|| mapping(Sequence::Long(first), 1, 1));
            level.received(IRS + 1, 1, options);
            let mut out = Vec::new();
            {
                let mut data = Chunk::unpaid(b"x".to_vec());
                level.arrived(IRS + 1, &mut data, usize::MAX, &Budget::unlimited());
                out.extend_from_slice(&data);
            }
            assert!(out.is_empty());
            assert_eq!(level.error(), Some(DataError::Mapping));
            assert!(!level.fallen_back());
            assert_eq!(
                level.sent(ISS + 1, b"", false, true).unwrap().data_ack,
                Some(Sequence::Long(first.advance(1)))
            );
        }
    }

    #[test]
    fn data_fin_cannot_move_or_precede_accepted_data() {
        let first = idsn(KEY_A).advance(1);
        for buffered in [false, true] {
            let mut level = DataLevel::new(KEY_B, KEY_A, ISS, IRS, false, None);
            let dsn = first.advance(u64::from(buffered));
            level.received(IRS + 1, 1, [mapping(Sequence::Long(dsn), 1, 1)]);
            {
                let mut data = Chunk::unpaid(b"x".to_vec());
                level.arrived(IRS + 1, &mut data, usize::MAX, &Budget::unlimited());
            }
            level.received(IRS + 2, 0, [end_mapping(first)]);
            assert_eq!(level.error(), Some(DataError::Mapping));
        }
        let mut level = DataLevel::new(KEY_B, KEY_A, ISS, IRS, false, None);
        level.received(IRS + 1, 0, [end_mapping(first)]);
        level.received(IRS + 1, 0, [end_mapping(first.advance(1))]);
        assert_eq!(level.error(), Some(DataError::Mapping));
    }

    #[test]
    fn mapping_errors_are_terminal() {
        let mut level = DataLevel::new(KEY_B, KEY_A, ISS, IRS, true, None);
        level.received(
            IRS + 1,
            1,
            [mapping(Sequence::Long(idsn(KEY_A).advance(1)), 1, 1)],
        );
        assert_eq!(level.error(), Some(DataError::ChecksumMode));
        let failed = level.clone();
        level.received(IRS + 1, 1, []);
        assert_eq!(level, failed);
    }

    #[test]
    fn data_sequences_wrap_and_leave_half_space_unordered() {
        let zero = DataSequence::new(0);
        let last = DataSequence::new(u64::MAX);
        let half = DataSequence::new(1 << 63);
        assert_eq!(last.advance(1), zero);
        assert!(last.at_or_before(zero));
        assert!(!zero.at_or_before(last));
        assert_eq!(zero.offset_from(last), Some(1));
        assert_eq!(last.offset_from(zero), Some(-1));
        assert_eq!(half.offset_from(zero), None);
        assert_eq!(zero.offset_from(half), None);
        assert!(!half.at_or_before(zero));
        assert!(!zero.at_or_before(half));
    }

    #[test]
    fn outgoing_fin_is_fixed_and_failed_senders_cannot_map() {
        let mut level = DataLevel::new(KEY_B, KEY_A, ISS, IRS, false, None);
        let last = level.sent(ISS + 1, b"ab", true, false).unwrap();
        assert_eq!(level.sent(ISS + 1, b"ab", true, false), Some(last));
        assert!(level.sent(ISS + 2, b"b", false, false).is_some());
        for (seq, payload, fin) in [(ISS + 3, &b"x"[..], false), (ISS + 4, &b""[..], true)] {
            let mut failed = level.clone();
            assert_eq!(failed.sent(seq, payload, fin, false), None);
            assert_eq!(failed.error(), Some(DataError::Mapping));
            let frozen = failed.clone();
            assert_eq!(failed.sent(ISS + 1, b"ab", false, false), None);
            assert_eq!(
                failed.sent(ISS + 1, b"ab", false, true).unwrap().mapping,
                None
            );
            failed.received(IRS + 1, 1, []);
            assert_eq!(failed, frozen);
            assert!(!failed.fallen_back());
        }
        let mut level = DataLevel::new(KEY_B, KEY_A, ISS, IRS, false, None);
        assert!(level.sent(ISS + 1, b"ab", false, false).is_some());
        assert_eq!(level.sent(ISS + 2, b"", true, false), None);
        assert_eq!(level.error(), Some(DataError::Mapping));
    }

    /// A mapping's data-level length is 16 bits (RFC 8684, 3.3). A segment
    /// that fills it exactly is mapped; one byte more, payload or DATA_FIN,
    /// fails the data level instead of going out unmapped.
    #[test]
    fn a_segment_longer_than_a_mapping_fails_the_sender() {
        let full = vec![0; usize::from(u16::MAX)];
        let mut level = DataLevel::new(KEY_B, KEY_A, ISS, IRS, false, None);
        let dss = level.sent(ISS + 1, &full, false, false).unwrap();
        assert_eq!(dss.mapping.map(|m| m.data_level_length), Some(u16::MAX));
        assert_eq!(level.error(), None);
        let over = vec![0; usize::from(u16::MAX) + 1];
        for (payload, fin) in [(&full, true), (&over, false)] {
            let mut level = DataLevel::new(KEY_B, KEY_A, ISS, IRS, false, None);
            assert_eq!(level.sent(ISS + 1, payload, fin, false), None);
            assert_eq!(level.error(), Some(DataError::Length));
        }
    }

    #[test]
    fn pending_mapping_obeys_a_fin_received_before_completion() {
        let first = idsn(KEY_A).advance(1);
        for length in [1, 2] {
            let mut level = DataLevel::new(KEY_B, KEY_A, ISS, IRS, false, None);
            level.received(IRS + 1, 2, [mapping(Sequence::Long(first), 1, 2)]);
            let mut out = Vec::new();
            {
                let mut data = Chunk::unpaid(b"a".to_vec());
                level.arrived(IRS + 1, &mut data, usize::MAX, &Budget::unlimited());
                out.extend_from_slice(&data);
            }
            assert!(out.is_empty());
            level.received(IRS + 2, 0, [end_mapping(first.advance(length))]);
            {
                let mut data = Chunk::unpaid(b"b".to_vec());
                level.arrived(IRS + 2, &mut data, usize::MAX, &Budget::unlimited());
                out.extend_from_slice(&data);
            }
            if length == 1 {
                assert!(out.is_empty());
                assert_eq!(level.error(), Some(DataError::Mapping));
            } else {
                assert_eq!(out, b"ab");
                assert_eq!(level.error(), None);
            }
        }
    }

    #[test]
    fn an_out_of_order_data_fin_is_idempotent() {
        let mut level = DataLevel::new(KEY_B, KEY_A, ISS, IRS, false, None);
        let fin = end_mapping(idsn(KEY_A).advance(3));
        assert!(level.received(IRS + 1, 0, [fin.clone()]));
        let remembered = level.clone();
        for _ in 0..100 {
            assert!(level.received(IRS + 1, 0, [fin.clone()]));
            assert_eq!(level, remembered);
        }
    }

    #[test]
    fn buffered_data_is_not_lost_across_a_serial_half_space_boundary() {
        let mut level = DataLevel::new(KEY_B, KEY_A, ISS, IRS, false, None);
        let far = idsn(KEY_A).advance(1).advance(i64::MAX as u64);
        level.received(IRS + 1, 2, [mapping(Sequence::Long(far), 1, 2)]);
        let mut out = Vec::new();
        {
            let mut data = Chunk::unpaid(b"ab".to_vec());
            level.arrived(IRS + 1, &mut data, usize::MAX, &Budget::unlimited());
            out.extend_from_slice(&data);
        }
        assert!(out.is_empty());
        level.received(IRS + 3, 1, []);
        assert_eq!(level.error(), Some(DataError::Mapping));
        assert!(!level.fallen_back());
    }

    #[test]
    fn a_mapping_cannot_cross_the_serial_half_space_to_evade_fin() {
        let first = idsn(KEY_A).advance(1);
        let far = first.advance(i64::MAX as u64);
        for fin_first in [false, true] {
            let mut level = DataLevel::new(KEY_B, KEY_A, ISS, IRS, false, None);
            if fin_first {
                level.received(IRS + 1, 0, [end_mapping(first)]);
            }
            level.received(IRS + 1, 2, [mapping(Sequence::Long(far), 1, 2)]);
            let mut out = Vec::new();
            {
                let mut data = Chunk::unpaid(b"ab".to_vec());
                level.arrived(IRS + 1, &mut data, usize::MAX, &Budget::unlimited());
                out.extend_from_slice(&data);
            }
            if !fin_first {
                level.received(IRS + 3, 0, [end_mapping(first)]);
            }
            assert!(out.is_empty());
            assert_eq!(level.error(), Some(DataError::Mapping));
        }
    }

    #[test]
    fn outgoing_data_sequence_survives_subflow_wrap_and_retransmission() {
        let mut level = DataLevel::new(KEY_B, KEY_A, ISS, IRS, false, None);
        let payload = vec![0; 65535];
        for offset in (1..(1u64 << 32) + 131070).step_by(payload.len()) {
            let dss = level
                .sent(ISS.wrapping_add(offset as u32), &payload, false, false)
                .unwrap();
            assert_eq!(
                dss.mapping.unwrap().data_sequence_number,
                Sequence::Long(idsn(KEY_B).advance(offset))
            );
        }
        let before = level.clone();
        for offset in [(1u64 << 32) - 65535, (1u64 << 32) + 1] {
            let dss = level
                .sent(ISS.wrapping_add(offset as u32), b"x", false, false)
                .unwrap();
            assert_eq!(
                dss.mapping.unwrap().data_sequence_number,
                Sequence::Long(idsn(KEY_B).advance(offset))
            );
            assert_eq!(
                level, before,
                "retransmission does not rewind the send position"
            );
        }
    }
}
