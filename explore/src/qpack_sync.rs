//! Synchronization through the production encoder and decoder table.
//!
//! The encoder exploration uses two streams, four inserts, two resident
//! entries and three outstanding sections. Invalid increments are offered
//! too. Six feature-gated mutations omit individual production rules.
//! Every environment call advances time by one unit. These are safety
//! explorations; they make no claim about protocol progress or deadlines.
//! QPACK has no timers here. Keys retain production allocation state;
//! oracle vector capacity is omitted because no choice or check observes it.
//!
//! Feedback explores the caller's queue around the real section decoder.
//! The peer count is an independent interpretation of acknowledgments and
//! increments: the production encoder intentionally never emits a section
//! referring to an unacknowledged entry. Public field sections let this
//! exploration cover peers that do, as QPACK permits.

use fictionet::stdlib::codec::Wire;
pub use fictionet::stdlib::protocols::qpack::SyncMutation;
use fictionet::stdlib::protocols::qpack::{
    self, DecoderInstruction, Encoder, EncoderSnapshot, Field, FieldSection, Representation,
    SectionPrefix, SectionResult, Table, TableSnapshot,
};

use crate::{Model, StateKey};

const ENTRY: u64 = 34;
/// Feedback values the caller queues before it applies backpressure.
pub(crate) const PENDING: usize = 2;

fn field(index: u64) -> Field {
    Field::new(b"x", [b'a' + index as u8])
}

/// The bounded synchronization environment.
#[derive(Default)]
pub struct Synchronization {
    /// The production synchronization rule to omit.
    pub mutation: SyncMutation,
}

/// An encoder call offered by its environment.
#[derive(Clone, Debug)]
pub enum SyncCall {
    /// Insert the next distinct field.
    Insert,
    /// Encode a field on either stream.
    Section { stream: u64, index: u64 },
    /// Apply a count increment, including invalid values.
    Increment(u64),
    /// Acknowledge the first section of this stream.
    Ack(u64),
    /// Cancel all outstanding sections of this stream.
    Cancel(u64),
}

/// A synchronization contract failed.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum SyncViolation {
    /// The encoder count disagrees with independent instruction accounting.
    Count,
    /// An unreceived entry was evicted.
    Unreceived,
    /// An outstanding section's reference was evicted.
    Reference,
    /// A section references an unacknowledged entry.
    Blocking,
    /// A rejected instruction changed encoder state.
    RejectedMutation,
    /// The encoder removed a different outstanding section.
    Outstanding,
    /// Acknowledgment did not remove the earliest section of its stream.
    AcknowledgmentsOrdered,
    /// Stream cancellation changed the known received count.
    CancellationPreservesCount,
    /// A public call did not have the expected result.
    Result,
}

/// The standing encoder controls: each mutation omits one production rule,
/// and the exploration must find a state that breaks the property beside it.
pub const SYNC_CONTROLS: [(SyncMutation, SyncViolation); 6] = [
    (SyncMutation::Unacknowledged, SyncViolation::Blocking),
    (SyncMutation::References, SyncViolation::Reference),
    (SyncMutation::Received, SyncViolation::Unreceived),
    (SyncMutation::Increment, SyncViolation::Count),
    (
        SyncMutation::AckOrder,
        SyncViolation::AcknowledgmentsOrdered,
    ),
    (
        SyncMutation::CancelCount,
        SyncViolation::CancellationPreservesCount,
    ),
];

/// The real encoder and the caller's independent outstanding records.
pub struct SyncState {
    pub(crate) encoder: Encoder,
    pub(crate) decoder: Table,
    pub(crate) outstanding: Vec<(u64, u64)>,
    pub(crate) known: u64,
    pub(crate) fault: Option<SyncViolation>,
    pub(crate) clock: u64,
}

/// Complete encoder state and all caller state affecting future choices.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct SyncKey {
    encoder: EncoderSnapshot,
    decoder: TableSnapshot,
    outstanding: Vec<(u64, u64)>,
    known: u64,
    fault: Option<SyncViolation>,
}

impl StateKey for SyncState {
    type Key = SyncKey;
    type Clock = u64;
    fn key(&self) -> SyncKey {
        SyncKey {
            encoder: self.encoder.snapshot(),
            decoder: self.decoder.snapshot(),
            outstanding: self.outstanding.clone(),
            known: self.known,
            fault: self.fault.clone(),
        }
    }
    fn clock(&self) -> u64 {
        self.clock
    }
}

impl Model for Synchronization {
    type State = SyncState;
    type Choice = SyncCall;
    type Violation = SyncViolation;
    fn start(&self) -> SyncState {
        let mut encoder = Encoder::new(2 * ENTRY, 1024);
        let mut decoder = Table::new(2 * ENTRY);
        decoder
            .apply(encoder.set_capacity(2 * ENTRY).unwrap())
            .unwrap();
        encoder.mutate_sync(self.mutation);
        SyncState {
            encoder,
            decoder,
            outstanding: Vec::new(),
            known: 0,
            fault: None,
            clock: 0,
        }
    }
    fn choices(&self, s: &SyncState, out: &mut Vec<SyncCall>) {
        if s.encoder.table().insert_count() < 4 {
            out.push(SyncCall::Insert);
        }
        out.extend([0, 1, 2].map(SyncCall::Increment));
        for stream in [0, 4] {
            if s.outstanding.iter().any(|&(id, _)| id == stream) {
                out.push(SyncCall::Ack(stream));
                out.push(SyncCall::Cancel(stream));
            }
            if s.outstanding.len() < 3 {
                for index in s.encoder.table().first_index()..s.encoder.table().insert_count() {
                    out.push(SyncCall::Section { stream, index });
                }
            }
        }
    }
    fn apply(&self, s: &mut SyncState, call: SyncCall) {
        s.clock += 1;
        let before = s.encoder.snapshot();
        let result = match call {
            SyncCall::Insert => {
                let f = field(s.encoder.table().insert_count());
                let first = s.encoder.table().first_index();
                let full = s.encoder.table().len() == 2;
                let protected = first >= s.known || s.outstanding.iter().any(|&(_, i)| i == first);
                let result = s.encoder.insert(&f.name, &f.value);
                if result.is_ok() == (full && protected) {
                    s.fault = Some(SyncViolation::Result);
                }
                result.map(|(_, instruction)| {
                    if s.decoder.apply(instruction).is_err() {
                        s.fault = Some(SyncViolation::Result);
                    }
                })
            }
            SyncCall::Section { stream, index } => {
                let section = s.encoder.section(stream, &[field(index)]).unwrap();
                let bytes = section.to_bytes().unwrap();
                let (prefix, _) = SectionPrefix::parse(
                    &bytes,
                    s.encoder.table().max_entries(),
                    s.encoder.table().insert_count(),
                )
                .unwrap();
                let required = prefix.required_insert_count;
                if required > s.known {
                    s.fault = Some(SyncViolation::Blocking);
                }
                if required != 0 {
                    s.outstanding.push((stream, required - 1));
                }
                let expected_ack =
                    (required != 0).then_some(DecoderInstruction::SectionAck(stream));
                match qpack::decode_section(&s.decoder, stream, &bytes) {
                    Ok(SectionResult::Fields { fields, ack })
                        if fields == [field(index)] && ack == expected_ack => {}
                    _ => s.fault = Some(SyncViolation::Result),
                }
                Ok(())
            }
            SyncCall::Increment(n) => {
                let valid = n != 0 && s.known + n <= s.encoder.table().insert_count();
                let result = s
                    .encoder
                    .apply_instruction(DecoderInstruction::InsertCountIncrement(n));
                if result.is_ok() != valid {
                    s.fault = Some(SyncViolation::Result);
                }
                if valid {
                    s.known += n;
                }
                result
            }
            SyncCall::Ack(stream) => {
                let at = s
                    .outstanding
                    .iter()
                    .position(|&(id, _)| id == stream)
                    .unwrap();
                s.known = s.known.max(s.outstanding.remove(at).1 + 1);
                let result = s
                    .encoder
                    .apply_instruction(DecoderInstruction::SectionAck(stream));
                let expected: Vec<_> = s
                    .outstanding
                    .iter()
                    .map(|&(stream, index)| (stream, index + 1, index))
                    .collect();
                if s.encoder.snapshot().outstanding != expected {
                    s.fault = Some(SyncViolation::AcknowledgmentsOrdered);
                }
                result
            }
            SyncCall::Cancel(stream) => {
                s.outstanding.retain(|&(id, _)| id != stream);
                let known = s.encoder.known_received_count();
                let result = s
                    .encoder
                    .apply_instruction(DecoderInstruction::StreamCancel(stream));
                if s.encoder.known_received_count() != known {
                    s.fault = Some(SyncViolation::CancellationPreservesCount);
                }
                result
            }
        };
        if result.is_err() && before != s.encoder.snapshot() {
            s.fault = Some(SyncViolation::RejectedMutation);
        }
    }
    fn check(&self, s: &SyncState) -> Result<(), SyncViolation> {
        crate::qpack::sync(s)
    }
    fn settled(&self, _: &SyncState) -> bool {
        true
    }
}

/// The caller's feedback queue behavior.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Queue {
    /// Keep two instructions and deliver in order.
    Ordered,
    /// Reset discards acknowledgments that already updated the table.
    DropAcknowledgments,
    /// Deliver the newest instruction first.
    Reversed,
    /// Accept a third instruction instead of applying backpressure.
    Unbounded,
}

/// The standing feedback controls: each queue breaks one caller rule.
pub const FEEDBACK_CONTROLS: [(Queue, FeedbackViolation); 3] = [
    (Queue::DropAcknowledgments, FeedbackViolation::Accounting),
    (Queue::Reversed, FeedbackViolation::Accounting),
    (Queue::Unbounded, FeedbackViolation::PendingBound),
];

/// The real decoder with a selectable caller-owned feedback queue.
pub struct Feedback {
    /// The queue supplied by the caller.
    pub queue: Queue,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub(crate) enum Pending {
    Ack(u64),
    Increment(u64),
}
impl Pending {
    pub(crate) fn apply(self, count: u64) -> u64 {
        match self {
            Self::Ack(required) => count.max(required),
            Self::Increment(n) => count + n,
        }
    }
}

/// Actions around the decoder.
#[derive(Clone, Debug)]
pub enum FeedbackCall {
    /// Receive one insert.
    Insert,
    /// Decode a dynamic reference.
    Decode(u64),
    /// Take the decoder's accumulated increment.
    Increment,
    /// Deliver a queued instruction.
    Send,
    /// Abandon a stream after decoding.
    Cancel,
}

/// A feedback ownership contract failed.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum FeedbackViolation {
    /// Delivered and queued feedback do not bring the peer to the reported count.
    Accounting,
    /// The peer's count exceeds the inserts it was sent.
    KnownBound,
    /// More feedback values are queued than the bound allows.
    PendingBound,
    /// The decoder did not return the referenced field and its acknowledgment.
    Decode,
}

/// Decoder state with the caller's pending instructions and peer count.
pub struct FeedbackState {
    pub(crate) table: Table,
    pub(crate) pending: Vec<Pending>,
    pub(crate) known: u64,
    pub(crate) fault: Option<FeedbackViolation>,
    pub(crate) clock: u64,
}

/// Complete decoder and caller state.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct FeedbackKey {
    table: TableSnapshot,
    pending: Vec<Pending>,
    known: u64,
    fault: Option<FeedbackViolation>,
}
impl StateKey for FeedbackState {
    type Key = FeedbackKey;
    type Clock = u64;
    fn key(&self) -> FeedbackKey {
        FeedbackKey {
            table: self.table.snapshot(),
            pending: self.pending.clone(),
            known: self.known,
            fault: self.fault.clone(),
        }
    }
    fn clock(&self) -> u64 {
        self.clock
    }
}
impl Model for Feedback {
    type State = FeedbackState;
    type Choice = FeedbackCall;
    type Violation = FeedbackViolation;
    fn start(&self) -> FeedbackState {
        let mut table = Table::new(3 * ENTRY);
        table.set_capacity(3 * ENTRY).unwrap();
        FeedbackState {
            table,
            pending: Vec::new(),
            known: 0,
            fault: None,
            clock: 0,
        }
    }
    fn choices(&self, s: &FeedbackState, out: &mut Vec<FeedbackCall>) {
        if s.table.insert_count() < 3 {
            out.push(FeedbackCall::Insert);
        }
        let limit = if self.queue == Queue::Unbounded {
            PENDING + 1
        } else {
            PENDING
        };
        if s.pending.len() < limit {
            out.extend((1..=s.table.insert_count()).map(FeedbackCall::Decode));
            if s.table.snapshot().reported < s.table.insert_count() {
                out.push(FeedbackCall::Increment);
            }
        }
        if !s.pending.is_empty() {
            out.push(FeedbackCall::Send);
        }
        if self.queue == Queue::DropAcknowledgments
            && s.pending.iter().any(|p| matches!(p, Pending::Ack(_)))
        {
            out.push(FeedbackCall::Cancel);
        }
    }
    fn apply(&self, s: &mut FeedbackState, call: FeedbackCall) {
        s.clock += 1;
        match call {
            FeedbackCall::Insert => {
                let f = field(s.table.insert_count());
                s.table.insert(f.name, f.value).unwrap();
            }
            FeedbackCall::Decode(required) => {
                let section = FieldSection {
                    prefix: SectionPrefix {
                        required_insert_count: required,
                        base: required,
                    }
                    .encoded(s.table.max_entries())
                    .unwrap(),
                    representations: vec![Representation::Indexed {
                        static_table: false,
                        index: 0,
                    }],
                };
                match qpack::decode_section(&s.table, 0, &section.to_bytes().unwrap()) {
                    Ok(SectionResult::Fields {
                        fields,
                        ack: Some(DecoderInstruction::SectionAck(0)),
                    }) if fields == [field(required - 1)] => s.pending.push(Pending::Ack(required)),
                    _ => s.fault = Some(FeedbackViolation::Decode),
                }
            }
            FeedbackCall::Increment => {
                if let Some(DecoderInstruction::InsertCountIncrement(n)) = s.table.take_increment()
                {
                    s.pending.push(Pending::Increment(n));
                } else {
                    s.fault = Some(FeedbackViolation::Accounting);
                }
            }
            FeedbackCall::Send => {
                let at = if self.queue == Queue::Reversed {
                    s.pending.len() - 1
                } else {
                    0
                };
                s.known = s.pending.remove(at).apply(s.known);
            }
            FeedbackCall::Cancel => s.pending.retain(|p| !matches!(p, Pending::Ack(_))),
        }
    }
    fn check(&self, s: &FeedbackState) -> Result<(), FeedbackViolation> {
        crate::qpack::feedback(s)
    }
    fn settled(&self, _: &FeedbackState) -> bool {
        true
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Bounds, Verdict, explore, replay};

    const BOUNDS: Bounds = Bounds {
        states: 200_000,
        depth: 10_000,
    };

    #[test]
    fn encoder_synchronization_holds() {
        let report = explore(&Synchronization::default(), BOUNDS);
        assert!(matches!(report.verdict, Verdict::Holds), "{report}");
    }

    #[test]
    fn production_sync_mutations_break_their_contracts() {
        for (mutation, expected) in SYNC_CONTROLS {
            let model = Synchronization { mutation };
            let report = explore(&model, BOUNDS);
            let Verdict::Violated { path, violation } = &report.verdict else {
                panic!("{report}");
            };
            assert_eq!(violation, &expected, "{report}");
            assert_eq!(model.check(&replay(&model, path)), Err(expected));
        }
    }

    #[test]
    fn ordered_feedback_accounts_for_every_reported_insert() {
        let report = explore(
            &Feedback {
                queue: Queue::Ordered,
            },
            BOUNDS,
        );
        assert!(matches!(report.verdict, Verdict::Holds), "{report}");
    }

    #[test]
    fn caller_queue_controls_break_their_contracts() {
        for (queue, expected) in FEEDBACK_CONTROLS {
            let model = Feedback { queue };
            let report = explore(&model, BOUNDS);
            let Verdict::Violated { path, violation } = &report.verdict else {
                panic!("{report}");
            };
            assert_eq!(violation, &expected);
            assert_eq!(model.check(&replay(&model, path)), Err(expected));
        }
    }
}
