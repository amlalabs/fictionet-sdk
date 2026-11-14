//! QPACK decoder feedback through the HTTP/3 server's own feedback slot
//! and the real decoder table.
//!
//! The server holds at most one decoder instruction to send. Request
//! streams and the peer's encoder stream pause while it waits, and so does
//! a reset stream's cancellation. The exploration offers a call only when
//! the server's slot lets that stream proceed, as the server's read and
//! reset paths ask it. The peer is an independent encoder's view of the
//! instructions it receives: acknowledgments per stream in order,
//! cancellations, and increments. Three inserts and two request streams
//! with up to two sections each (headers and trailers) bound the domain.

use fictionet::stdlib::codec::Wire;
use fictionet::stdlib::protocols::qpack::{
    self, DecoderInstruction, FieldSection, Representation, SectionPrefix, SectionResult, Table,
    TableSnapshot,
};
use fictionet::stdlib::web::httpd::http3_explore::Feedback as Slot;
pub use fictionet::stdlib::web::httpd::http3_explore::FeedbackMutation;
use fictionet_buf::Budget;

use crate::qpack_sync::{ENTRY, field};
use crate::{Model, StateKey};

const INSERTS: u64 = 3;
const STREAMS: [u64; 2] = [0, 4];
const SECTIONS: u8 = 2;

/// The standing controls: each disables one rule of the server's slot,
/// and the exploration must find a state that breaks the property beside it.
pub const CONTROLS: [(FeedbackMutation, FeedbackViolation); 2] = [
    (FeedbackMutation::Ungated, FeedbackViolation::PendingBound),
    (
        FeedbackMutation::CancelUngated,
        FeedbackViolation::PendingBound,
    ),
];

/// The server's feedback slot around the real decoder table.
pub struct Feedback {
    /// The slot rule disabled for a standing control.
    pub mutation: FeedbackMutation,
}

/// A step of the connection around the decoder.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum FeedbackCall {
    /// The peer's encoder stream delivers the next insert.
    Insert,
    /// A request stream delivers a section referring to entry `required - 1`.
    Decode { stream: u64, required: u64 },
    /// The peer resets a request stream, and the server cancels it.
    Reset(u64),
    /// The decoder stream sends the waiting instruction to the peer.
    Send,
}

/// A feedback property that failed.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum FeedbackViolation {
    /// The waiting and delivered feedback do not bring the peer to the
    /// count the decoder reported.
    Accounting,
    /// The peer's count exceeds the inserts it made.
    KnownBound,
    /// The server made a second instruction while one was waiting.
    PendingBound,
    /// The decoder did not return the referenced field and its acknowledgment,
    /// or the slot held bytes that are not one decoder instruction.
    Decode,
}

/// The encoder's view of what the decoder has received.
#[derive(Clone, Debug, Default, PartialEq, Eq, Hash)]
pub(crate) struct Peer {
    /// The known received count.
    pub(crate) known: u64,
    /// Sections awaiting acknowledgment, as (stream, required insert count).
    outstanding: Vec<(u64, u64)>,
}

impl Peer {
    /// Applies one instruction as an encoder does.
    pub(crate) fn apply(
        &mut self,
        instruction: DecoderInstruction,
    ) -> Result<(), FeedbackViolation> {
        match instruction {
            DecoderInstruction::SectionAck(stream) => {
                let at = self
                    .outstanding
                    .iter()
                    .position(|&(s, _)| s == stream)
                    .ok_or(FeedbackViolation::Accounting)?;
                let (_, required) = self.outstanding.remove(at);
                self.known = self.known.max(required);
            }
            DecoderInstruction::StreamCancel(stream) => {
                self.outstanding.retain(|&(s, _)| s != stream)
            }
            DecoderInstruction::InsertCountIncrement(n) => self.known += n,
        }
        Ok(())
    }
}

/// A request stream as the server sees it.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
struct Stream {
    sections: u8,
    reset: bool,
}

/// The decoder table, the server's slot, and the peer.
pub struct FeedbackState {
    pub(crate) table: Table,
    slot: Slot,
    budget: Budget,
    /// The waiting instruction as the peer will read it.
    pub(crate) waiting: Option<DecoderInstruction>,
    pub(crate) peer: Peer,
    streams: [Stream; 2],
    pub(crate) fault: Option<FeedbackViolation>,
    clock: u64,
}

/// Complete decoder, slot and peer state.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct FeedbackKey {
    table: TableSnapshot,
    slot: Option<Vec<u8>>,
    peer: Peer,
    streams: [Stream; 2],
    fault: Option<FeedbackViolation>,
}

impl StateKey for FeedbackState {
    type Key = FeedbackKey;
    type Clock = u64;
    fn key(&self) -> FeedbackKey {
        FeedbackKey {
            table: self.table.snapshot(),
            slot: self.slot.key(),
            peer: self.peer.clone(),
            streams: self.streams,
            fault: self.fault.clone(),
        }
    }
    fn clock(&self) -> u64 {
        self.clock
    }
}

impl FeedbackState {
    /// Holds an instruction as the server does. A second one while one
    /// waits is the violation; the server would stop on it.
    fn hold(&mut self, instruction: DecoderInstruction) {
        if self.slot.is_some() {
            self.fault = Some(FeedbackViolation::PendingBound);
            return;
        }
        assert!(self.slot.hold(&self.budget, instruction));
        let bytes = self.slot.key().expect("the slot holds the instruction");
        match DecoderInstruction::parse(&bytes) {
            Ok(read) => self.waiting = Some(read),
            Err(_) => self.fault = Some(FeedbackViolation::Decode),
        }
    }
}

impl Model for Feedback {
    type State = FeedbackState;
    type Choice = FeedbackCall;
    type Violation = FeedbackViolation;
    fn start(&self) -> FeedbackState {
        let mut table = Table::new(INSERTS * ENTRY);
        table.set_capacity(INSERTS * ENTRY).unwrap();
        FeedbackState {
            table,
            slot: Slot::new(self.mutation),
            budget: Budget::new(1 << 20),
            waiting: None,
            peer: Peer::default(),
            streams: [Stream::default(); 2],
            fault: None,
            clock: 0,
        }
    }
    fn choices(&self, s: &FeedbackState, out: &mut Vec<FeedbackCall>) {
        if !s.slot.waiting() {
            if s.table.insert_count() < INSERTS {
                out.push(FeedbackCall::Insert);
            }
            for (&stream, state) in STREAMS.iter().zip(&s.streams) {
                if !state.reset && state.sections < SECTIONS {
                    out.extend(
                        (1..=s.table.insert_count())
                            .map(|required| FeedbackCall::Decode { stream, required }),
                    );
                }
            }
        }
        if !s.slot.cancel_waits() {
            for (&stream, state) in STREAMS.iter().zip(&s.streams) {
                if !state.reset && state.sections > 0 {
                    out.push(FeedbackCall::Reset(stream));
                }
            }
        }
        if s.slot.is_some() {
            out.push(FeedbackCall::Send);
        }
    }
    fn apply(&self, s: &mut FeedbackState, call: FeedbackCall) {
        s.clock += 1;
        match call {
            FeedbackCall::Insert => {
                let f = field(s.table.insert_count());
                s.table.insert(f.name, f.value).unwrap();
                if let Some(increment) = s.table.take_increment() {
                    s.hold(increment);
                }
            }
            FeedbackCall::Decode { stream, required } => {
                let at = STREAMS.iter().position(|&id| id == stream).unwrap();
                s.streams[at].sections += 1;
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
                s.peer.outstanding.push((stream, required));
                match qpack::decode_section(&s.table, stream, &section.to_bytes().unwrap()) {
                    Ok(SectionResult::Fields {
                        fields,
                        ack: Some(ack @ DecoderInstruction::SectionAck(acked)),
                    }) if fields == [field(required - 1)] && acked == stream => s.hold(ack),
                    _ => s.fault = Some(FeedbackViolation::Decode),
                }
            }
            FeedbackCall::Reset(stream) => {
                let at = STREAMS.iter().position(|&id| id == stream).unwrap();
                s.streams[at].reset = true;
                s.hold(DecoderInstruction::StreamCancel(stream));
            }
            FeedbackCall::Send => {
                s.slot.take();
                let instruction = s.waiting.take().expect("an instruction was waiting");
                if let Err(fault) = s.peer.apply(instruction) {
                    s.fault = Some(fault);
                }
            }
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
    fn server_feedback_accounts_for_every_reported_insert() {
        let report = explore(
            &Feedback {
                mutation: FeedbackMutation::None,
            },
            BOUNDS,
        );
        assert!(matches!(report.verdict, Verdict::Holds), "{report}");
    }

    #[test]
    fn disabled_slot_rules_break_their_contracts() {
        for (mutation, expected) in CONTROLS {
            let model = Feedback { mutation };
            let report = explore(&model, BOUNDS);
            let Verdict::Violated { path, violation } = &report.verdict else {
                panic!("{mutation:?}: {report}");
            };
            assert_eq!(violation, &expected, "{mutation:?}: {report}");
            assert_eq!(model.check(&replay(&model, path)), Err(expected));
        }
    }
}
