//! Caller-owned blocked sections, measured through the real allocator.
//!
//! The caller pays for descriptor capacity, temporary input and its copy,
//! retained bodies, and feedback storage. Boundary fixtures use the production
//! limits; subsequent admissions, cancellation, and feedback are explored in
//! every order. This is the generic storage contract, not the HTTP/3 server.

use std::collections::{BTreeSet, VecDeque};

use fictionet::stdlib::protocols::qpack::{
    self, BlockedSection, BlockedSectionState, BlockedSections, BlockedSectionsState,
    DecoderInstruction, SectionResult, Table,
};
use fictionet_buf::{Budget, Charge};

use crate::{Model, StateKey, alloc};

const BODY: usize = qpack::MAX_SECTION_BYTES - 2;
const SLOTS: usize = (2 * qpack::MAX_BLOCKED_SECTIONS + 8) * size_of::<BlockedSection>();
const OUTPUT: usize = 4 * size_of::<DecoderInstruction>();
const SCRATCH: usize = 4096;
const LIMIT: usize = SLOTS + qpack::MAX_BLOCKED_BYTES + OUTPUT;

/// A caller implementation, including deliberately wrong ownership choices.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Caller {
    /// Reserves before allocation and respects every admission limit.
    Bounded,
    /// Reserves descriptor storage after allocating it.
    LateReservation,
    /// Never pays for descriptor storage.
    UnpaidSlots,
    /// Releases scratch without acquiring the retained body's charge.
    UnpaidCopy,
    /// Retains a body refused by the byte limit.
    UnboundedBytes,
    /// Retains a section refused by the descriptor limit.
    UnboundedSections,
    /// Retains a section refused by the negotiated stream limit.
    UnboundedStreams,
    /// Queues feedback beyond its two-value limit.
    UnboundedOutput,
}

/// A boundary reached through ordinary decoding and admission calls.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Boundary {
    /// Empty storage, with descriptor capacity retained after cancellation.
    Empty,
    /// The production byte limit, all on one stream.
    Bytes,
    /// The production section limit, with empty bodies on one stream.
    Sections,
}

/// The finite environment and the caller it drives.
pub struct Storage {
    pub caller: Caller,
    pub boundary: Boundary,
    /// Calls after constructing the boundary, including refused calls.
    pub calls: u8,
}

#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Choice {
    Block { stream: u64, bytes: usize },
    Cancel(u64),
    Feedback,
    Drain,
}

/// The names correspond to the storage contract's independent properties.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Violation {
    StoragePaid,
    StorageTracked,
    BodiesBounded,
    SectionsBounded,
    StreamsBounded,
    FeedbackBounded,
    StorageBounded,
}

pub struct State {
    sections: BlockedSections,
    refused: Vec<BlockedSection>,
    output: VecDeque<DecoderInstruction>,
    budget: Budget,
    slots: Charge,
    bodies: Charge,
    feedback: Charge,
    owner: alloc::Owner,
    live: i128,
    fault: Option<Violation>,
    made: u8,
}

/// Every retained field and allocation capacity participates in equality.
/// The budget has no waiters or refusals: all its fixed-size reservations fit.
/// Its three charges and count therefore describe all mutable budget state.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Key {
    sections: BlockedSectionsState,
    refused: Vec<BlockedSectionState>,
    refused_capacity: usize,
    output: Vec<DecoderInstruction>,
    output_capacity: usize,
    paid: usize,
    slots: usize,
    bodies: usize,
    feedback: usize,
    live: i128,
    fault: Option<Violation>,
    made: u8,
}

impl StateKey for State {
    type Key = Key;
    type Clock = u8;

    fn key(&self) -> Key {
        Key {
            sections: self.sections.state(),
            refused: self.refused.iter().map(BlockedSection::state).collect(),
            refused_capacity: self.refused.capacity(),
            output: self.output.iter().copied().collect(),
            output_capacity: self.output.capacity(),
            paid: self.budget.used(),
            slots: self.slots.bytes(),
            bodies: self.bodies.bytes(),
            feedback: self.feedback.bytes(),
            live: self.live,
            fault: self.fault,
            made: self.made,
        }
    }

    fn clock(&self) -> u8 {
        self.made
    }
}

impl State {
    fn measured<T>(&mut self, operation: impl FnOnce(&mut Self) -> T) -> T {
        let paid = self.budget.used();
        let before = self.live;
        let (result, stats, delta) = alloc::measuring_moving_as(self.owner, || operation(self));
        if before + stats.peak_live_bytes as i128 > paid as i128 {
            self.fault.get_or_insert(Violation::StoragePaid);
        }
        self.live += delta;
        result
    }

    fn after_release(&mut self) {
        if self.live > self.budget.used() as i128 {
            self.fault.get_or_insert(Violation::StoragePaid);
        }
    }

    fn body_bytes(&self) -> usize {
        self.sections.buffered()
            + self
                .refused
                .iter()
                .map(BlockedSection::buffered)
                .sum::<usize>()
    }

    fn body_capacity(&self) -> usize {
        self.sections
            .state()
            .sections
            .iter()
            .map(|section| section.body_capacity)
            .sum::<usize>()
            + self.refused.iter().map(BlockedSection::held).sum::<usize>()
    }

    fn block(&mut self, caller: Caller, stream: u64, bytes: usize) {
        let scratch = self.budget.charge(2 * (bytes + 2) + SCRATCH).unwrap();
        let section = self.measured(|_| {
            let mut input = vec![0; bytes + 2];
            // Required Insert Count one, Base one, with no inserts received.
            input[0] = 2;
            let SectionResult::Blocked(section) =
                qpack::decode_section(&Table::new(128), stream, &input).unwrap()
            else {
                panic!("the section requires an insert");
            };
            section
        });
        let paid_bodies = self.bodies.bytes();
        if caller != Caller::UnpaidCopy {
            assert!(self.bodies.grow_to(paid_bodies + section.held()));
        }
        let unbounded_stream = if caller == Caller::UnboundedStreams {
            let snapshot = self.sections.state();
            let streams: BTreeSet<_> = snapshot.sections.iter().map(|s| s.stream).collect();
            !streams.contains(&stream) && streams.len() >= 2
        } else {
            false
        };
        let retained = self.measured(|state| {
            if let Err(section) = state.sections.push(section) {
                let keep = match caller {
                    Caller::UnboundedBytes => {
                        state.body_bytes() + section.buffered() > qpack::MAX_BLOCKED_BYTES
                    }
                    Caller::UnboundedSections => {
                        state.sections.len() >= qpack::MAX_BLOCKED_SECTIONS
                    }
                    Caller::UnboundedStreams => unbounded_stream,
                    _ => false,
                };
                if keep {
                    state.refused.push(section);
                }
                keep
            } else {
                true
            }
        });
        if !retained {
            self.bodies.shrink_to(paid_bodies);
        }
        drop(scratch);
        self.after_release();
    }
}

impl Model for Storage {
    type State = State;
    type Choice = Choice;
    type Violation = Violation;

    fn start(&self) -> State {
        // The extra room admits a deliberately wrong caller too, so the
        // property reports its mistake rather than budget refusal hiding it.
        let budget = Budget::new(LIMIT + 4 * BODY + 2 * SCRATCH);
        let mut state = State {
            sections: BlockedSections::new(2),
            refused: Vec::new(),
            output: VecDeque::new(),
            slots: Charge::nothing(&budget),
            bodies: Charge::nothing(&budget),
            feedback: Charge::nothing(&budget),
            budget,
            owner: alloc::Owner::new(),
            live: 0,
            fault: None,
            made: 0,
        };
        if !matches!(self.caller, Caller::LateReservation | Caller::UnpaidSlots) {
            assert!(state.slots.grow_to(SLOTS));
        }
        state.measured(|state| {
            let table = Table::new(128);
            let SectionResult::Blocked(section) =
                qpack::decode_section(&table, 0, &[2, 0]).unwrap()
            else {
                unreachable!()
            };
            state.sections.push(section).unwrap();
            state.sections.cancel(&table, 0);
        });
        if self.caller == Caller::LateReservation {
            assert!(state.slots.grow_to(SLOTS));
        }
        match self.boundary {
            Boundary::Empty => {}
            Boundary::Bytes => {
                let mut left = qpack::MAX_BLOCKED_BYTES;
                while left > 0 {
                    let bytes = left.min(BODY);
                    state.block(self.caller, 0, bytes);
                    left -= bytes;
                }
            }
            Boundary::Sections => {
                for _ in 0..qpack::MAX_BLOCKED_SECTIONS {
                    state.block(self.caller, 0, 0);
                }
            }
        }
        state
    }

    fn choices(&self, state: &State, out: &mut Vec<Choice>) {
        if state.made >= self.calls || state.fault.is_some() {
            return;
        }
        for stream in [0, 4, 8] {
            for bytes in [0, 1, BODY] {
                out.push(Choice::Block { stream, bytes });
            }
            out.push(Choice::Cancel(stream));
        }
        out.push(Choice::Feedback);
        out.push(Choice::Drain);
    }

    fn apply(&self, state: &mut State, choice: Choice) {
        state.made += 1;
        match choice {
            Choice::Block { stream, bytes } => state.block(self.caller, stream, bytes),
            Choice::Cancel(stream) => {
                state.measured(|state| {
                    state.sections.cancel(&Table::new(128), stream);
                    state
                        .refused
                        .retain(|section| section.stream_id() != stream);
                });
                if self.caller != Caller::UnpaidCopy {
                    state.bodies.shrink_to(state.body_capacity());
                }
                state.after_release();
            }
            Choice::Feedback => {
                if state.output.len() < 2 || self.caller == Caller::UnboundedOutput {
                    assert!(state.feedback.grow_to(OUTPUT));
                    state.measured(|state| {
                        state.output.push_back(DecoderInstruction::StreamCancel(0))
                    });
                }
            }
            Choice::Drain => {
                state.measured(|state| state.output.pop_front());
            }
        }
    }

    fn check(&self, state: &State) -> Result<(), Violation> {
        if let Some(fault) = state.fault {
            return Err(fault);
        }
        let sections = state.sections.state();
        let bodies = state.body_bytes();
        if bodies > qpack::MAX_BLOCKED_BYTES {
            return Err(Violation::BodiesBounded);
        }
        if sections.sections.len() + state.refused.len() > qpack::MAX_BLOCKED_SECTIONS {
            return Err(Violation::SectionsBounded);
        }
        let streams: BTreeSet<_> = sections
            .sections
            .iter()
            .map(|s| s.stream)
            .chain(state.refused.iter().map(BlockedSection::stream_id))
            .collect();
        if streams.len() > 2 {
            return Err(Violation::StreamsBounded);
        }
        if state.output.len() > 2 {
            return Err(Violation::FeedbackBounded);
        }
        let resident = sections.capacity * size_of::<BlockedSection>()
            + sections
                .sections
                .iter()
                .map(|s| s.body_capacity)
                .sum::<usize>()
            + state.refused.capacity() * size_of::<BlockedSection>()
            + state
                .refused
                .iter()
                .map(BlockedSection::held)
                .sum::<usize>()
            + state.output.capacity() * size_of::<DecoderInstruction>();
        if sections.bytes
            != sections
                .sections
                .iter()
                .map(|s| s.body.len())
                .sum::<usize>()
            || state.live != resident as i128
            || state.budget.used()
                != state.slots.bytes() + state.bodies.bytes() + state.feedback.bytes()
        {
            return Err(Violation::StorageTracked);
        }
        if state.budget.used() > LIMIT {
            return Err(Violation::StorageBounded);
        }
        Ok(())
    }

    fn settled(&self, _: &State) -> bool {
        true
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Bounds, Verdict, explore, replay};

    const BOUNDS: Bounds = Bounds {
        states: 10_000,
        depth: 8,
    };

    #[test]
    fn storage_at_each_boundary_is_paid_tracked_and_bounded() {
        for boundary in [Boundary::Empty, Boundary::Bytes, Boundary::Sections] {
            let model = Storage {
                caller: Caller::Bounded,
                boundary,
                calls: if boundary == Boundary::Empty { 3 } else { 2 },
            };
            let report = explore(&model, BOUNDS);
            assert!(
                matches!(report.verdict, Verdict::Holds),
                "{boundary:?}: {report}"
            );
        }
    }

    #[test]
    fn wrong_callers_break_their_storage_contract() {
        for (caller, boundary, calls, expected) in [
            (
                Caller::LateReservation,
                Boundary::Empty,
                1,
                Violation::StoragePaid,
            ),
            (
                Caller::UnpaidSlots,
                Boundary::Empty,
                1,
                Violation::StoragePaid,
            ),
            (
                Caller::UnpaidCopy,
                Boundary::Empty,
                1,
                Violation::StoragePaid,
            ),
            (
                Caller::UnboundedBytes,
                Boundary::Bytes,
                1,
                Violation::BodiesBounded,
            ),
            (
                Caller::UnboundedSections,
                Boundary::Sections,
                1,
                Violation::SectionsBounded,
            ),
            (
                Caller::UnboundedStreams,
                Boundary::Empty,
                3,
                Violation::StreamsBounded,
            ),
            (
                Caller::UnboundedOutput,
                Boundary::Empty,
                3,
                Violation::FeedbackBounded,
            ),
        ] {
            let model = Storage {
                caller,
                boundary,
                calls,
            };
            let report = explore(&model, BOUNDS);
            let Verdict::Violated { path, violation } = &report.verdict else {
                panic!("{caller:?}: {report}")
            };
            assert_eq!(*violation, expected, "{caller:?}: {report}");
            assert_eq!(model.check(&replay(&model, path)), Err(expected));
        }
    }
}
