//! Closed exploration of the blocked-section store and its caller's
//! ownership: the production admission guards in `BlockedSections::push`,
//! and the charges a caller takes for descriptors, bodies and feedback.

use crate::{Model, StateKey, alloc};
use fictionet::stdlib::protocols::qpack::{
    self, BlockedAdmission, BlockedLimits, BlockedSection, BlockedSections, BlockedSectionsState,
    DecoderInstruction, SectionResult, Table,
};
use fictionet_buf::{Budget, Charge};
use std::collections::VecDeque;

/// Body bytes the store admits.
pub(crate) const BYTES: usize = 4;
/// Sections the store admits.
pub(crate) const SECTIONS: usize = 3;
/// Distinct streams the store admits.
pub(crate) const STREAMS: usize = 2;
/// Feedback values the caller queues.
pub(crate) const FEEDBACK: usize = 2;
pub(crate) const SLOTS: usize = 4 * size_of::<BlockedSection>();
pub(crate) const OUTPUT: usize = 4 * size_of::<DecoderInstruction>();
pub(crate) const LIMIT: usize = SLOTS + BYTES + OUTPUT;
const SCRATCH: usize = 4096;

/// The caller around the store, correct or with one rule broken.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Caller {
    /// Every guard and charge in place.
    Bounded,
    /// Allocates descriptor slots before charging for them.
    LateReservation,
    /// Never charges for descriptor slots.
    UnpaidSlots,
    /// Releases scratch without charging for the retained body.
    UnpaidCopy,
    /// The store's byte guard is disabled.
    UnboundedBytes,
    /// The store's section guard is disabled.
    UnboundedSections,
    /// The store's stream guard is disabled.
    UnboundedStreams,
    /// Queues feedback past its bound.
    UnboundedOutput,
}

/// The standing controls: each caller breaks one rule, and the exploration
/// must find a state that breaks the property beside it.
pub const CONTROLS: [(Caller, Violation); 7] = [
    (Caller::LateReservation, Violation::StoragePaid),
    (Caller::UnpaidSlots, Violation::StoragePaid),
    (Caller::UnpaidCopy, Violation::StoragePaid),
    (Caller::UnboundedBytes, Violation::BodiesBounded),
    (Caller::UnboundedSections, Violation::SectionsBounded),
    (Caller::UnboundedStreams, Violation::StreamsBounded),
    (Caller::UnboundedOutput, Violation::FeedbackBounded),
];

/// Every ordering of blocked sections, cancellations and feedback.
pub struct Storage {
    /// The caller under test.
    pub caller: Caller,
}

/// A call on the store or the feedback queue.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Choice {
    /// Decode a blocked section of this body size on this stream.
    Block { stream: u64, bytes: usize },
    /// Cancel the stream's sections.
    Cancel(u64),
    /// Queue one feedback value.
    Feedback,
    /// Send the oldest feedback value.
    Drain,
}

/// A storage property that failed.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Violation {
    /// An allocation peak exceeded the charges held at that moment.
    StoragePaid,
    /// Measured allocations or charges differ from what the owners hold.
    StorageTracked,
    /// Retained bodies exceeded the byte limit.
    BodiesBounded,
    /// Retained sections exceeded the section limit.
    SectionsBounded,
    /// Sections were retained for too many streams.
    StreamsBounded,
    /// Queued feedback exceeded its bound.
    FeedbackBounded,
    /// Persistent charges exceeded their allowances.
    StorageBounded,
}

/// The store, the caller's feedback queue and charges, and measured
/// allocation.
pub struct State {
    pub(crate) sections: BlockedSections,
    pub(crate) output: VecDeque<DecoderInstruction>,
    pub(crate) budget: Budget,
    pub(crate) slots: Charge,
    pub(crate) bodies: Charge,
    pub(crate) feedback: Charge,
    owner: alloc::Owner,
    pub(crate) live: i128,
    pub(crate) fault: Option<Violation>,
    turns: u64,
}

/// Allocation capacities and charges are state; path length is not.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Key {
    sections: BlockedSectionsState,
    output: Vec<DecoderInstruction>,
    output_capacity: usize,
    paid: usize,
    slots: usize,
    bodies: usize,
    feedback: usize,
    live: i128,
    fault: Option<Violation>,
}
impl StateKey for State {
    type Key = Key;
    type Clock = u64;
    fn key(&self) -> Key {
        Key {
            sections: self.sections.state(),
            output: self.output.iter().copied().collect(),
            output_capacity: self.output.capacity(),
            paid: self.budget.used(),
            slots: self.slots.bytes(),
            bodies: self.bodies.bytes(),
            feedback: self.feedback.bytes(),
            live: self.live,
            fault: self.fault,
        }
    }
    fn clock(&self) -> u64 {
        self.turns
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
    fn block(&mut self, caller: Caller, stream: u64, bytes: usize) {
        let scratch = self.budget.charge(2 * (bytes + 2) + SCRATCH).unwrap();
        let section = self.measured(|_| blocked(stream, bytes));
        let paid_bodies = self.bodies.bytes();
        if caller != Caller::UnpaidCopy {
            assert!(self.bodies.grow_to(paid_bodies + section.held()));
        }
        let retained = self.measured(|state| state.sections.push(section).is_ok());
        if !retained {
            self.bodies.shrink_to(paid_bodies);
        }
        drop(scratch);
        self.after_release();
    }
}
fn blocked(stream: u64, bytes: usize) -> BlockedSection {
    let mut input = vec![0; bytes + 2];
    input[0] = 2;
    let SectionResult::Blocked(section) =
        qpack::decode_section(&Table::new(128), stream, &input).unwrap()
    else {
        panic!("the section requires an insert");
    };
    section
}
impl Model for Storage {
    type State = State;
    type Choice = Choice;
    type Violation = Violation;
    fn start(&self) -> State {
        let budget = Budget::new(LIMIT + 2 * SCRATCH);
        let mut sections = BlockedSections::new(STREAMS);
        sections.exploration_limits(BlockedLimits {
            bytes: BYTES,
            sections: SECTIONS,
            admission: match self.caller {
                Caller::UnboundedBytes => BlockedAdmission::Bytes,
                Caller::UnboundedSections => BlockedAdmission::Sections,
                Caller::UnboundedStreams => BlockedAdmission::Streams,
                _ => BlockedAdmission::Bounded,
            },
        });
        let mut state = State {
            sections,
            output: VecDeque::new(),
            slots: Charge::nothing(&budget),
            bodies: Charge::nothing(&budget),
            feedback: Charge::nothing(&budget),
            budget,
            owner: alloc::Owner::new(),
            live: 0,
            fault: None,
            turns: 0,
        };
        if !matches!(self.caller, Caller::LateReservation | Caller::UnpaidSlots) {
            assert!(state.slots.grow_to(SLOTS));
        }
        state.measured(|state| {
            let SectionResult::Blocked(section) =
                qpack::decode_section(&Table::new(128), 0, &[2, 0]).unwrap()
            else {
                unreachable!()
            };
            state.sections.push(section).unwrap();
            state.sections.cancel(&Table::new(128), 0);
        });
        if self.caller == Caller::LateReservation {
            assert!(state.slots.grow_to(SLOTS));
        }
        state
    }
    fn choices(&self, state: &State, out: &mut Vec<Choice>) {
        for stream in [0, 4, 8] {
            for bytes in 0..=2 {
                out.push(Choice::Block { stream, bytes });
            }
            out.push(Choice::Cancel(stream));
        }
        if state.output.len() <= FEEDBACK {
            out.push(Choice::Feedback);
        }
        out.push(Choice::Drain);
    }
    fn apply(&self, state: &mut State, choice: Choice) {
        state.turns += 1;
        match choice {
            Choice::Block { stream, bytes } => state.block(self.caller, stream, bytes),
            Choice::Cancel(stream) => {
                state.measured(|state| state.sections.cancel(&Table::new(128), stream));
                if self.caller != Caller::UnpaidCopy {
                    state.bodies.shrink_to(
                        state
                            .sections
                            .state()
                            .sections
                            .iter()
                            .map(|s| s.body_capacity)
                            .sum(),
                    );
                }
                state.after_release();
            }
            Choice::Feedback => {
                if state.output.len() < FEEDBACK || self.caller == Caller::UnboundedOutput {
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
        crate::qpack::storage(state)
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
        states: 20_000,
        depth: 20_000,
    };

    /// A state as the old model saw it: (stream, body bytes) per section,
    /// and the number of queued feedback values.
    type OldState = (Vec<(u64, usize)>, usize);

    /// The storage exploration, recording the old model's view of each
    /// state it checks.
    struct Reached<'a> {
        storage: &'a Storage,
        seen: std::cell::RefCell<std::collections::BTreeSet<OldState>>,
    }
    impl Model for Reached<'_> {
        type State = State;
        type Choice = Choice;
        type Violation = Violation;
        fn start(&self) -> State {
            self.storage.start()
        }
        fn choices(&self, state: &State, out: &mut Vec<Choice>) {
            self.storage.choices(state, out)
        }
        fn apply(&self, state: &mut State, choice: Choice) {
            self.storage.apply(state, choice)
        }
        fn check(&self, state: &State) -> Result<(), Violation> {
            let sections = state.sections.state().sections;
            self.seen.borrow_mut().insert((
                sections.iter().map(|s| (s.stream, s.body.len())).collect(),
                state.output.len(),
            ));
            self.storage.check(state)
        }
        fn settled(&self, state: &State) -> bool {
            self.storage.settled(state)
        }
    }

    /// The old model's allocated states are every sequence of at most
    /// three sections, from at most two of the three streams, with at most
    /// four body bytes, beside zero to two feedback values. The exploration
    /// reaches each of them.
    #[test]
    fn storage_reaches_every_state_of_the_old_domain() {
        let reached = Reached {
            storage: &Storage {
                caller: Caller::Bounded,
            },
            seen: Default::default(),
        };
        assert!(matches!(explore(&reached, BOUNDS).verdict, Verdict::Holds));
        let mut domain = std::collections::BTreeSet::new();
        let mut frontier = vec![Vec::new()];
        while let Some(sections) = frontier.pop() {
            for output in 0..=FEEDBACK {
                domain.insert((sections.clone(), output));
            }
            if sections.len() == SECTIONS {
                continue;
            }
            for stream in [0, 4, 8] {
                for bytes in 0..=2 {
                    let mut next: Vec<(u64, usize)> = sections.clone();
                    next.push((stream, bytes));
                    let streams: std::collections::BTreeSet<_> =
                        next.iter().map(|&(s, _)| s).collect();
                    if next.iter().map(|&(_, b)| b).sum::<usize>() <= BYTES
                        && streams.len() <= STREAMS
                    {
                        frontier.push(next);
                    }
                }
            }
        }
        let seen = reached.seen.into_inner();
        let missing: Vec<_> = domain.difference(&seen).collect();
        assert!(missing.is_empty(), "unreached: {missing:?}");
    }

    #[test]
    fn storage_graph_is_paid_tracked_and_bounded() {
        let report = explore(
            &Storage {
                caller: Caller::Bounded,
            },
            BOUNDS,
        );
        assert!(matches!(report.verdict, Verdict::Holds), "{report}");
    }
    #[test]
    fn disabled_guards_and_wrong_owners_break_storage() {
        for (caller, expected) in CONTROLS {
            let model = Storage { caller };
            let report = explore(&model, BOUNDS);
            let Verdict::Violated { path, violation } = &report.verdict else {
                panic!("{caller:?}: {report}")
            };
            assert_eq!(*violation, expected, "{caller:?}: {report}");
            assert_eq!(model.check(&replay(&model, path)), Err(expected));
        }
    }
    #[test]
    fn production_admission_boundaries_refuse_and_recover() {
        let table = Table::new(128);
        let mut sections = BlockedSections::new(2);
        for _ in 0..qpack::MAX_BLOCKED_SECTIONS {
            sections.push(blocked(0, 0)).unwrap();
        }
        assert!(sections.push(blocked(0, 0)).is_err());
        sections.cancel(&table, 0);
        let mut remaining = qpack::MAX_BLOCKED_BYTES;
        while remaining > 0 {
            let bytes = remaining.min(qpack::MAX_SECTION_BYTES - 2);
            sections.push(blocked(0, bytes)).unwrap();
            remaining -= bytes;
        }
        assert!(sections.push(blocked(0, 1)).is_err());
        sections.cancel(&table, 0);
        sections.push(blocked(0, 1)).unwrap();
        sections.push(blocked(4, 1)).unwrap();
        assert!(sections.push(blocked(8, 1)).is_err());
        sections.cancel(&table, 4);
        sections.push(blocked(8, 1)).unwrap();
    }
}
