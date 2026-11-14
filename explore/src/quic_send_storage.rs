//! Send descriptor lifetimes through production writes, acknowledgements and discard.
//!
//! These checks cover call boundaries. The allocator peaks inside descriptor
//! growth remain covered by the existing allocation tests and Kani harnesses;
//! this exploration does not replace those checks or their models.

use crate::{Model, StateKey};
use quinn_proto::send_storage_explore::{Descriptors, Snapshot};

/// Every order of seven calls on a production send buffer.
pub struct SendStorage {
    /// Budget limit in units of one production send descriptor.
    pub units: usize,
}

/// The send buffer and the caller's independent accounting.
pub struct State {
    buffer: Descriptors,
    calls: u8,
    written: u64,
    retained: usize,
    fault: Option<Violation>,
}

/// Every production field and the caller's accounting.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Key {
    buffer: Snapshot,
    calls: u8,
    written: u64,
    retained: usize,
    fault: Option<Violation>,
}

impl StateKey for State {
    type Key = Key;
    type Clock = u8;

    fn key(&self) -> Key {
        Key {
            buffer: self.buffer.snapshot(),
            calls: self.calls,
            written: self.written,
            retained: self.retained,
            fault: self.fault,
        }
    }

    fn clock(&self) -> u8 {
        0
    }
}

/// Calls on the production send buffer.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Choice {
    /// Admit one new payload byte after reserving its descriptor.
    Write,
    /// Acknowledge any prefix the application has written.
    Ack(u64),
    /// Drop all pending data and descriptors.
    Discard,
}

/// A storage lifetime or send accounting property failed.
#[derive(Clone, Copy, Debug, PartialEq, Eq, Hash)]
pub enum Violation {
    /// A retained descriptor allocation exceeds its charge.
    DescriptorsPaid,
    /// The charge exceeds the configured budget limit.
    DescriptorsBounded,
    /// Retained capacity and its charge disagree.
    DescriptorsTracked,
    /// Acknowledgement released capacity needed for reuse.
    AckRetainsCapacity,
    /// Refused admission changed queued data or capacity.
    RefusalPreserves,
    /// A discard retained descriptors or their charge.
    DiscardReleases,
    /// Acknowledged payloads or stream offsets disagree with the caller.
    PayloadAccounting,
}

impl Model for SendStorage {
    type State = State;
    type Choice = Choice;
    type Violation = Violation;

    fn start(&self) -> State {
        State {
            buffer: Descriptors::new(self.units),
            calls: 0,
            written: 0,
            retained: 0,
            fault: None,
        }
    }

    fn choices(&self, state: &State, out: &mut Vec<Choice>) {
        if state.calls == 7 {
            return;
        }
        out.push(Choice::Write);
        out.push(Choice::Discard);
        out.extend((0..=state.written).map(Choice::Ack));
    }

    fn apply(&self, state: &mut State, choice: Choice) {
        let before = state.buffer.snapshot();
        state.calls += 1;
        match choice {
            Choice::Write => {
                if state.buffer.write() {
                    state.written += 1;
                    state.retained += 1;
                } else {
                    let mut after = state.buffer.snapshot();
                    // A refused reservation records its need in the budget.
                    // Every field of the send buffer itself must be unchanged.
                    after.budget = before.budget.clone();
                    if after != before {
                        state.fault = Some(Violation::RefusalPreserves);
                    }
                }
            }
            Choice::Ack(end) => {
                state.buffer.ack(end);
                state.retained = state.retained.min((state.written - end) as usize);
                let after = state.buffer.snapshot();
                if after.capacity != before.capacity || after.charged != before.charged {
                    state.fault = Some(Violation::AckRetainsCapacity);
                }
            }
            Choice::Discard => {
                state.buffer.discard();
                state.retained = 0;
                let after = state.buffer.snapshot();
                if after.capacity != 0 || after.charged != 0 {
                    state.fault = Some(Violation::DiscardReleases);
                }
            }
        }
    }

    fn check(&self, state: &State) -> Result<(), Violation> {
        if let Some(fault) = state.fault {
            return Err(fault);
        }
        let snapshot = state.buffer.snapshot();
        let allocated = Descriptors::allocation(snapshot.capacity);
        if allocated > snapshot.charged {
            return Err(Violation::DescriptorsPaid);
        }
        if snapshot.budget.used > snapshot.budget.limit {
            return Err(Violation::DescriptorsBounded);
        }
        if allocated != snapshot.charged || snapshot.budget.used != snapshot.charged {
            return Err(Violation::DescriptorsTracked);
        }
        if snapshot.offset != state.written
            || snapshot.unacked_len != state.retained
            || snapshot.segments.len() != state.retained
        {
            return Err(Violation::PayloadAccounting);
        }
        Ok(())
    }

    fn settled(&self, _: &State) -> bool {
        true
    }
}
