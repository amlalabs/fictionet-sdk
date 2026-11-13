//! Dynamic table capacity, retained storage and allocation peaks through
//! production calls, with standing mutations of the production rules.
//! The lifetime reservation is the caller's: HTTP/3 charges `most_held()`
//! once, before the table allocates. Its control is a caller that does not.

pub use fictionet::stdlib::protocols::qpack::TableMutation;
use fictionet::stdlib::protocols::qpack::{Error, Table};

use crate::{Model, StateKey, alloc};

pub(crate) const MAX_CAPACITY: u64 = 6 * 32;

/// Every ordering of capacity and insertion calls over the finite table domain.
pub struct TableCalls {
    /// The production rule disabled for a standing control.
    pub mutation: TableMutation,
    /// Whether the caller takes the lifetime reservation.
    pub reservation: Reservation,
}

/// The caller's lifetime charge for the table.
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum Reservation {
    /// The caller charges `most_held()` before any call, as HTTP/3 does.
    Charged,
    /// The caller charges nothing.
    Omitted,
}

/// The standing controls: each breaks one rule, and the exploration must
/// find a state that breaks the property beside it.
pub const CONTROLS: [(TableMutation, Reservation, Violation); 5] = [
    (
        TableMutation::None,
        Reservation::Omitted,
        Violation::TablePaid,
    ),
    (
        TableMutation::SlotTerm,
        Reservation::Charged,
        Violation::TablePaid,
    ),
    (
        TableMutation::EvictFirst,
        Reservation::Charged,
        Violation::WireBound,
    ),
    (
        TableMutation::SizeCheck,
        Reservation::Charged,
        Violation::WireBound,
    ),
    (
        TableMutation::CapacityCheck,
        Reservation::Charged,
        Violation::WireBound,
    ),
];

/// A public table call.
#[derive(Clone, Copy, Debug)]
pub enum Call {
    /// Change the capacity, including a value above the maximum.
    Capacity(u64),
    /// Insert a payload of this length with an empty name.
    Insert(usize),
}

/// A capacity or memory guarantee that failed.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub enum Violation {
    /// The allocation peak exceeded reservation plus caller scratch.
    TablePaid,
    /// Measured retained allocations differ from the table's report.
    TableTracked,
    /// Retained heap exceeded the table's published bound.
    HeldBound,
    /// Entries or configured capacity exceeded their limit.
    WireBound,
    /// A call returned the wrong acceptance or rejection.
    Rejection,
    /// A rejected call changed the table.
    RejectedCallChangedTable,
}

/// A table and the caller's allocation accounting.
pub struct State {
    pub(crate) table: Table,
    owner: alloc::Owner,
    pub(crate) live: i128,
    pub(crate) peak: usize,
    pub(crate) scratch: usize,
    pub(crate) reservation: usize,
    made: u64,
    pub(crate) fault: Option<Violation>,
}

/// Retained production storage and caller accounting, without allocator tags.
#[derive(Clone, Debug, PartialEq, Eq, Hash)]
pub struct Key {
    mutation: TableMutation,
    entries: Vec<(Vec<u8>, Vec<u8>)>,
    entries_capacity: usize,
    size: u64,
    capacity: u64,
    max_capacity: u64,
    live: i128,
    peak: usize,
    scratch: usize,
    reservation: usize,
    fault: Option<Violation>,
}

impl StateKey for State {
    type Key = Key;
    type Clock = u64;

    fn key(&self) -> Key {
        // Capacity and insertion never look up absolute indices. Quotient out
        // insertion history, as in the finite storage domain; integer counter
        // exhaustion is outside this domain. Retained bytes and slots remain.
        let table = self.table.snapshot();
        Key {
            mutation: table.mutation,
            entries: table.entries,
            entries_capacity: table.entries_capacity,
            size: table.size,
            capacity: table.capacity,
            max_capacity: table.max_capacity,
            live: self.live,
            peak: self.peak,
            scratch: self.scratch,
            reservation: self.reservation,
            fault: self.fault.clone(),
        }
    }

    fn clock(&self) -> u64 {
        self.made
    }
}

impl Model for TableCalls {
    type State = State;
    type Choice = Call;
    type Violation = Violation;

    fn start(&self) -> State {
        let mut table = Table::new(MAX_CAPACITY);
        table.set_mutation(self.mutation);
        let reservation = match self.reservation {
            Reservation::Charged => table.most_held(),
            Reservation::Omitted => 0,
        };
        State {
            table,
            owner: alloc::Owner::new(),
            live: 0,
            peak: 0,
            scratch: 0,
            reservation,
            made: 0,
            fault: None,
        }
    }

    fn choices(&self, state: &State, out: &mut Vec<Call>) {
        out.extend((0..=7).map(|units| Call::Capacity(units * 32)));
        out.push(Call::Capacity(MAX_CAPACITY + 1));
        if state.table.len() < 8 {
            out.extend([0, 32, 64].map(Call::Insert));
        }
    }

    fn apply(&self, state: &mut State, call: Call) {
        let before = state.table.snapshot();
        state.scratch = match call {
            Call::Capacity(_) => 0,
            Call::Insert(payload) => payload,
        };
        // Input storage is measured too: retained payloads keep their owner
        // when insertion moves them into the table. The caller pays scratch
        // while that input coexists with entries awaiting eviction.
        let (result, stats, delta) = alloc::measuring_moving_as(state.owner, || match call {
            Call::Capacity(capacity) => state.table.set_capacity(capacity),
            Call::Insert(payload) => state
                .table
                .insert(Vec::new(), vec![b'x'; payload])
                .map(|_| ()),
        });
        state.peak = usize::try_from(state.live).expect("nonnegative retained storage")
            + stats.peak_live_bytes;
        state.live += delta;
        state.made += 1;
        let expected = match call {
            Call::Capacity(capacity) if capacity > MAX_CAPACITY => Err(Error::Capacity(capacity)),
            Call::Insert(payload) if payload as u64 + 32 > before.capacity => {
                Err(Error::EntryTooLarge)
            }
            _ => Ok(()),
        };
        if result != expected {
            state.fault = Some(Violation::Rejection);
        } else if result.is_err() && before != state.table.snapshot() {
            state.fault = Some(Violation::RejectedCallChangedTable);
        } else if let Call::Capacity(capacity) = call
            && result.is_ok()
            && state.table.capacity() != capacity
        {
            state.fault = Some(Violation::WireBound);
        }
    }

    fn check(&self, state: &State) -> Result<(), Violation> {
        crate::qpack::table(state)
    }

    fn settled(&self, _: &State) -> bool {
        true
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::{Bounds, Verdict, explore, replay};

    #[test]
    fn moving_storage_is_paid_before_old_storage_is_released() {
        let owner = alloc::Owner::new();
        let (mut bytes, _, initial) =
            alloc::measuring_moving_as(owner, || Vec::<u8>::with_capacity(64));
        let before = bytes.capacity();
        let ((), stats, delta) = alloc::measuring_moving_as(owner, || bytes.reserve_exact(128));
        assert_eq!(initial + delta, bytes.capacity() as i128);
        assert!(before + stats.peak_live_bytes >= before + bytes.capacity());
        let ((), _, released) = alloc::measuring_moving_as(owner, || drop(bytes));
        assert_eq!(initial + delta + released, 0);
    }

    #[test]
    fn table_calls_preserve_capacity_and_storage_bounds() {
        let report = explore(
            &TableCalls {
                mutation: TableMutation::None,
                reservation: Reservation::Charged,
            },
            Bounds {
                states: 500_000,
                depth: 1024,
            },
        );
        assert!(matches!(report.verdict, Verdict::Holds), "{report}");
    }

    #[test]
    fn disabled_rules_fail_and_replay() {
        for (mutation, reservation, expected) in CONTROLS {
            let model = TableCalls {
                mutation,
                reservation,
            };
            let report = explore(
                &model,
                Bounds {
                    states: 500_000,
                    depth: 1024,
                },
            );
            let Verdict::Violated { path, violation } = report.verdict else {
                panic!("{report}");
            };
            assert_eq!(violation, expected);
            let state = replay(&model, &path);
            assert_eq!(model.check(&state), Err(expected));
        }
    }
}
