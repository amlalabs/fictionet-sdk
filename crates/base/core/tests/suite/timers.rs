//! The timer table against a map of pending deadlines, over seeded
//! operations and every capacity, with its refusals.

use fictionet_core::{Time, TimerArmError, TimerTable};
use std::collections::BTreeMap;

const fn random(state: &mut u64) -> u64 {
    *state ^= state.wrapping_shl(13);
    *state ^= state.wrapping_shr(7);
    *state ^= state.wrapping_shl(17);
    *state
}

const ROWS: usize = 16;

/// The next timer to fire in `pending`: the earliest deadline, then the
/// smallest row.
fn first(pending: &BTreeMap<usize, Time>) -> Option<(usize, Time)> {
    pending
        .iter()
        .map(|(row, at)| (*at, *row))
        .min()
        .map(|(at, row)| (row, at))
}

fn compare_seeded_operations<const CAPACITY: usize>() {
    for seed in 1..=32 {
        let mut state = seed;
        let mut timers: TimerTable<ROWS, CAPACITY> = TimerTable::new();
        let mut pending: BTreeMap<usize, Time> = BTreeMap::new();
        for _ in 0..10_000 {
            let row = (random(&mut state) % 20) as usize;
            let at = match random(&mut state) % 8 {
                0 => Time::ZERO,
                1 => Time::from_micros(u64::MAX),
                _ => Time::from_micros(random(&mut state) % 128),
            };
            match random(&mut state) % 5 {
                0 | 1 => {
                    let expected = if row >= ROWS {
                        Err(TimerArmError::OutOfRange(row))
                    } else if pending.contains_key(&row) || pending.len() < CAPACITY {
                        pending.insert(row, at);
                        Ok(())
                    } else {
                        Err(TimerArmError::Full(row))
                    };
                    assert_eq!(timers.arm(row, at), expected);
                }
                2 => {
                    timers.cancel(row);
                    pending.remove(&row);
                }
                3 => assert_eq!(timers.deadline(row), pending.get(&row).copied()),
                _ => {
                    let expected = first(&pending).filter(|(_, deadline)| *deadline <= at);
                    if let Some((row, _)) = expected {
                        pending.remove(&row);
                    }
                    assert_eq!(timers.pop_due(at), expected);
                }
            }
            assert_eq!(timers.len(), pending.len());
            assert_eq!(timers.is_empty(), pending.is_empty());
            assert_eq!(timers.next_deadline(), pending.values().copied().min());
        }
        while let Some(expected) = first(&pending) {
            pending.remove(&expected.0);
            assert_eq!(timers.pop_due(Time::from_micros(u64::MAX)), Some(expected));
        }
        assert_eq!(timers.next_deadline(), None);
        assert_eq!(timers.pop_due(Time::from_micros(u64::MAX)), None);
    }
}

#[test]
fn seeded_operations_agree_with_a_map() {
    compare_seeded_operations::<ROWS>();
}

#[test]
fn independent_capacities_agree_with_a_map() {
    compare_seeded_operations::<0>();
    compare_seeded_operations::<1>();
    compare_seeded_operations::<7>();
    compare_seeded_operations::<24>();
}

#[test]
fn every_row_can_be_armed_and_rows_past_the_end_are_refused() {
    let mut timers: TimerTable<2> = TimerTable::new();
    assert_eq!(timers.arm(0, Time::from_micros(30)), Ok(()));
    assert_eq!(timers.arm(1, Time::from_micros(10)), Ok(()));
    assert_eq!(
        timers.arm(2, Time::from_micros(5)),
        Err(TimerArmError::OutOfRange(2))
    );
    assert_eq!(timers.arm(0, Time::from_micros(1)), Ok(()));
    assert_eq!(timers.next_deadline(), Some(Time::from_micros(1)));
    assert_eq!(timers.pop_due(Time::ZERO), None);
    assert_eq!(
        timers.pop_due(Time::from_micros(10)),
        Some((0, Time::from_micros(1)))
    );
    assert_eq!(timers.arm(0, Time::from_micros(10)), Ok(()));
    assert_eq!(
        timers.pop_due(Time::from_micros(10)),
        Some((0, Time::from_micros(10)))
    );
    assert_eq!(
        timers.pop_due(Time::from_micros(10)),
        Some((1, Time::from_micros(10)))
    );
    assert_eq!(timers.pop_due(Time::from_micros(10)), None);
    let mut none: TimerTable<0> = TimerTable::new();
    assert_eq!(none.arm(0, Time::ZERO), Err(TimerArmError::OutOfRange(0)));
    assert_eq!(none.deadline(0), None);
    assert_eq!(none.pop_due(Time::ZERO), None);
}

#[test]
fn refusals_preserve_timers_and_rearming_a_full_table_succeeds() {
    let mut timers = TimerTable::<4, 2>::new();
    assert_eq!(timers.arm(0, Time::from_micros(30)), Ok(()));
    assert_eq!(timers.arm(3, Time::from_micros(10)), Ok(()));
    assert_eq!(
        timers.arm(1, Time::from_micros(5)),
        Err(TimerArmError::Full(1))
    );
    assert_eq!(
        timers.arm(4, Time::from_micros(5)),
        Err(TimerArmError::OutOfRange(4))
    );
    assert_eq!(
        timers.arm(usize::MAX, Time::ZERO),
        Err(TimerArmError::OutOfRange(usize::MAX))
    );
    timers.cancel(usize::MAX);
    assert_eq!(timers.deadline(usize::MAX), None);
    assert_eq!(timers.len(), 2);
    assert_eq!(timers.deadline(0), Some(Time::from_micros(30)));
    assert_eq!(timers.deadline(1), None);
    assert_eq!(timers.deadline(2), None);
    assert_eq!(timers.deadline(3), Some(Time::from_micros(10)));
    assert_eq!(timers.next_deadline(), Some(Time::from_micros(10)));

    assert_eq!(timers.arm(0, Time::from_micros(1)), Ok(()));
    assert_eq!(timers.next_deadline(), Some(Time::from_micros(1)));
    assert_eq!(timers.arm(0, Time::from_micros(40)), Ok(()));
    assert_eq!(timers.next_deadline(), Some(Time::from_micros(10)));
    assert_eq!(timers.arm(0, Time::from_micros(10)), Ok(()));
    assert_eq!(
        timers.pop_due(Time::from_micros(10)),
        Some((0, Time::from_micros(10)))
    );
    assert_eq!(timers.arm(1, Time::from_micros(20)), Ok(()));
    timers.cancel(3);
    assert_eq!(timers.arm(2, Time::from_micros(20)), Ok(()));
    assert_eq!(
        timers.pop_due(Time::from_micros(20)),
        Some((1, Time::from_micros(20)))
    );
    assert_eq!(
        timers.pop_due(Time::from_micros(20)),
        Some((2, Time::from_micros(20)))
    );
    assert!(timers.is_empty());
}

#[test]
fn zero_capacity_and_capacity_above_the_row_count_are_distinct() {
    let mut none = TimerTable::<2, 0>::default();
    assert_eq!(none.arm(0, Time::ZERO), Err(TimerArmError::Full(0)));
    assert_eq!(none.arm(2, Time::ZERO), Err(TimerArmError::OutOfRange(2)));
    none.cancel(0);
    assert_eq!(none.deadline(0), None);
    assert_eq!(none.next_deadline(), None);
    assert_eq!(none.pop_due(Time::from_micros(u64::MAX)), None);
    assert!(none.is_empty());

    let mut spare = TimerTable::<2, 3>::new();
    assert_eq!(spare.arm(0, Time::from_micros(u64::MAX)), Ok(()));
    assert_eq!(spare.arm(1, Time::from_micros(u64::MAX)), Ok(()));
    assert_eq!(spare.arm(2, Time::ZERO), Err(TimerArmError::OutOfRange(2)));
    assert_eq!(spare.pop_due(Time::from_micros(u64::MAX - 1)), None);
    assert_eq!(
        spare.pop_due(Time::from_micros(u64::MAX)),
        Some((0, Time::from_micros(u64::MAX)))
    );
    assert_eq!(
        spare.pop_due(Time::from_micros(u64::MAX)),
        Some((1, Time::from_micros(u64::MAX)))
    );
    assert!(spare.is_empty());
}
