use fictionet_core::{Time, TimerTable};
use std::collections::BTreeMap;

fn random(state: &mut u64) -> u64 {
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

#[test]
fn seeded_operations_agree_with_a_map() {
    for seed in 1..=32 {
        let mut state = seed;
        let mut timers: TimerTable<ROWS> = TimerTable::new();
        let mut pending: BTreeMap<usize, Time> = BTreeMap::new();
        for _ in 0..10_000 {
            let row = (random(&mut state) % 20) as usize;
            let at = match random(&mut state) % 8 {
                0 => Time(0),
                1 => Time(u64::MAX),
                _ => Time(random(&mut state) % 128),
            };
            match random(&mut state) % 5 {
                0 | 1 => match timers.arm(row, at) {
                    Ok(()) => {
                        assert!(row < ROWS);
                        pending.insert(row, at);
                    }
                    Err(back) => {
                        assert!(row >= ROWS);
                        assert_eq!(back, row);
                    }
                },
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
            assert_eq!(timers.pop_due(Time(u64::MAX)), Some(expected));
        }
        assert_eq!(timers.next_deadline(), None);
        assert_eq!(timers.pop_due(Time(u64::MAX)), None);
    }
}

#[test]
fn every_row_can_be_armed_and_rows_past_the_end_are_refused() {
    let mut timers: TimerTable<2> = TimerTable::new();
    assert_eq!(timers.arm(0, Time(30)), Ok(()));
    assert_eq!(timers.arm(1, Time(10)), Ok(()));
    assert_eq!(timers.arm(2, Time(5)), Err(2));
    assert_eq!(timers.arm(0, Time(1)), Ok(()));
    assert_eq!(timers.next_deadline(), Some(Time(1)));
    assert_eq!(timers.pop_due(Time(0)), None);
    assert_eq!(timers.pop_due(Time(10)), Some((0, Time(1))));
    assert_eq!(timers.arm(0, Time(10)), Ok(()));
    assert_eq!(timers.pop_due(Time(10)), Some((0, Time(10))));
    assert_eq!(timers.pop_due(Time(10)), Some((1, Time(10))));
    assert_eq!(timers.pop_due(Time(10)), None);
    let mut none: TimerTable<0> = TimerTable::new();
    assert_eq!(none.arm(0, Time(0)), Err(0));
    assert_eq!(none.deadline(0), None);
    assert_eq!(none.pop_due(Time(0)), None);
}
