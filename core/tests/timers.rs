use fictionet_core::{Time, TimerTable};
use std::collections::BTreeMap;

fn random(state: &mut u64) -> u64 {
    *state ^= state.wrapping_shl(13);
    *state ^= state.wrapping_shr(7);
    *state ^= state.wrapping_shl(17);
    *state
}

const SLOTS: usize = 16;

/// The next timer to fire in `pending`: the earliest deadline, then the
/// smallest key.
fn first(pending: &BTreeMap<u64, Time>) -> Option<(u64, Time)> {
    pending
        .iter()
        .map(|(key, at)| (*at, *key))
        .min()
        .map(|(at, key)| (key, at))
}

#[test]
fn seeded_operations_agree_with_a_map() {
    for seed in 1..=32 {
        let mut state = seed;
        let mut timers: TimerTable<u64, SLOTS> = TimerTable::new();
        let mut pending: BTreeMap<u64, Time> = BTreeMap::new();
        for _ in 0..10_000 {
            let key = random(&mut state) % 24;
            let at = match random(&mut state) % 8 {
                0 => Time(0),
                1 => Time(u64::MAX),
                _ => Time(random(&mut state) % 128),
            };
            match random(&mut state) % 5 {
                0 | 1 => {
                    let room = pending.contains_key(&key) || pending.len() < SLOTS;
                    match timers.arm(key, at) {
                        Ok(()) => {
                            assert!(room);
                            pending.insert(key, at);
                        }
                        Err(back) => {
                            assert!(!room);
                            assert_eq!(back, key);
                        }
                    }
                }
                2 => {
                    timers.cancel(&key);
                    pending.remove(&key);
                }
                3 => assert_eq!(timers.deadline(&key), pending.get(&key).copied()),
                _ => {
                    let expected = first(&pending).filter(|(_, deadline)| *deadline <= at);
                    if let Some((key, _)) = expected {
                        pending.remove(&key);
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
fn a_full_table_refuses_new_keys_and_rearms_old_ones() {
    let mut timers: TimerTable<u8, 2> = TimerTable::new();
    assert_eq!(timers.arm(1, Time(30)), Ok(()));
    assert_eq!(timers.arm(2, Time(10)), Ok(()));
    assert_eq!(timers.arm(3, Time(5)), Err(3));
    assert_eq!(timers.arm(1, Time(1)), Ok(()));
    assert_eq!(timers.next_deadline(), Some(Time(1)));
    assert_eq!(timers.pop_due(Time(0)), None);
    assert_eq!(timers.pop_due(Time(10)), Some((1, Time(1))));
    assert_eq!(timers.arm(3, Time(10)), Ok(()));
    assert_eq!(timers.pop_due(Time(10)), Some((2, Time(10))));
    assert_eq!(timers.pop_due(Time(10)), Some((3, Time(10))));
    assert_eq!(timers.pop_due(Time(10)), None);
    let mut none: TimerTable<u8, 0> = TimerTable::new();
    assert_eq!(none.arm(1, Time(0)), Err(1));
    assert_eq!(none.pop_due(Time(0)), None);
}
