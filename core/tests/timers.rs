use fictionet_core::{Time, TimerHeap, TimerList, Timers};
use std::collections::BTreeMap;

fn random(state: &mut u64) -> u64 {
    *state ^= state.wrapping_shl(13);
    *state ^= state.wrapping_shr(7);
    *state ^= state.wrapping_shl(17);
    *state
}

fn check_pop<T: Timers<u64>>(
    timers: &mut T,
    pending: &mut BTreeMap<u64, Time>,
    now: Time,
) -> Result<Option<u64>, &'static str> {
    let earliest = pending.iter().map(|(key, at)| (*at, *key)).min();
    let result = timers.pop_due(now);
    match result {
        Some(key) => {
            let at = pending.remove(&key).ok_or("key had no pending set")?;
            assert!(at <= now);
            assert!(
                pending
                    .iter()
                    .all(|(other, deadline)| (at, key) < (*deadline, *other))
            );
        }
        None => assert!(earliest.is_none_or(|(at, _)| at > now)),
    }
    Ok(result)
}

#[test]
fn seeded_operations_agree_and_obey_pending_deadlines() -> Result<(), &'static str> {
    for seed in 1..=32 {
        let mut state = seed;
        let mut heap = TimerHeap::default();
        let mut list = TimerList::default();
        let mut heap_pending = BTreeMap::new();
        let mut list_pending = BTreeMap::new();
        for _ in 0..10_000 {
            let key = random(&mut state) % 64;
            let at = match random(&mut state) % 8 {
                0 => Time(0),
                1 => Time(u64::MAX),
                _ => Time(random(&mut state) % 128),
            };
            match random(&mut state) % 4 {
                0 | 1 => {
                    heap.set(key, at);
                    list.set(key, at);
                    heap_pending.insert(key, at);
                    list_pending.insert(key, at);
                }
                2 => {
                    heap.cancel(&key);
                    list.cancel(&key);
                    heap_pending.remove(&key);
                    list_pending.remove(&key);
                }
                _ => {
                    assert_eq!(
                        check_pop(&mut heap, &mut heap_pending, at)?,
                        check_pop(&mut list, &mut list_pending, at)?
                    );
                }
            }
            assert_eq!(heap.next_deadline(), list.next_deadline());
            assert_eq!(heap.next_deadline(), heap_pending.values().copied().min());
            assert_eq!(list.next_deadline(), list_pending.values().copied().min());
        }
        while !heap_pending.is_empty() || !list_pending.is_empty() {
            assert_eq!(
                check_pop(&mut heap, &mut heap_pending, Time(u64::MAX))?,
                check_pop(&mut list, &mut list_pending, Time(u64::MAX))?
            );
        }
        assert!(heap.next_deadline().is_none() && list.next_deadline().is_none());
        assert!(heap.pop_due(Time(u64::MAX)).is_none());
        assert!(list.pop_due(Time(u64::MAX)).is_none());
    }
    Ok(())
}
