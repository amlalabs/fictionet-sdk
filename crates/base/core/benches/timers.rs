//! Timer tables of 64 to 4096 rows. One call is one step: an arm, a
//! cancel or a fire as the clock advances (`normal`), or a rearm of a full
//! table that moves the earliest timer to the end (`fall`) or the latest
//! to the front (`rise`), each followed by a look at the next deadline.

use divan::Bencher;
use fictionet_bench_support::Bench;
use fictionet_core::{Time, TimerTable};
use std::hint::black_box;

fn main() {
    fictionet_bench_support::main();
}

const fn random(state: &mut u64) -> u64 {
    *state ^= *state << 13;
    *state ^= *state >> 7;
    *state ^= *state << 17;
    *state
}

/// The steps of the normal workload, over a table that lasts across them.
struct Normal<const N: usize> {
    timers: Box<TimerTable<N>>,
    state: u64,
    now: u64,
    fired: u64,
}

impl<const N: usize> Normal<N> {
    fn new() -> Self {
        Self {
            timers: Box::new(TimerTable::new()),
            state: 0x9e37_79b9_7f4a_7c15,
            now: 0,
            fired: 0,
        }
    }

    /// Arm, rearm, cancel and fire as the clock advances.
    fn step(&mut self) {
        self.now += 1 + random(&mut self.state) % 8;
        let row = usize::try_from(random(&mut self.state) % N as u64).unwrap();
        match random(&mut self.state) % 4 {
            0 | 1 => {
                let deadline = Time::from_micros(self.now + 50 + random(&mut self.state) % 1000);
                let _ = self.timers.arm(row, deadline);
            }
            2 => self.timers.cancel(row),
            _ => {
                while let Some((_, deadline)) = self.timers.pop_due(Time::from_micros(self.now)) {
                    assert!(deadline.as_micros() <= self.now, "a timer fired early");
                    self.fired += 1;
                }
            }
        }
        black_box(self.timers.next_deadline());
    }
}

#[divan::bench(consts = [64, 256, 1024, 4096])]
fn normal<const N: usize>(bencher: Bencher<'_, '_>) {
    let mut check = Normal::<N>::new();
    for _ in 0..10_000 {
        check.step();
    }
    assert!(check.fired > 0, "the workload fires timers");
    let mut work = Normal::<N>::new();
    Bench::new(bencher).steady_state().run(|| work.step());
}

#[divan::bench(consts = [64, 256, 1024, 4096])]
fn fall<const N: usize>(bencher: Bencher<'_, '_>) {
    let rows = N as u64;
    let mut timers = Box::new(TimerTable::<N>::new());
    for row in 0..rows {
        timers
            .arm(usize::try_from(row).unwrap(), Time::from_micros(row))
            .unwrap();
    }
    let mut step = 0u64;
    Bench::new(bencher).steady_state().run(|| {
        let _ = timers.arm(
            usize::try_from(step % rows).unwrap(),
            Time::from_micros(1_000_000 + step),
        );
        black_box(timers.next_deadline());
        step += 1;
    });
    // Every row is armed; the earliest is the oldest rearm, or an original.
    assert_eq!(timers.len(), N);
    let earliest = if step >= rows {
        1_000_000 + step - rows
    } else {
        step
    };
    assert_eq!(timers.next_deadline(), Some(Time::from_micros(earliest)));
}

#[divan::bench(consts = [64, 256, 1024, 4096])]
fn rise<const N: usize>(bencher: Bencher<'_, '_>) {
    let rows = N as u64;
    let mut timers = Box::new(TimerTable::<N>::new());
    for row in 0..rows {
        timers
            .arm(
                usize::try_from(row).unwrap(),
                Time::from_micros((1 << 40) + row),
            )
            .unwrap();
    }
    let mut step = 0u64;
    Bench::new(bencher).steady_state().run(|| {
        let row = usize::try_from(rows - 1 - step % rows).unwrap();
        let _ = timers.arm(row, Time::from_micros((1 << 40) - 1 - step));
        black_box(timers.next_deadline());
        step += 1;
    });
    assert!(step < 1 << 40, "the deadlines kept falling");
    assert_eq!(timers.len(), N);
    // The latest rearm is the earliest deadline.
    let expected = if step == 0 { 1 << 40 } else { (1 << 40) - step };
    assert_eq!(timers.next_deadline(), Some(Time::from_micros(expected)));
}
