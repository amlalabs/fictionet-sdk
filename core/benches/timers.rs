//! Repeatable timer workloads. Run with `cargo bench -p fictionet-core
//! --bench timers -- normal 200000 4096`, or choose `fall` or `rise`.
//! For instruction counts, use `perf stat -e instructions:u` on the built
//! executable with the same arguments. Subtract the count with zero steps
//! to remove setup, then divide by the number of steps.

use fictionet_core::{Time, TimerTable};
use std::hint::black_box;

fn random(state: &mut u64) -> u64 {
    *state ^= *state << 13;
    *state ^= *state >> 7;
    *state ^= *state << 17;
    *state
}

fn run<const N: usize>(mode: &str, steps: u64) -> u64 {
    let rows = N as u64;
    let mut timers = Box::new(TimerTable::<N>::new());
    let mut state = 0x9e37_79b9_7f4a_7c15u64;
    let mut now = 0u64;
    let mut fired = 0u64;
    match mode {
        // Arm, rearm, cancel and fire as the clock advances.
        "normal" => {
            for _ in 0..steps {
                now += 1 + random(&mut state) % 8;
                let row = (random(&mut state) % rows) as usize;
                match random(&mut state) % 4 {
                    0 | 1 => {
                        let _ = timers.arm(row, Time(now + 50 + random(&mut state) % 1000));
                    }
                    2 => timers.cancel(row),
                    _ => {
                        while let Some((row, _)) = timers.pop_due(Time(now)) {
                            fired = fired.wrapping_add(row as u64);
                        }
                    }
                }
                black_box(timers.next_deadline());
            }
        }
        // Rearm the first pending timer to fire last, keeping every row armed.
        "fall" => {
            for row in 0..rows {
                let _ = timers.arm(row as usize, Time(row));
            }
            for step in 0..steps {
                let _ = timers.arm((step % rows) as usize, Time(1_000_000 + step));
                black_box(timers.next_deadline());
            }
        }
        // Rearm the last pending timer to fire first, keeping every row armed.
        "rise" => {
            for row in 0..rows {
                let _ = timers.arm(row as usize, Time((1 << 40) + row));
            }
            for step in 0..steps {
                let row = (rows - 1 - step % rows) as usize;
                let _ = timers.arm(row, Time((1 << 40) - 1 - step));
                black_box(timers.next_deadline());
            }
        }
        _ => unreachable!(),
    }
    black_box(timers);
    fired
}

fn measure(mode: &str, steps: u64, rows: usize) {
    let checksum = match rows {
        64 => run::<64>(mode, steps),
        256 => run::<256>(mode, steps),
        1024 => run::<1024>(mode, steps),
        4096 => run::<4096>(mode, steps),
        _ => panic!("choose 64, 256, 1024 or 4096 rows"),
    };
    println!(
        "{mode}: {steps} steps, {rows} rows, checksum {}",
        black_box(checksum)
    );
}

fn main() {
    let args: Vec<String> = std::env::args()
        .skip(1)
        .filter(|arg| arg != "--bench")
        .collect();
    if args.is_empty() {
        for rows in [64, 256, 1024, 4096] {
            for mode in ["normal", "fall", "rise"] {
                measure(mode, 200_000, rows);
            }
        }
        return;
    }
    assert_eq!(args.len(), 3, "usage: timers normal|fall|rise STEPS ROWS");
    let mode = args[0].as_str();
    assert!(matches!(mode, "normal" | "fall" | "rise"));
    let steps = args[1].parse().expect("STEPS must be an integer");
    assert!(
        steps < 1 << 40,
        "STEPS must fit the decreasing deadline workload"
    );
    let rows = args[2].parse().expect("ROWS must be an integer");
    measure(mode, steps, rows);
}
