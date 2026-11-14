//! Kani proof over `services::stack::Lifetime`, the idle and write clocks
//! the stream runner and `Session` share. Included from
//! `src/stdlib/services/stack/lifetime.rs` under `cfg(kani)` as a child
//! module.

use super::*;
use std::time::Duration;

/// Settles a proof makes, each at a symbolic time after the last.
const SETTLES: usize = 3;

fn any_outstanding() -> Outstanding {
    Outstanding {
        output: kani::any(),
        input: kani::any(),
        work: kani::any(),
    }
}

/// Over symbolic `u8` times, limits and flags, with bytes read or written
/// or not before each settle: the idle deadline is never earlier than an
/// idle limit after the first settle that found the stream quiet since it
/// was last busy, where busy is a byte read or written, or output, input
/// or work outstanding at a settle; and a settle that finds nothing
/// outstanding leaves the idle clock running, whatever else the stream
/// waits for.
#[kani::proof]
#[kani::unwind(4)]
fn a_quiet_settle_leaves_the_idle_clock_running() {
    let idle: u8 = kani::any();
    let write: u8 = kani::any();
    let limits = StreamLimits {
        idle: Some(Duration::from_millis(u64::from(idle))),
        write_timeout: Some(Duration::from_millis(u64::from(write))),
    };
    let mut lifetime = Lifetime::new(limits);
    let mut now = Instant::ZERO;
    // The first settle that found the stream quiet since it was last busy.
    let mut quiet_from: Option<Instant> = None;
    for _ in 0..SETTLES {
        let step: u8 = kani::any();
        now = now + Duration::from_millis(u64::from(step));
        let (read, wrote): (bool, bool) = (kani::any(), kani::any());
        if read {
            lifetime.took_input();
        }
        if wrote {
            lifetime.wrote();
        }
        let outstanding = any_outstanding();
        lifetime.settle(now, outstanding);
        // A byte moved in the round this settle ends: quiet starts again,
        // at the earliest at this settle.
        if read || wrote {
            quiet_from = None;
        }
        let busy = outstanding.output || outstanding.input || outstanding.work;
        if busy {
            quiet_from = None;
        } else {
            quiet_from.get_or_insert(now);
            assert!(lifetime.idle_from.is_some());
        }
        if let Some((at, Expiry::Idle)) = lifetime.deadline() {
            let quiet = quiet_from.expect("an idle deadline only while quiet");
            assert!(at >= quiet + Duration::from_millis(u64::from(idle)));
        }
    }
}
