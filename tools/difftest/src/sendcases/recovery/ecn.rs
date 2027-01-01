//! Marks of a full queue, alone and beside a loss (RFC 3168 6.1.2): "the TCP
//! sender's congestion window should be reduced only once in response to a
//! series of dropped and/or CE packets from a single window of data".
//!
//! The receiver sends ECN-Echo from a marked segment until the sender's CWR.

use super::{Fault, draw_path, over, over_drawn};
use crate::dst::plan::Rng;
use crate::sendcases::{Case, OnLinux, Script};
use crate::stack::Congestion;

/// Segment `nth` marked.
const fn marked(nth: u32) -> Fault {
    Fault::Marked { nth, every: None }
}

const fn lost(nth: u32, times: u32) -> Fault {
    Fault::Lost { nth, times }
}

/// A path of a seed, and marks on it.
fn drawn(r: &mut super::Remote<'_>) -> Result<(), String> {
    let mut draw = Rng::new(r.seed ^ 0x3168_2027_0101_0001);
    let (mut faults, rates) = draw_path(&mut draw);
    faults.push(Fault::Marked {
        nth: draw.log(1, 900) as u32,
        every: draw.chance(50).then(|| draw.log(10, 400) as u32),
    });
    over_drawn(r, &faults, rates)
}

const PATHS: [(&str, &str, Script); 8] = [
    ("recovery-ecn-mark-reno", "recovery-ecn-mark-cubic", |r| {
        over(r, &[marked(300)], None)
    }),
    // In slow start.
    (
        "recovery-ecn-mark-early-reno",
        "recovery-ecn-mark-early-cubic",
        |r| over(r, &[marked(20)], None),
    ),
    (
        "recovery-ecn-mark-every-50-reno",
        "recovery-ecn-mark-every-50-cubic",
        |r| {
            over(
                r,
                &[Fault::Marked {
                    nth: 100,
                    every: Some(50),
                }],
                None,
            )
        },
    ),
    // The lost segment went before the echo came: one window of data.
    (
        "recovery-ecn-then-lost-reno",
        "recovery-ecn-then-lost-cubic",
        |r| over(r, &[marked(300), lost(306, 1)], None),
    ),
    // It first went after the echo: another window.
    (
        "recovery-ecn-then-lost-later-reno",
        "recovery-ecn-then-lost-later-cubic",
        |r| over(r, &[marked(300), lost(410, 1)], None),
    ),
    // The third ACK that shows the loss is the first with the echo.
    (
        "recovery-ecn-with-lost-reno",
        "recovery-ecn-with-lost-cubic",
        |r| over(r, &[lost(300, 1), marked(303)], None),
    ),
    // The repair is under way when the echo comes.
    (
        "recovery-lost-then-ecn-reno",
        "recovery-lost-then-ecn-cubic",
        |r| over(r, &[lost(300, 1), marked(310)], None),
    ),
    // "The loss of a retransmission" lowers it twice (RFC 5681 4.3).
    (
        "recovery-ecn-then-lost-again-reno",
        "recovery-ecn-then-lost-again-cubic",
        |r| over(r, &[marked(300), lost(306, 2)], None),
    ),
];

/// Every path with Reno and with CUBIC.
pub(super) fn cases(on: impl Fn(Congestion, &'static str, Script) -> Case) -> Vec<Case> {
    let agreed = |congestion, name, script| {
        let mut case = on(congestion, name, script);
        case.open.ecn = true;
        case
    };
    let mut all = Vec::new();
    for (reno, cubic, script) in PATHS {
        all.push(agreed(Congestion::Reno, reno, script));
        all.push(agreed(Congestion::Cubic, cubic, script));
    }
    for (congestion, name) in [
        (Congestion::Reno, "recovery-ecn-drawn-reno"),
        (Congestion::Cubic, "recovery-ecn-drawn-cubic"),
    ] {
        all.push(Case {
            seeds: true,
            linux: OnLinux::EachSeed,
            ..agreed(congestion, name, drawn)
        });
    }
    all
}
