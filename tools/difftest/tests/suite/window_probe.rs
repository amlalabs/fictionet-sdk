//! The random runs ask for the probes of a closed window.

use fictionet_difftest::dst::judge::Level;
use fictionet_difftest::dst::shut_window::{Owed, ShutWindow, judge};
use fictionet_difftest::ours;
use fictionet_difftest::scenarios::subject_host;
use fictionet_difftest::wire::flag;

use super::planted::{Fault, Planted, Sound, tcp};

/// Keeps back so many probes.
struct Mute {
    probes: usize,
    /// SND.NXT.
    next: u32,
}

impl Fault for Mute {
    fn says(&mut self, sent: &mut Vec<Vec<u8>>) {
        sent.retain(|frame| {
            let Some(t) = tcp(frame) else {
                return true;
            };
            let is_probe = !t.has(flag::SYN) && t.seq == self.next.wrapping_sub(1);
            if !is_probe {
                self.next = t.seq.wrapping_add(t.len());
            }
            let goes = !is_probe || self.probes == 0;
            self.probes -= usize::from(!goes);
            goes
        });
    }
}

/// How bad the judge finds the probes of Fictionet with `fault`, for each
/// family and each thing the peer sends.
fn levels<F: Fault>(fault: impl Fn() -> F) -> Vec<Option<Level>> {
    let mut levels = Vec::new();
    for v6 in [false, true] {
        for owed in [Owed::Old, Owed::Ahead, Owed::New] {
            let shut = ShutWindow {
                v6,
                window: 100,
                room: 2,
                owed,
                every: 1,
                gap_us: 5000,
                answer_us: 1000,
            };
            let mut host = Planted {
                stack: Box::new(ours::Host::new(&subject_host(1), 0)),
                fault: fault(),
            };
            levels.push(judge(&shut, &mut host).map(|f| f.level));
        }
    }
    levels
}

#[test]
fn a_closed_window_that_is_not_probed_in_time_is_found() {
    let mute = |probes| move || Mute { probes, next: 0 };
    assert_eq!(levels(mute(usize::MAX)), [Some(Level::Must); 6]);
    assert_eq!(levels(mute(2)), [Some(Level::Should); 6], "late");
    assert_eq!(levels(|| Sound), [None; 6], "control: no fault");
}
