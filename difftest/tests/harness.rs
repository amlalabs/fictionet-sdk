//! The harness checked on its own: smoltcp against smoltcp over a link
//! that loses, duplicates and reorders must come out clean (so a failure
//! the suite reports is the stack's, not the harness's), and the monitor
//! must catch a sequence gap it is shown.
#![allow(missing_docs)]

use fictionet_difftest::link::Direction;
use fictionet_difftest::monitor::{Event, Monitor};
use fictionet_difftest::run::{self, SimPeer};
use fictionet_difftest::scenarios::{self, peer_host, subject_host};
use fictionet_difftest::smol;
use fictionet_difftest::wire::{self, Segment, flag};

#[test]
fn smoltcp_against_smoltcp_is_clean() {
    let all = scenarios::all();
    for name in [
        "bulk-out-loss",
        "duplex-reorder",
        "half-close-peer-first",
        "fin-lost",
    ] {
        let (index, scenario) = all
            .iter()
            .enumerate()
            .find(|(_, s)| s.name == name)
            .unwrap_or_else(|| panic!("no scenario {name}"));
        let plan = scenario.plan(index, 3);
        let mut subject = smol::Host::new(&subject_host(3), 0);
        let mut peer = SimPeer::new(Box::new(smol::Host::new(&peer_host(4), 0)));
        let outcome = run::run(&plan, &mut subject, &mut peer);
        let problems = scenarios::verdict(scenario, &outcome);
        assert!(problems.is_empty(), "{name}: {problems:?}");
    }
}

fn frame(seq: u32, len: usize) -> Vec<u8> {
    let segment = Segment {
        sport: 1000,
        dport: 2000,
        seq,
        ack: 1,
        flags: flag::ACK,
        window: 65535,
        payload: vec![0; len],
        ..Segment::default()
    };
    wire::build_tcp4(([2; 6], [4; 6]), [10, 0, 0, 1], [10, 0, 0, 2], &segment)
}

#[test]
fn the_monitor_sees_octets_that_never_left() {
    let sent = |time_us, f| Event {
        time_us,
        direction: Direction::Out,
        sent: true,
        frame: f,
        dropped: false,
    };
    // 100..200 sent, then a segment at 300: 200..300 never left.
    let events = vec![sent(0, frame(100, 100)), sent(10, frame(300, 100))];
    let mut monitor = Monitor::default();
    monitor.check(&events);
    assert!(monitor.violations.iter().any(|v| v.rule == "seq-skipped"));
    // In order, nothing to say.
    let events = vec![sent(0, frame(100, 100)), sent(10, frame(200, 100))];
    let mut monitor = Monitor::default();
    monitor.check(&events);
    assert!(monitor.violations.is_empty(), "{:?}", monitor.violations);
}
