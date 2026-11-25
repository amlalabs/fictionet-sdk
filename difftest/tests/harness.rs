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

/// A TCP frame between the stack under test, 10.0.0.1 at link address
/// [2; 6], and the peer, 10.0.0.2 at [4; 6]: Ethernet `macs` (source,
/// destination) as given.
fn tcp(macs: ([u8; 6], [u8; 6]), out: bool, seq: u32, ack: u32, flags: u8, len: usize) -> Vec<u8> {
    let (src, dst, sport, dport) = if out {
        ([10, 0, 0, 1], [10, 0, 0, 2], 1000, 2000)
    } else {
        ([10, 0, 0, 2], [10, 0, 0, 1], 2000, 1000)
    };
    let segment = Segment {
        sport,
        dport,
        seq,
        ack,
        flags,
        window: 65535,
        payload: vec![0; len],
        ..Segment::default()
    };
    wire::build_tcp4(macs, src, dst, &segment)
}

/// A frame the peer sends to a link address that is not the receiver's
/// (its own, here) reaches no one: the receiver's link takes only frames
/// to its own address. The monitor owes nothing for its text, and says
/// whose frame went astray.
#[test]
fn a_frame_to_another_link_address_is_not_delivered() {
    const SUBJECT: [u8; 6] = [2; 6];
    const PEER: [u8; 6] = [4; 6];
    let both = |time_us, direction, frame: Vec<u8>| {
        [true, false].map(|sent| Event {
            time_us,
            direction,
            sent,
            frame: frame.clone(),
            dropped: false,
        })
    };
    let mut events = Vec::new();
    let syn = tcp((SUBJECT, PEER), true, 5000, 0, flag::SYN, 0);
    events.extend(both(0, Direction::Out, syn));
    let syn_ack = tcp((PEER, SUBJECT), false, 1000, 5001, flag::SYN | flag::ACK, 0);
    events.extend(both(1, Direction::In, syn_ack));
    let ack = tcp((SUBJECT, PEER), true, 5001, 1001, flag::ACK, 0);
    events.extend(both(2, Direction::Out, ack));
    // Text 1001..1101 to the peer's own link address.
    let astray = tcp((PEER, PEER), false, 1001, 5001, flag::ACK, 100);
    events.extend(both(10, Direction::In, astray));
    // A second later the peer sends it again, to the subject this time,
    // and it is acknowledged at once.
    let again = tcp((PEER, SUBJECT), false, 1001, 5001, flag::ACK, 100);
    events.extend(both(1_000_000, Direction::In, again));
    let ack = tcp((SUBJECT, PEER), true, 5001, 1101, flag::ACK, 0);
    events.extend(both(1_000_100, Direction::Out, ack));
    let mut monitor = Monitor::default();
    monitor.check(&events);
    assert!(
        !monitor
            .violations
            .iter()
            .any(|v| v.sender == Direction::Out),
        "{:?}",
        monitor.violations
    );
    assert!(
        monitor
            .violations
            .iter()
            .any(|v| v.rule == "link-address" && v.sender == Direction::In),
        "{:?}",
        monitor.violations
    );
}
