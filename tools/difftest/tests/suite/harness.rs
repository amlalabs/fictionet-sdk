//! The harness checked on its own: smoltcp against smoltcp over a link
//! that loses, duplicates and reorders must come out clean (so a failure
//! the suite reports is the stack's, not the harness's), and the monitor
//! must catch a sequence gap it is shown.
#![allow(missing_docs)]

use fictionet_difftest::app::{NO_SOURCE, Role};
use fictionet_difftest::dst::judge::TENTATIVE_US;
use fictionet_difftest::dst::plan::{DrawSettings, generate};
use fictionet_difftest::dst::{self, Pairing, PeerKind, Shared};
use fictionet_difftest::link::Direction;
use fictionet_difftest::monitor::{Event, Monitor};
use fictionet_difftest::run::{self, SimPeer};
use fictionet_difftest::scenarios::{self, peer_host, subject_host};
use fictionet_difftest::smol;
use fictionet_difftest::stack::TcpState;
use fictionet_difftest::suite::{Kind, Turns};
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

/// A dial while the host's only IPv6 address is under its duplicate test has
/// no source, so the stack refuses it and sends no TCP (RFC 4862 5.4). Once
/// the test is over the same dial opens and its SYN leaves.
#[test]
fn a_dial_is_refused_until_the_ipv6_address_is_tested() {
    let all = scenarios::all();
    let (index, scenario) = all
        .iter()
        .enumerate()
        .find(|(_, s)| s.name == "active-open-v6")
        .expect("the scenario");
    let plan = scenario.plan(index, 3);
    let Role::Connect(remote, local) = plan.subject.role else {
        panic!("the stack under test dials");
    };
    let mut host = Kind::Ours.make(&subject_host(3), &Turns::default());
    let socket = host.tcp_socket(&plan.subject.tcp);
    let (mut now, mut out) = (0, Vec::new());
    while let Err(refusal) = host.tcp_connect(socket, remote, local) {
        assert_eq!(refusal, NO_SOURCE);
        host.poll(now, &mut out);
        now = host.poll_at(now).expect("the test ends").max(now + 1);
        host.poll(now, &mut out);
        assert!(now < TENTATIVE_US, "the address is still under test");
    }
    let segments = |frames: &[Vec<u8>]| {
        frames
            .iter()
            .filter_map(|f| wire::parse(f))
            .filter(|f| {
                matches!(&f.packet, wire::Packet::Ip(ip)
                    if matches!(ip.transport, wire::Transport::Tcp(_)))
            })
            .count()
    };
    // One retransmission timer (1 s) after the question, at the soonest.
    assert!(now >= 1_000_000, "the test took {now} us");
    assert_eq!(segments(&out), 0);
    assert_eq!(host.tcp_state(socket), TcpState::SynSent);
}

/// The programs of these scenarios dial again until the address is tested,
/// so each connection opens, moves its octets and closes.
#[test]
fn the_scenarios_that_dial_over_ipv6_open_their_connections() {
    let all = scenarios::all();
    for (index, scenario) in all
        .iter()
        .enumerate()
        .filter(|(_, s)| s.name.contains("-v6"))
    {
        for peer in [Kind::Smol, Kind::Ours] {
            let plan = scenario.plan(index, 3);
            let mut subject = Kind::Ours.make(&subject_host(3), &Turns::default());
            let mut peer = SimPeer::new(peer.make(&peer_host(4), &Turns::default()));
            let outcome = run::run(&plan, subject.as_mut(), &mut peer);
            let problems = scenarios::verdict(scenario, &outcome);
            assert!(problems.is_empty(), "{}: {problems:?}", scenario.name);
        }
    }
}

/// Seeds of DST round 601 on links under 1280 octets, which carry no
/// IPv6: both hosts run, and connections over IPv4 are synchronized.
#[test]
fn a_link_under_1280_octets_runs_its_ipv4_traffic() {
    let mut synchronized = 0;
    for seed in [
        300_009_312_176,
        300_009_312_207,
        300_009_312_307,
        300_009_312_338,
    ] {
        let scenario = generate(seed, 300, &DrawSettings::default());
        assert!(scenario.mtu < 1280, "seed {seed}: MTU {}", scenario.mtu);
        for peer in [Kind::Smol, Kind::Ours] {
            let pairing = Pairing {
                subject: Kind::Ours,
                peer: PeerKind::Sim(peer),
            };
            let (outcome, judged) = dst::run_sim(&scenario, pairing, &Shared::default());
            for finding in &judged.findings {
                assert!(
                    !finding.rule.contains("panic"),
                    "seed {seed}: {}",
                    finding.detail
                );
            }
            synchronized += outcome.subject.iter().filter(|c| c.synchronized()).count();
        }
    }
    assert!(synchronized > 0);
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

/// A segment of the connection between the stack under test (`out`,
/// 10.0.0.1:1000 at [2; 6]) and its peer (10.0.0.2:2000 at [4; 6]), with
/// a window and raw options.
fn seg(
    out: bool,
    seq: u32,
    ack: u32,
    flags: u8,
    window: u16,
    len: usize,
    options: &[u8],
) -> Vec<u8> {
    let (macs, src, dst, sport, dport) = if out {
        (([2; 6], [4; 6]), [10, 0, 0, 1], [10, 0, 0, 2], 1000, 2000)
    } else {
        (([4; 6], [2; 6]), [10, 0, 0, 2], [10, 0, 0, 1], 2000, 1000)
    };
    let segment = Segment {
        sport,
        dport,
        seq,
        ack,
        flags,
        window,
        options: options.to_vec(),
        payload: vec![0; len],
        ..Segment::default()
    };
    wire::build_tcp4(macs, src, dst, &segment)
}

/// Sent and delivered at once.
fn both(log: &mut Vec<Event>, time_us: i64, out: bool, frame: &[u8]) {
    let direction = if out { Direction::Out } else { Direction::In };
    for sent in [true, false] {
        log.push(Event {
            time_us,
            direction,
            sent,
            frame: frame.to_vec(),
            dropped: false,
        });
    }
}

/// The stack under test opens (ISS 0) to a peer (ISN 5000) that offers
/// MSS 1000 and a window of `window`.
fn opened(window: u16) -> Vec<Event> {
    opened_mss(window, 1000)
}

/// As [`opened`], with both sides offering MSS `mss`.
fn opened_mss(window: u16, mss: u16) -> Vec<Event> {
    let [hi, lo] = mss.to_be_bytes();
    let option = [2, 4, hi, lo];
    let mut log = Vec::new();
    both(
        &mut log,
        0,
        true,
        &seg(true, 0, 0, flag::SYN, 65535, 0, &option),
    );
    let syn_ack = seg(false, 5000, 1, flag::SYN | flag::ACK, window, 0, &option);
    both(&mut log, 1, false, &syn_ack);
    both(
        &mut log,
        2,
        true,
        &seg(true, 1, 5001, flag::ACK, 65535, 0, &[]),
    );
    log
}

/// The stack under test's segments of `lens` octets, back to back from
/// sequence 1 at time 10, on a connection opened with MSS `mss`.
fn flight(mss: u16, lens: &[usize]) -> Vec<Event> {
    let mut log = opened_mss(65535, mss);
    let mut seq = 1u32;
    for len in lens {
        both(
            &mut log,
            10,
            true,
            &seg(true, seq, 5001, flag::ACK, 65535, *len, &[]),
        );
        seq += *len as u32;
    }
    log
}

fn rules(log: &[Event]) -> Vec<&'static str> {
    let mut monitor = Monitor::default();
    monitor.check(log);
    monitor
        .violations
        .iter()
        .filter(|v| v.sender == Direction::Out)
        .map(|v| v.rule)
        .collect()
}

#[test]
fn stale_timestamps_do_not_start_ack_deadlines() {
    let timestamped = |out, seq, ack, flags, len, stamp: u32, echo: u32| {
        let mut options = vec![8, 10];
        options.extend(stamp.to_be_bytes());
        options.extend(echo.to_be_bytes());
        seg(out, seq, ack, flags, 65535, len, &options)
    };

    for (delayed_stamp, late_ack) in [(19, false), (20, true)] {
        let mut log = Vec::new();
        both(
            &mut log,
            0,
            true,
            &timestamped(true, 0, 0, flag::SYN, 0, 10, 0),
        );
        both(
            &mut log,
            1,
            false,
            &timestamped(false, 5000, 1, flag::SYN | flag::ACK, 0, 18, 10),
        );
        both(
            &mut log,
            2,
            true,
            &timestamped(true, 1, 5001, flag::ACK, 0, 11, 18),
        );
        both(
            &mut log,
            10,
            false,
            &timestamped(false, 5001, 1, flag::ACK, 100, 20, 11),
        );
        both(
            &mut log,
            11,
            true,
            &timestamped(true, 1, 5101, flag::ACK, 0, 12, 20),
        );
        both(
            &mut log,
            12,
            false,
            &timestamped(false, 5101, 1, flag::ACK, 100, delayed_stamp, 11),
        );
        both(
            &mut log,
            1_000_000,
            false,
            &timestamped(false, 5101, 1, flag::ACK, 100, 21, 12),
        );
        both(
            &mut log,
            1_000_100,
            true,
            &timestamped(true, 1, 5201, flag::ACK, 0, 13, 21),
        );
        let violations = rules(&log);
        assert_eq!(
            violations.contains(&"ack-delay"),
            late_ack,
            "{violations:?}"
        );
        assert!(!violations.contains(&"ack-unsent"), "{violations:?}");
    }
}

/// RFC 9293 3.8.6, SHLD-15: new data past the edge the peer gave last
/// (after it moved left) is flagged "window-now"; old data resent is not,
/// and neither is new data within the edge.
#[test]
fn new_data_past_a_shrunk_window_is_flagged() {
    let mut log = opened(8000);
    // 1..4001 sent (four segments), then the peer acknowledges 1001 and
    // offers 2000: the edge moves from 8001 to 3001.
    for (i, s) in [1u32, 1001, 2001, 3001].iter().enumerate() {
        both(
            &mut log,
            10 + i as i64,
            true,
            &seg(true, *s, 5001, flag::ACK, 65535, 1000, &[]),
        );
    }
    both(
        &mut log,
        20,
        false,
        &seg(false, 5001, 1001, flag::ACK, 2000, 0, &[]),
    );
    // Old data resent past the new edge: allowed (SHLD-16 is about it).
    both(
        &mut log,
        30,
        true,
        &seg(true, 3001, 5001, flag::ACK, 65535, 1000, &[]),
    );
    assert!(rules(&log).is_empty(), "{:?}", rules(&log));
    // New data past the edge: flagged.
    both(
        &mut log,
        40,
        true,
        &seg(true, 4001, 5001, flag::ACK, 65535, 1000, &[]),
    );
    assert!(rules(&log).contains(&"window-now"), "{:?}", rules(&log));
}

/// A segment not at RCV.NXT may have been dropped, so it never moves the
/// edge left: new data within the edge before it is not flagged.
#[test]
fn a_segment_off_rcv_nxt_does_not_shrink_the_window() {
    let mut log = opened(8000);
    both(
        &mut log,
        10,
        true,
        &seg(true, 1, 5001, flag::ACK, 65535, 1000, &[]),
    );
    // SEG.SEQ 9000 is far ahead of the stack's RCV.NXT 5001.
    both(
        &mut log,
        20,
        false,
        &seg(false, 9000, 1001, flag::ACK, 1000, 0, &[]),
    );
    both(
        &mut log,
        30,
        true,
        &seg(true, 1001, 5001, flag::ACK, 65535, 1000, &[]),
    );
    both(
        &mut log,
        31,
        true,
        &seg(true, 2001, 5001, flag::ACK, 65535, 1000, &[]),
    );
    assert!(!rules(&log).contains(&"window-now"), "{:?}", rules(&log));
}

/// RFC 5681 3.1: with MSS 1000, IW is min(4000, max(2000, 4380)) = 4000:
/// four segments before an ACK are fine, five are flagged.
#[test]
fn more_than_the_initial_window_is_flagged() {
    let mut log = opened(65535);
    for i in 0..4u32 {
        both(
            &mut log,
            10,
            true,
            &seg(true, 1 + i * 1000, 5001, flag::ACK, 65535, 1000, &[]),
        );
    }
    assert!(rules(&log).is_empty(), "{:?}", rules(&log));
    both(
        &mut log,
        10,
        true,
        &seg(true, 4001, 5001, flag::ACK, 65535, 1000, &[]),
    );
    assert!(rules(&log).contains(&"initial-window"), "{:?}", rules(&log));
}

/// RFC 5681 3.1 with SMSS 1500 (the largest segment equals the peer's
/// MSS): IW is 3 segments, 3 * 1500 = 4500 octets. Three full segments
/// are compliant; the old rule, min(4*SMSS, max(2*SMSS, 4380)) from RFC
/// 3390, flagged them at 4380.
#[test]
fn three_segments_at_smss_1500_are_compliant() {
    let log = flight(1500, &[1500, 1500, 1500]);
    assert!(rules(&log).is_empty(), "{:?}", rules(&log));
    let log = flight(1500, &[1500, 1500, 1500, 1500]);
    let r = rules(&log);
    assert!(r.contains(&"initial-window-segments"), "{r:?}");
    assert!(r.contains(&"initial-window"), "{r:?}");
}

/// RFC 5681 3.1 with SMSS 1200: IW is 3 segments, 3600 octets. 4200
/// octets in four segments is flagged on both counts (the old rule let
/// up to 4380 through).
#[test]
fn more_than_3600_at_smss_1200_is_flagged() {
    let log = flight(1200, &[1200, 1200, 1200]);
    assert!(rules(&log).is_empty(), "{:?}", rules(&log));
    let log = flight(1200, &[1200, 1200, 1200, 600]);
    let r = rules(&log);
    assert!(r.contains(&"initial-window-segments"), "{r:?}");
    assert!(r.contains(&"initial-window"), "{r:?}");
}

/// With the peer offering 1460 and the largest segment 1000, the sender's
/// SMSS is anywhere in 1000..=1460. Four segments of 1000 are compliant
/// for an SMSS up to 1095, so they are a note, not a MUST failure. Four
/// segments when the largest is 1200 are over the 3 any SMSS from 1200
/// up allows: a MUST failure.
#[test]
fn an_unknown_smss_is_judged_by_the_most_it_allows() {
    let log = flight(1460, &[1000, 1000, 1000, 1000]);
    let mut monitor = Monitor::default();
    monitor.check(&log);
    let out: Vec<_> = monitor
        .violations
        .iter()
        .filter(|v| v.sender == Direction::Out)
        .collect();
    assert_eq!(out.len(), 1, "{out:?}");
    assert_eq!(out[0].rule, "initial-window-unknown-smss");
    assert!(!out[0].must());

    let log = flight(1460, &[1200, 1200, 1200, 1000]);
    let r = rules(&log);
    assert!(r.contains(&"initial-window-segments"), "{r:?}");
    assert!(!r.contains(&"initial-window-unknown-smss"), "{r:?}");
}

/// A zero-window probe goes by the probe timer whatever cwnd is (RFC 9293
/// 3.8.6.1): with SMSS 1460, a probe and then three full segments when
/// the window opens are not four segments of initial window.
#[test]
fn a_zero_window_probe_is_not_part_of_the_initial_window() {
    let mut log = opened_mss(0, 1460);
    both(
        &mut log,
        1_000_000,
        true,
        &seg(true, 1, 5001, flag::ACK, 65535, 1, &[]),
    );
    both(
        &mut log,
        1_000_001,
        false,
        &seg(false, 5001, 1, flag::ACK, 0, 0, &[]),
    );
    both(
        &mut log,
        2_000_000,
        false,
        &seg(false, 5001, 1, flag::ACK, 65535, 0, &[]),
    );
    for s in [1, 1461, 2921] {
        both(
            &mut log,
            2_000_001,
            true,
            &seg(true, s, 5001, flag::ACK, 65535, 1460, &[]),
        );
    }
    assert!(rules(&log).is_empty(), "{:?}", rules(&log));
}

/// RFC 5681 3.1: after a resend by the timer (nothing came for a second),
/// one segment until new data is acknowledged; after duplicate ACKs (fast
/// retransmit) the loss window does not apply.
#[test]
fn more_than_one_segment_after_a_timeout_is_flagged() {
    let flight = |log: &mut Vec<Event>| {
        for i in 0..3u32 {
            both(
                log,
                10,
                true,
                &seg(true, 1 + i * 1000, 5001, flag::ACK, 65535, 1000, &[]),
            );
        }
    };
    let mut log = opened(65535);
    flight(&mut log);
    both(
        &mut log,
        1_000_000,
        true,
        &seg(true, 1, 5001, flag::ACK, 65535, 1000, &[]),
    );
    both(
        &mut log,
        1_000_000,
        true,
        &seg(true, 1001, 5001, flag::ACK, 65535, 1000, &[]),
    );
    assert!(rules(&log).contains(&"loss-window"), "{:?}", rules(&log));

    let mut log = opened(65535);
    flight(&mut log);
    for t in [20, 21, 22] {
        both(
            &mut log,
            t,
            false,
            &seg(false, 5001, 1, flag::ACK, 65535, 0, &[]),
        );
    }
    both(
        &mut log,
        23,
        true,
        &seg(true, 1, 5001, flag::ACK, 65535, 1000, &[]),
    );
    both(
        &mut log,
        23,
        true,
        &seg(true, 3001, 5001, flag::ACK, 65535, 1000, &[]),
    );
    assert!(!rules(&log).contains(&"loss-window"), "{:?}", rules(&log));
}

/// An ACK of nothing new delivered after the first segment went and
/// before the rest, then a second of quiet: the 50 ms heuristic takes
/// the resend for the timer's, but the wire does not identify it (the
/// ACK came after the resent segment first went), so the verdict is a
/// note that says so.
#[test]
fn a_resend_the_wire_does_not_tie_to_the_timer_is_a_note() {
    let mut log = opened(65535);
    both(
        &mut log,
        10,
        true,
        &seg(true, 1, 5001, flag::ACK, 65535, 1000, &[]),
    );
    both(
        &mut log,
        15,
        false,
        &seg(false, 5001, 1, flag::ACK, 65535, 0, &[]),
    );
    for s in [1001, 2001] {
        both(
            &mut log,
            20,
            true,
            &seg(true, s, 5001, flag::ACK, 65535, 1000, &[]),
        );
    }
    for at in [1_000_000, 1_000_001] {
        let s = if at == 1_000_000 { 1 } else { 1001 };
        both(
            &mut log,
            at,
            true,
            &seg(true, s, 5001, flag::ACK, 65535, 1000, &[]),
        );
    }
    let mut monitor = Monitor::default();
    monitor.check(&log);
    let v: Vec<_> = monitor
        .violations
        .iter()
        .filter(|v| v.rule.starts_with("loss-window"))
        .collect();
    assert_eq!(v.len(), 1, "{v:?}");
    assert_eq!(v[0].rule, "loss-window-inferred");
    assert!(!v[0].must());
    assert!(v[0].detail.contains("50 ms"), "{}", v[0].detail);
}

/// A zero-window probe sent again looks like a keep-alive, but its octet
/// is not acknowledged: probes at flat intervals are caught by the backoff
/// check (RFC 9293 3.8.6.1 SHLD-30); keep-alives are not.
#[test]
fn zero_window_probes_are_held_to_backoff_and_keep_alives_are_not() {
    let probes = |acked: bool| {
        let mut log = opened(1000);
        both(
            &mut log,
            10,
            true,
            &seg(true, 1, 5001, flag::ACK, 65535, 1000, &[]),
        );
        let ack = if acked { 1002 } else { 1001 };
        both(
            &mut log,
            20,
            false,
            &seg(false, 5001, 1001, flag::ACK, 0, 0, &[]),
        );
        // The octet at 1001 goes once a second.
        for k in 0..4 {
            let at = 1_000_000 * (k + 1);
            both(
                &mut log,
                at,
                true,
                &seg(true, 1001, 5001, flag::ACK, 65535, 1, &[]),
            );
            both(
                &mut log,
                at + 1,
                false,
                &seg(false, 5001, ack, flag::ACK, 0, 0, &[]),
            );
        }
        let mut monitor = Monitor::default();
        monitor.check(&log);
        monitor.flat_backoff("10.0.0.1".parse().unwrap())
    };
    assert!(!probes(false).is_empty(), "flat probes not caught");
    assert!(probes(true).is_empty(), "keep-alives held to backoff");
}

/// RFC 9293 3.10.7.4: an ACK of something not yet sent is dropped, so its
/// window moves nothing: data past the real edge is still flagged.
#[test]
fn an_ack_of_unsent_data_moves_no_edge() {
    let mut log = opened(2000);
    both(
        &mut log,
        10,
        true,
        &seg(true, 1, 5001, flag::ACK, 65535, 1000, &[]),
    );
    both(
        &mut log,
        20,
        false,
        &seg(false, 5001, 900_000, flag::ACK, 65535, 0, &[]),
    );
    both(
        &mut log,
        30,
        true,
        &seg(true, 1001, 5001, flag::ACK, 65535, 1000, &[]),
    );
    assert!(rules(&log).is_empty(), "{:?}", rules(&log));
    both(
        &mut log,
        31,
        true,
        &seg(true, 2001, 5001, flag::ACK, 65535, 1000, &[]),
    );
    assert!(rules(&log).contains(&"window"), "{:?}", rules(&log));
}

/// The SYN,ACK's window is the first SND.WND (RFC 9293 3.10.7.3: "SND.WND
/// <- SEG.WND"): data past it is flagged though no later ACK came.
#[test]
fn the_syn_ack_window_is_an_edge() {
    let mut log = opened(3000);
    for i in 0..3u32 {
        both(
            &mut log,
            10,
            true,
            &seg(true, 1 + i * 1000, 5001, flag::ACK, 65535, 1000, &[]),
        );
    }
    assert!(rules(&log).is_empty(), "{:?}", rules(&log));
    both(
        &mut log,
        10,
        true,
        &seg(true, 3001, 5001, flag::ACK, 65535, 1000, &[]),
    );
    assert!(rules(&log).contains(&"window"), "{:?}", rules(&log));
}

/// A probe series ends when the window opens again, even below the
/// largest edge offered before: a full segment sent at once then is not
/// a resend of the probe timer.
#[test]
fn a_window_that_opens_again_ends_the_probe_series() {
    let mut log = opened(8000);
    both(
        &mut log,
        10,
        true,
        &seg(true, 1, 5001, flag::ACK, 65535, 1000, &[]),
    );
    // The window shuts at 1001 (the edge moves left from 8001).
    both(
        &mut log,
        20,
        false,
        &seg(false, 5001, 1001, flag::ACK, 0, 0, &[]),
    );
    both(
        &mut log,
        30,
        true,
        &seg(true, 1001, 5001, flag::ACK, 65535, 1000, &[]),
    );
    both(
        &mut log,
        1_000_000,
        true,
        &seg(true, 1001, 5001, flag::ACK, 65535, 1, &[]),
    );
    both(
        &mut log,
        1_000_001,
        false,
        &seg(false, 5001, 1001, flag::ACK, 0, 0, &[]),
    );
    // It opens to 2000 (edge 3001, below 8001) and the segment goes at once.
    both(
        &mut log,
        2_000_000,
        false,
        &seg(false, 5001, 1001, flag::ACK, 2000, 0, &[]),
    );
    both(
        &mut log,
        2_000_001,
        true,
        &seg(true, 1001, 5001, flag::ACK, 65535, 1000, &[]),
    );
    let mut monitor = Monitor::default();
    monitor.check(&log);
    let flat = monitor.flat_backoff("10.0.0.1".parse().unwrap());
    assert!(flat.is_empty(), "{flat:?}");
}

/// The stack under test sends its SYN twice (the first taken as lost),
/// then a flight of `segments` segments of 1000 octets before any ACK.
fn flight_after_syn_resent(segments: u32) -> Vec<Event> {
    let option = [2, 4, 0x03, 0xe8];
    let mut log = Vec::new();
    let syn = seg(true, 0, 0, flag::SYN, 65535, 0, &option);
    both(&mut log, 0, true, &syn);
    both(&mut log, 1_000_000, true, &syn);
    let syn_ack = seg(false, 5000, 1, flag::SYN | flag::ACK, 65535, 0, &option);
    both(&mut log, 1_000_001, false, &syn_ack);
    both(
        &mut log,
        1_000_002,
        true,
        &seg(true, 1, 5001, flag::ACK, 65535, 0, &[]),
    );
    for i in 0..segments {
        both(
            &mut log,
            1_000_010,
            true,
            &seg(true, 1 + i * 1000, 5001, flag::ACK, 65535, 1000, &[]),
        );
    }
    log
}

/// RFC 5681 3.1: "if the SYN or SYN/ACK is lost, the initial window used
/// by a sender after a correctly transmitted SYN MUST be one segment
/// consisting of at most SMSS bytes": after a SYN sent again, one segment
/// before the first ACK of data is compliant and two are flagged; without
/// the second SYN two are compliant.
#[test]
fn more_than_one_segment_after_a_resent_syn_is_flagged() {
    let r = rules(&flight_after_syn_resent(1));
    assert!(r.is_empty(), "{r:?}");
    let r = rules(&flight_after_syn_resent(2));
    assert_eq!(r, vec!["initial-window-syn-lost"]);
    let r = rules(&flight(1000, &[1000, 1000]));
    assert!(r.is_empty(), "{r:?}");
}
