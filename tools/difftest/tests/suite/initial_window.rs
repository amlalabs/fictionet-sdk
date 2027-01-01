use fictionet_difftest::link::Direction;
use fictionet_difftest::monitor::{Event, FirstWindow, Monitor, Violation};
use fictionet_difftest::suite::{Kind, applicable};
use fictionet_difftest::wire::{Segment, build_tcp4, flag};

/// The initial-window rules said of a sender whose first `segments` hold
/// `len` octets each: three go at once, the rest after `dupacks` duplicate
/// ACKs. Each end's MSS is 1460.
fn rules(len: usize, segments: u32, dupacks: usize) -> Vec<&'static str> {
    let found = violations(len, segments, dupacks);
    found.iter().map(|v| v.rule).collect()
}

fn violations(len: usize, segments: u32, dupacks: usize) -> Vec<Violation> {
    let mut events = Vec::new();
    let mut send = |time_us, direction, seq, ack, flags: u8, len| {
        let (macs, src, dst, sport, dport) = match direction {
            Direction::Out => (([2; 6], [4; 6]), [10, 0, 0, 1], [10, 0, 0, 2], 1000, 2000),
            Direction::In => (([4; 6], [2; 6]), [10, 0, 0, 2], [10, 0, 0, 1], 2000, 1000),
        };
        let mss = [2, 4, 0x05, 0xb4];
        let segment = Segment {
            sport,
            dport,
            seq,
            ack,
            flags,
            window: 65_535,
            options: if flags & flag::SYN == 0 {
                vec![]
            } else {
                mss.into()
            },
            payload: vec![0; len],
            ..Segment::default()
        };
        let frame = build_tcp4(macs, src, dst, &segment);
        events.extend([true, false].map(|sent| Event {
            time_us,
            direction,
            sent,
            frame: frame.clone(),
            dropped: false,
        }));
    };
    send(0, Direction::Out, 0, 0, flag::SYN, 0);
    send(1, Direction::In, 0, 1, flag::SYN | flag::ACK, 0);
    send(2, Direction::Out, 1, 1, flag::ACK, 0);
    for k in 0..segments {
        if k == 3 {
            for _ in 0..dupacks {
                send(20, Direction::In, 1, 1, flag::ACK, 0);
            }
        }
        let at = if k < 3 { 10 } else { 30 };
        send(at, Direction::Out, 1 + k * len as u32, 1, flag::ACK, len);
    }
    let mut monitor = Monitor::default();
    monitor.check(&events);
    let found = monitor.violations.into_iter();
    found
        .filter(|v| v.rule.starts_with("initial-window"))
        .collect()
}

/// RFC 3042: on each of the first two duplicate ACKs one new segment may go.
/// That is on top of the initial window, whatever the sender's SMSS is.
#[test]
fn a_segment_a_duplicate_ack_lets_go_is_not_in_the_initial_window() {
    assert_eq!(rules(1448, 4, 1), [""; 0]);
    assert_eq!(rules(1448, 5, 2), [""; 0]);
}

#[test]
fn more_than_the_duplicate_acks_let_go_is_said() {
    // Four segments may go at an SMSS of 1000, three at the peer's 1460.
    assert_eq!(rules(1000, 4, 0), ["initial-window-unknown-smss"]);
    assert_eq!(rules(1000, 5, 1), ["initial-window-unknown-smss"]);
    assert!(rules(1448, 5, 1).contains(&"initial-window-segments"));
    assert!(rules(1448, 6, 2).contains(&"initial-window-segments"));
}

/// Whether a stack breaks a MUST with `segments` full segments at the start.
fn refused(kind: Kind, segments: u32) -> bool {
    let found = violations(1448, segments, 0).into_iter();
    found.map(|v| applicable(v, kind)).any(|v| v.must())
}

/// `rfc/tcp/DEVIATIONS.md`, "The initial window is ten segments": Fictionet's
/// is ten and no more. Another stack is held to RFC 5681 3.1.
#[test]
fn fictionet_may_start_with_ten_segments_and_not_with_eleven() {
    assert!(!refused(Kind::Ours, 10));
    assert!(refused(Kind::Ours, 11));
}

/// RFC 5681 3.1: after a lost SYN or SYN,ACK the initial window "MUST be one
/// segment", for Fictionet too.
#[test]
fn after_a_lost_syn_fictionet_may_not_start_with_two() {
    let first = Violation {
        first_window: Some(FirstWindow {
            segments: 2,
            octets: 2896,
            syn_resends: 1,
        }),
        ..Violation::new("initial-window-syn-lost", Direction::Out, 0, String::new())
    };
    assert!(applicable(first, Kind::Ours).must());
}
