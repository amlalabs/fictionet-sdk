//! Single behaviors, each stated by RFC 9002 in words. The section is
//! named with each.

use fictionet_quic::recovery::{
    Error, GRANULARITY, Gave, INITIAL_RTT, Input, NewReno, Output, Packet, Role, Space,
};

use crate::schedule::Run;

const DATAGRAM: u16 = 1200;
const MILLI: u64 = 1_000_000;

fn run(role: Role) -> Run<NewReno> {
    Run::new(role, NewReno::new(DATAGRAM))
}

/// A server whose handshake is confirmed, with a max_ack_delay of 25 ms.
fn confirmed() -> Run<NewReno> {
    let mut run = run(Role::Server);
    run.step(Input::HandshakeKeys).unwrap();
    run.step(Input::MaxAckDelay(25 * MILLI)).unwrap();
    run.step(Input::Confirmed).unwrap();
    run
}

fn packet(space: Space, number: u64) -> Packet {
    Packet {
        space,
        number,
        bytes: DATAGRAM,
        ack_eliciting: true,
        in_flight: true,
    }
}

fn send(run: &mut Run<NewReno>, space: Space, number: u64) -> Output {
    run.step(Input::Sent(packet(space, number))).unwrap()
}

fn wait(run: &mut Run<NewReno>, nanos: u64) -> Output {
    run.now += nanos;
    run.step(Input::Time).unwrap()
}

fn ack(run: &mut Run<NewReno>, space: Space, first: u64, last: u64) -> Output {
    run.ack(space, &[(first, last)], 0, None).unwrap()
}

fn lost(told: &[Gave]) -> Vec<u64> {
    told.iter()
        .filter_map(|told| match told {
            Gave::Lost { number, .. } => Some(*number),
            _ => None,
        })
        .collect()
}

/// Section 6.1.1: a packet is lost once a packet sent kPacketThreshold
/// after it is acknowledged, and not before.
#[test]
fn a_packet_three_behind_an_acknowledged_one_is_lost() {
    let mut run = confirmed();
    for number in 1..=6 {
        send(&mut run, Space::Application, number);
    }
    wait(&mut run, 10 * MILLI);
    ack(&mut run, Space::Application, 4, 4);
    assert_eq!(lost(&run.drain()), [1]);
    ack(&mut run, Space::Application, 6, 6);
    assert_eq!(lost(&run.drain()), [2, 3]);
}

/// Section 6.1.2: a packet sent before an acknowledged one is lost once
/// 9/8 of the larger of the latest and smoothed RTT has passed since it
/// was sent, and the timer is set for that moment.
#[test]
fn a_packet_is_lost_when_the_time_threshold_passes() {
    let mut run = confirmed();
    let sent_at = run.now;
    send(&mut run, Space::Application, 1);
    send(&mut run, Space::Application, 2);
    wait(&mut run, 40 * MILLI);
    let output = ack(&mut run, Space::Application, 2, 2);
    assert_eq!(lost(&run.drain()), []);
    // The first sample makes both RTTs 40 ms.
    let due = sent_at + 40 * MILLI * 9 / 8;
    assert_eq!(output.deadline.map(|at| at.0), Some(due));

    run.now = due - 1;
    run.step(Input::Time).unwrap();
    assert_eq!(lost(&run.drain()), []);
    run.now = due;
    let output = run.step(Input::Time).unwrap();
    assert_eq!(lost(&run.drain()), [1]);
    // Nothing is left to wait for.
    assert_eq!(output.deadline, None);
    assert_eq!(output.in_flight, 0);
}

/// Section 6.2.1: the PTO is the sum of smoothed_rtt, the larger of
/// 4 * rttvar and kGranularity, and max_ack_delay. It runs from the last
/// ack-eliciting packet, and doubles each time it runs out. Each time, a
/// probe is asked for.
#[test]
fn the_probe_timeout_doubles() {
    let mut run = confirmed();
    let sent_at = run.now;
    let output = send(&mut run, Space::Application, 1);
    let pto = INITIAL_RTT + (4 * (INITIAL_RTT / 2)).max(GRANULARITY) + 25 * MILLI;
    assert_eq!(output.deadline.map(|at| at.0), Some(sent_at + pto));
    for count in 1..=5u32 {
        let due = run.deadline().unwrap();
        assert_eq!(due - sent_at, pto << (count - 1));
        run.now = due;
        let output = run.step(Input::Time).unwrap();
        assert!(output.ready);
        assert_eq!(run.machine.pto_count(), count);
        assert_eq!(run.drain(), [Gave::Probe(Space::Application)]);
        // The packet is not lost by the timeout alone.
        assert_eq!(output.in_flight, u64::from(DATAGRAM));
    }
}

/// Section 6.2.1: the backoff is reset when an acknowledgment comes.
#[test]
fn an_acknowledgment_resets_the_backoff() {
    let mut run = confirmed();
    send(&mut run, Space::Application, 1);
    for _ in 0..3 {
        run.now = run.deadline().unwrap();
        run.step(Input::Time).unwrap();
    }
    assert_eq!(run.machine.pto_count(), 3);
    send(&mut run, Space::Application, 2);
    ack(&mut run, Space::Application, 2, 2);
    assert_eq!(run.machine.pto_count(), 0);
}

/// Section 6.2.1: no PTO for the application space until the handshake is
/// confirmed. Then one is set.
#[test]
fn application_data_waits_for_the_handshake() {
    let mut run = run(Role::Server);
    let output = send(&mut run, Space::Application, 1);
    assert_eq!(output.deadline, None);
    // A handshake packet in flight has its own timer.
    let output = send(&mut run, Space::Handshake, 1);
    let handshake_due = output.deadline.unwrap();
    wait(&mut run, MILLI);
    let output = send(&mut run, Space::Application, 2);
    assert_eq!(output.deadline, Some(handshake_due));

    run.step(Input::Discard(Space::Handshake)).unwrap();
    assert_eq!(run.deadline(), None);
    let output = run.step(Input::Confirmed).unwrap();
    assert!(output.deadline.is_some());
}

/// Section 6.2.2.1: a client with nothing in flight keeps a timer until
/// the server has validated its address, and probes with an Initial
/// packet, or a Handshake packet once it has the keys.
#[test]
fn a_client_probes_until_its_address_is_validated() {
    let mut run = run(Role::Client);
    send(&mut run, Space::Initial, 1);
    wait(&mut run, 20 * MILLI);
    let output = ack(&mut run, Space::Initial, 1, 1);
    run.drain();
    assert_eq!(output.in_flight, 0);
    let due = output.deadline.expect("the client stays armed");

    run.now = due.0;
    run.step(Input::Time).unwrap();
    assert_eq!(run.drain(), [Gave::Probe(Space::Initial)]);

    run.step(Input::HandshakeKeys).unwrap();
    run.now = run.deadline().unwrap();
    run.step(Input::Time).unwrap();
    assert_eq!(run.drain(), [Gave::Probe(Space::Handshake)]);

    // An acknowledgment in the handshake space shows the address is
    // validated: with nothing in flight there is nothing to wait for.
    send(&mut run, Space::Handshake, 1);
    let output = ack(&mut run, Space::Handshake, 1, 1);
    assert_eq!(output.deadline, None);
}

/// Section 6.2.2.1: a server with nothing in flight has no timer.
#[test]
fn a_server_with_nothing_in_flight_is_not_armed() {
    let mut run = run(Role::Server);
    send(&mut run, Space::Initial, 1);
    let output = ack(&mut run, Space::Initial, 1, 1);
    assert_eq!(output.deadline, None);
}

/// Section 6.2.2.1 and Appendix A.6: a server at its anti-amplification
/// limit has no PTO, and a datagram that lifts the limit sets it again.
#[test]
fn a_blocked_server_is_not_armed() {
    let mut run = run(Role::Server);
    let armed = send(&mut run, Space::Initial, 1).deadline;
    assert!(armed.is_some());
    assert_eq!(run.step(Input::Blocked(true)).unwrap().deadline, None);
    assert_eq!(run.step(Input::Blocked(false)).unwrap().deadline, armed);
}

/// Section 2 and Appendix A.5: a packet with only ACK frames is not in
/// flight and sets no timer. Its acknowledgment gives no RTT sample.
#[test]
fn an_ack_only_packet_is_not_in_flight() {
    let mut run = confirmed();
    let output = run
        .step(Input::Sent(Packet {
            ack_eliciting: false,
            in_flight: false,
            ..packet(Space::Application, 1)
        }))
        .unwrap();
    assert_eq!(output.in_flight, 0);
    assert_eq!(output.deadline, None);
    wait(&mut run, 30 * MILLI);
    ack(&mut run, Space::Application, 1, 1);
    assert_eq!(
        run.drain(),
        [Gave::Acked {
            space: Space::Application,
            number: 1
        }]
    );
    assert_eq!(run.machine.rtt().first, None);
}

/// Section 5.1: a sample is taken only when the largest acknowledged
/// packet is newly acknowledged.
#[test]
fn no_sample_without_the_largest_newly_acknowledged() {
    let mut run = confirmed();
    send(&mut run, Space::Application, 1);
    send(&mut run, Space::Application, 2);
    wait(&mut run, 30 * MILLI);
    ack(&mut run, Space::Application, 2, 2);
    let first = *run.machine.rtt();
    assert_eq!(first.latest, 30 * MILLI);
    run.now += 2 * MILLI;
    // Packet 1 is newly acknowledged, but the largest, 2, is not.
    ack(&mut run, Space::Application, 1, 2);
    assert_eq!(*run.machine.rtt(), first);
}

/// Section 5.3: the first sample sets smoothed_rtt to it and rttvar to
/// half of it. Later, the acknowledgment delay is taken off, limited to
/// max_ack_delay, and never below min_rtt.
#[test]
fn the_round_trip_estimate() {
    let mut run = confirmed();
    send(&mut run, Space::Application, 1);
    wait(&mut run, 100 * MILLI);
    run.ack(Space::Application, &[(1, 1)], 80 * MILLI, None)
        .unwrap();
    let rtt = *run.machine.rtt();
    assert_eq!(
        (rtt.smoothed, rtt.var, rtt.min),
        (100 * MILLI, 50 * MILLI, 100 * MILLI)
    );

    // 160 ms measured with 60 ms of delay reported. Only max_ack_delay,
    // 25 ms, is taken off: the adjusted sample is 135 ms.
    send(&mut run, Space::Application, 2);
    wait(&mut run, 160 * MILLI);
    run.ack(Space::Application, &[(2, 2)], 60 * MILLI, None)
        .unwrap();
    let rtt = *run.machine.rtt();
    assert_eq!(rtt.latest, 160 * MILLI);
    assert_eq!(rtt.min, 100 * MILLI);
    assert_eq!(rtt.smoothed, (7 * 100 + 135) * MILLI / 8);
    assert_eq!(rtt.var, (3 * 50 + 35) * MILLI / 4);

    // 110 ms measured with 20 ms of delay: taking it off would go under
    // min_rtt, so the sample is used whole.
    let before = rtt.smoothed;
    send(&mut run, Space::Application, 3);
    wait(&mut run, 110 * MILLI);
    run.ack(Space::Application, &[(3, 3)], 20 * MILLI, None)
        .unwrap();
    assert_eq!(run.machine.rtt().smoothed, (7 * before + 110 * MILLI) / 8);
}

/// Section 7.3.2: one reduction for one recovery period. Losses of
/// packets sent before the period began do not reduce the window again.
/// The loss of a packet sent after it began does.
#[test]
fn one_reduction_for_each_recovery_period() {
    let mut run = confirmed();
    for number in 1..=10 {
        send(&mut run, Space::Application, number);
    }
    let start = run.last.unwrap().window;
    wait(&mut run, 10 * MILLI);
    let output = ack(&mut run, Space::Application, 4, 4);
    assert_eq!(output.window, start / 2);
    // Packets 2 and 3 were sent before the period began.
    let output = ack(&mut run, Space::Application, 6, 6);
    assert_eq!(lost(&run.drain()), [1, 2, 3]);
    assert_eq!(output.window, start / 2);

    wait(&mut run, MILLI);
    for number in 11..=14 {
        send(&mut run, Space::Application, number);
    }
    wait(&mut run, 10 * MILLI);
    let output = ack(&mut run, Space::Application, 14, 14);
    assert!(lost(&run.drain()).contains(&11));
    assert_eq!(output.window, (start / 2 / 2).max(2 * u64::from(DATAGRAM)));
}

/// Section 7.1 and Appendix B.7: a rise of the ECN-CE count is a
/// congestion event. The same count again is not.
#[test]
fn an_ecn_mark_reduces_the_window_once() {
    let mut run = confirmed();
    for number in 1..=4 {
        send(&mut run, Space::Application, number);
    }
    let start = run.last.unwrap().window;
    wait(&mut run, 10 * MILLI);
    let output = run.ack(Space::Application, &[(1, 1)], 0, Some(1)).unwrap();
    assert_eq!(output.window, start / 2);
    wait(&mut run, MILLI);
    send(&mut run, Space::Application, 5);
    wait(&mut run, 10 * MILLI);
    let output = run.ack(Space::Application, &[(2, 5)], 0, Some(1)).unwrap();
    assert_eq!(lost(&run.drain()), []);
    assert!(output.window >= start / 2);
}

/// Section 7.6: when ack-eliciting packets sent across more than the
/// persistent congestion duration are all lost, the window collapses to
/// the minimum and slow start begins again. Here the duration is
/// 3 * (20 + 4 * 10 + 25) ms = 255 ms, and the lost packets were sent
/// 400 ms apart. The frame that shows the losses also acknowledges one
/// datagram, which slow start adds to the minimum window (Appendix A.7
/// runs OnPacketsLost, then OnPacketsAcked).
#[test]
fn persistent_congestion_collapses_the_window() {
    let mut run = confirmed();
    send(&mut run, Space::Application, 0);
    wait(&mut run, 20 * MILLI);
    ack(&mut run, Space::Application, 0, 0);
    for number in 1..=12 {
        wait(&mut run, 400 * MILLI);
        send(&mut run, Space::Application, number);
    }
    wait(&mut run, 20 * MILLI);
    let output = ack(&mut run, Space::Application, 12, 12);
    assert_eq!(lost(&run.drain()), (1..=11).collect::<Vec<u64>>());
    assert_eq!(output.window, 2 * u64::from(DATAGRAM) + u64::from(DATAGRAM));
}

/// Section 7.6.2: not when a packet sent between them was acknowledged.
/// Packets 1 to 5 are sent across 800 ms, more than the 255 ms duration.
/// Packet 3 is acknowledged, and neither side of it spans the duration.
#[test]
fn an_acknowledged_packet_between_breaks_persistent_congestion() {
    let mut run = confirmed();
    send(&mut run, Space::Application, 0);
    wait(&mut run, 20 * MILLI);
    ack(&mut run, Space::Application, 0, 0);
    for (number, pause) in [(1, 100), (2, 200), (3, 200), (4, 200), (5, 200), (6, 10)] {
        wait(&mut run, pause * MILLI);
        send(&mut run, Space::Application, number);
    }
    let before = run.last.unwrap().window;
    wait(&mut run, 20 * MILLI);
    let output = run
        .ack(Space::Application, &[(3, 3), (6, 6)], 0, None)
        .unwrap();
    assert_eq!(lost(&run.drain()), [1, 2, 4, 5]);
    // One congestion event, and no collapse.
    assert_eq!(output.window, before / 2);
    assert!(output.window > 2 * u64::from(DATAGRAM));
}

/// Appendix A.11: discarding a space takes its packets out of flight and
/// resets the backoff. The application space is never discarded, and a
/// discarded space takes nothing more.
#[test]
fn discarding_a_space() {
    let mut run = run(Role::Client);
    send(&mut run, Space::Initial, 1);
    send(&mut run, Space::Initial, 2);
    send(&mut run, Space::Handshake, 1);
    run.now = run.deadline().unwrap();
    run.step(Input::Time).unwrap();
    assert_eq!(run.machine.pto_count(), 1);

    let output = run.step(Input::Discard(Space::Initial)).unwrap();
    assert_eq!(output.in_flight, u64::from(DATAGRAM));
    assert_eq!(run.machine.pto_count(), 0);
    // The probe asked for in the discarded space is gone with it.
    assert_eq!(run.drain(), []);

    assert_eq!(run.step(Input::Discard(Space::Initial)), Err(Error::Space));
    assert_eq!(
        run.step(Input::Discard(Space::Application)),
        Err(Error::Space)
    );
    assert_eq!(
        run.step(Input::Sent(packet(Space::Initial, 3))),
        Err(Error::Space)
    );
    assert_eq!(
        run.step(Input::AckRange {
            space: Space::Initial,
            first: 1,
            last: 1
        }),
        Err(Error::Space)
    );
}

/// A refused input changes nothing: a machine that was given refused
/// inputs goes on exactly as its copy that was not.
#[test]
fn a_refused_input_changes_nothing() {
    let mut run = confirmed();
    for number in 1..=5 {
        send(&mut run, Space::Application, number);
    }
    wait(&mut run, 10 * MILLI);
    run.step(Input::AckRange {
        space: Space::Application,
        first: 2,
        last: 2,
    })
    .unwrap();
    let (mem, machine) = run.mem.fork(&run.machine);
    let mut twin = Run {
        machine,
        mem,
        now: run.now,
        last: run.last,
    };

    let refused = [
        (Input::Sent(packet(Space::Application, 5)), Error::Order),
        (Input::Sent(packet(Space::Application, 3)), Error::Order),
        (
            Input::AckRange {
                space: Space::Application,
                first: 4,
                last: 6,
            },
            Error::Unsent,
        ),
        (
            Input::AckRange {
                space: Space::Application,
                first: 4,
                last: 3,
            },
            Error::Range,
        ),
        (
            Input::AckRange {
                space: Space::Initial,
                first: 1,
                last: 1,
            },
            Error::Unsent,
        ),
        (
            Input::Ack {
                space: Space::Handshake,
                delay: 0,
                ce: None,
            },
            Error::Frame,
        ),
        (Input::Discard(Space::Application), Error::Space),
    ];
    for (input, error) in refused {
        assert_eq!(run.step(input), Err(error), "{input:?}");
    }

    for run in [&mut run, &mut twin] {
        run.step(Input::AckRange {
            space: Space::Application,
            first: 5,
            last: 5,
        })
        .unwrap();
    }
    let end = Input::Ack {
        space: Space::Application,
        delay: 0,
        ce: None,
    };
    assert_eq!(run.step(end), twin.step(end));
    assert_eq!(run.drain(), twin.drain());
    wait(&mut run, 500 * MILLI);
    wait(&mut twin, 500 * MILLI);
    assert_eq!(run.last, twin.last);
    assert_eq!(run.drain(), twin.drain());
}

/// A range in one space while a frame in another is open is refused, and
/// so is the end of a frame that has no ranges.
#[test]
fn frames_do_not_mix() {
    let mut run = run(Role::Server);
    send(&mut run, Space::Initial, 1);
    send(&mut run, Space::Handshake, 1);
    let end = |space| Input::Ack {
        space,
        delay: 0,
        ce: None,
    };
    assert_eq!(run.step(end(Space::Initial)), Err(Error::Frame));
    run.step(Input::AckRange {
        space: Space::Initial,
        first: 1,
        last: 1,
    })
    .unwrap();
    assert_eq!(
        run.step(Input::AckRange {
            space: Space::Handshake,
            first: 1,
            last: 1
        }),
        Err(Error::Frame)
    );
    assert_eq!(run.step(end(Space::Handshake)), Err(Error::Frame));
    run.step(end(Space::Initial)).unwrap();
    assert_eq!(
        run.drain(),
        [Gave::Acked {
            space: Space::Initial,
            number: 1
        }]
    );
}
