//! Each controller over a simulated bottleneck: a link of a fixed rate
//! with a tail-drop queue in front of it and a fixed delay each way. The
//! sender always has data, sends whenever the window and the pacing rate
//! allow, and the receiver acknowledges every packet at once.

use std::cmp::Reverse;
use std::collections::{BTreeSet, BinaryHeap};

use fictionet_core::Time;
use fictionet_quic::recovery::{
    Bbr, BbrState, Controller, Cubic, Flight, Flown, Gave, Input, NewReno, Packet, Role, Rtt, Space,
};

use crate::schedule::{Random, Run};

const DATAGRAM: u16 = 1200;
const SIZE: u64 = DATAGRAM as u64;
const SECOND: u64 = 1_000_000_000;
const MILLI: u64 = 1_000_000;

/// A bottleneck.
#[derive(Clone, Copy)]
struct Link {
    /// Bytes per second.
    rate: u64,
    /// The delay each way.
    delay: u64,
    /// The queue's room, in bytes.
    queue: u64,
    /// Packets in a thousand dropped at random, before the queue.
    drops: u64,
}

impl Link {
    /// The bytes the path holds with an empty queue: rate times the
    /// round-trip delay.
    fn bdp(&self) -> u64 {
        self.rate * 2 * self.delay / SECOND
    }
}

/// An ACK frame on its way back: when it arrives, the packet that set it
/// off, and its ranges.
type Returning = (u64, u64, Vec<(u64, u64)>);

/// What a transfer did.
struct Transfer<C: Controller> {
    run: Run<C>,
    /// Bytes acknowledged in the second half of the transfer.
    late_acked: u64,
    /// Bytes sent and bytes lost in the second half.
    late_sent: u64,
    late_lost: u64,
    /// The length of the second half.
    late: u64,
    /// The greatest and least window in the second half.
    most_window: u64,
    least_window: u64,
    /// The packets declared lost in all.
    lost: u64,
}

/// Sends for `length` nanoseconds.
fn transfer<C: Controller>(link: Link, controller: C, length: u64) -> Transfer<C> {
    let mut run = Run::new(Role::Server, controller);
    run.step(Input::HandshakeKeys).unwrap();
    run.step(Input::MaxAckDelay(25 * MILLI)).unwrap();
    run.step(Input::Confirmed).unwrap();
    let start = run.now;
    let half = start + length / 2;
    let end = start + length;
    let mut random = Random::new(link.rate ^ link.queue);

    let mut acks: BinaryHeap<Reverse<Returning>> = BinaryHeap::new();
    let mut received: BTreeSet<u64> = BTreeSet::new();
    // When the link is free to carry the next packet.
    let mut link_free = start;
    let mut next_number = 0u64;
    // When pacing allows the next packet.
    let mut pace_at = start;
    let mut probes = 0u32;
    let mut out = Transfer {
        late_acked: 0,
        late_sent: 0,
        late_lost: 0,
        late: length / 2,
        most_window: 0,
        least_window: u64::MAX,
        lost: 0,
        run,
    };
    let run = &mut out.run;
    while run.now < end {
        // Acknowledgments that have arrived.
        while acks.peek().is_some_and(|Reverse((at, ..))| *at <= run.now) {
            let Reverse((_, _, ranges)) = acks.pop().unwrap();
            run.ack(Space::Application, &ranges, 0, None).unwrap();
        }
        let mut output = run.step(Input::Time).unwrap();
        for told in run.drain() {
            match told {
                Gave::Acked { .. } => out.late_acked += if run.now >= half { SIZE } else { 0 },
                Gave::Lost { .. } => {
                    out.lost += 1;
                    out.late_lost += if run.now >= half { SIZE } else { 0 };
                }
                Gave::Nothing => assert_ne!(told, Gave::Nothing, "an empty notification"),
                Gave::Probe(_) => probes += 1,
            }
        }
        if run.now >= half {
            out.most_window = out.most_window.max(output.window);
            out.least_window = out.least_window.min(output.window);
        }

        // Send what the window and the pacing rate allow. A probe goes
        // out whatever the window says.
        loop {
            let window_open = output.in_flight + SIZE <= output.window;
            let probe = probes > 0;
            if !(probe || window_open && pace_at <= run.now) {
                break;
            }
            probes = probes.saturating_sub(1);
            next_number += 1;
            output = run
                .step(Input::Sent(Packet {
                    space: Space::Application,
                    number: next_number,
                    bytes: DATAGRAM,
                    ack_eliciting: true,
                    in_flight: true,
                }))
                .unwrap();
            if run.now >= half {
                out.late_sent += SIZE;
            }
            if let Some(rate) = output.pace {
                pace_at = pace_at.max(run.now) + SIZE * SECOND / rate.max(1);
            }
            // Into the queue, unless it is full or the packet is dropped.
            let backlog = link_free.saturating_sub(run.now) * link.rate / SECOND;
            if backlog + SIZE > link.queue || random.below(1000) < link.drops {
                continue;
            }
            link_free = link_free.max(run.now) + SIZE * SECOND / link.rate;
            received.insert(next_number);
            // The receiver names its eight highest ranges.
            let mut ranges: Vec<(u64, u64)> = Vec::new();
            for &number in received.iter().rev() {
                let full = ranges.len() == 8;
                match ranges.last_mut() {
                    Some((first, _)) if *first == number + 1 => *first = number,
                    _ if full => break,
                    _ => ranges.push((number, number)),
                }
            }
            // Its lowest range is all it keeps: anything under is old.
            if let Some(&(lowest, _)) = ranges.last() {
                received = received.split_off(&lowest);
            }
            acks.push(Reverse((link_free + 2 * link.delay, next_number, ranges)));
        }

        // On to whatever comes first.
        let mut next = end;
        if let Some(Reverse((at, ..))) = acks.peek() {
            next = next.min(*at);
        }
        if let Some(at) = output.deadline {
            next = next.min(at.0);
        }
        if output.in_flight + SIZE <= output.window && pace_at > run.now {
            next = next.min(pace_at);
        }
        run.now = next.max(run.now + 1);
    }
    out
}

/// The link the tests share: 1.25 megabytes a second, 40 ms round trip,
/// and a queue as large as the path's own capacity.
fn broadband() -> Link {
    let mut link = Link {
        rate: 1_250_000,
        delay: 20 * MILLI,
        queue: 0,
        drops: 0,
    };
    link.queue = link.bdp();
    link
}

/// The share of the link's capacity the second half of a transfer used,
/// in hundredths.
fn used<C: Controller>(link: Link, transfer: &Transfer<C>) -> u64 {
    transfer.late_acked * 100 / (link.rate * transfer.late / SECOND)
}

/// With a queue the size of the path, a loss-based controller fills the
/// queue, loses, and backs off, over and over: the window stays between
/// the path's capacity cut by the controller's factor and the path plus
/// the queue, and the link stays busy.
#[test]
fn new_reno_saws_under_the_path_and_the_queue() {
    let link = broadband();
    let done = transfer(link, NewReno::new(DATAGRAM), 60 * SECOND);
    assert!(done.lost > 3, "lost {}", done.lost);
    let full = link.bdp() + link.queue;
    assert!(done.most_window <= full + 3 * SIZE, "{}", done.most_window);
    assert!(
        done.least_window >= full / 2 - 3 * SIZE,
        "{}",
        done.least_window
    );
    let used = used(link, &done);
    assert!((75..=100).contains(&used), "used {used}%");
}

#[test]
fn cubic_saws_under_the_path_and_the_queue() {
    let link = broadband();
    let done = transfer(link, Cubic::new(DATAGRAM), 60 * SECOND);
    assert!(done.lost > 3, "lost {}", done.lost);
    let full = link.bdp() + link.queue;
    assert!(done.most_window <= full + 3 * SIZE, "{}", done.most_window);
    // CUBIC cuts to 0.7, and to 0.7 * 0.85 when fast convergence finds
    // the window short of the last peak.
    assert!(
        done.least_window >= full * 7 / 10 * 17 / 20 - 3 * SIZE,
        "{}",
        done.least_window
    );
    let used = used(link, &done);
    assert!((85..=100).contains(&used), "used {used}%");
}

/// BBR finds the link's rate and the path's delay, settles into probing
/// around them, and keeps the queue short enough to lose next to nothing.
#[test]
fn bbr_finds_the_rate_and_the_delay() {
    let link = broadband();
    let done = transfer(link, Bbr::new(DATAGRAM, 7), 60 * SECOND);
    let bbr = done.run.machine.controller();
    let rate = bbr.max_bw();
    assert!(
        (link.rate * 9 / 10..=link.rate * 11 / 10).contains(&rate),
        "bandwidth {rate}"
    );
    let delay = bbr.min_rtt().expect("a sample");
    assert!(
        (2 * link.delay..=2 * link.delay + 2 * MILLI).contains(&delay),
        "min_rtt {delay}"
    );
    assert!(
        matches!(
            bbr.state(),
            BbrState::ProbeBwDown
                | BbrState::ProbeBwCruise
                | BbrState::ProbeBwRefill
                | BbrState::ProbeBwUp
                | BbrState::ProbeRtt
        ),
        "{:?}",
        bbr.state()
    );
    let used = used(link, &done);
    assert!((90..=100).contains(&used), "used {used}%");
    // The window is held to about twice the path's capacity.
    assert!(
        done.most_window <= 2 * link.bdp() + link.bdp() / 2,
        "{}",
        done.most_window
    );
    assert!(
        done.late_lost * 100 <= done.late_sent,
        "lost {} of {}",
        done.late_lost,
        done.late_sent
    );
}

/// One packet in a hundred dropped at random, under BBR's 2% threshold,
/// is not congestion to BBR. It keeps the link busy. To NewReno every
/// loss is congestion, and it does not.
#[test]
fn bbr_rides_out_random_loss() {
    let link = Link {
        drops: 10,
        ..broadband()
    };
    let bbr = transfer(link, Bbr::new(DATAGRAM, 7), 60 * SECOND);
    let reno = transfer(link, NewReno::new(DATAGRAM), 60 * SECOND);
    let (bbr, reno) = (used(link, &bbr), used(link, &reno));
    assert!(bbr >= 80, "BBR used {bbr}%");
    assert!(reno <= 50, "NewReno used {reno}%");
}

/// The same on a link a tenth as fast.
#[test]
fn bbr_finds_a_slower_link_too() {
    let slow = Link {
        rate: 125_000,
        ..broadband()
    };
    let done = transfer(slow, Bbr::new(DATAGRAM, 3), 60 * SECOND);
    let rate = done.run.machine.controller().max_bw();
    assert!(
        (slow.rate * 9 / 10..=slow.rate * 11 / 10).contains(&rate),
        "bandwidth {rate}"
    );
    let used = used(slow, &done);
    assert!((85..=100).contains(&used), "used {used}%");
}

fn flight(limited: bool, smoothed: u64) -> Flight {
    Flight {
        in_flight: 0,
        limited,
        rtt: Rtt {
            latest: smoothed,
            smoothed,
            var: smoothed / 2,
            min: smoothed,
            first: Some(Time(1)),
        },
        sample: None,
    }
}

/// Acknowledges one datagram sent at `sent`.
fn acked<C: Controller<Mark = ()>>(controller: &mut C, now: u64, sent: u64, flight: &Flight) {
    controller.acked(
        Time(now),
        &Flown {
            sent: Time(sent),
            bytes: SIZE,
            mark: (),
        },
        flight,
    );
}

/// Grows a CUBIC window to `datagrams` by slow start, then loses a
/// packet at `now`.
fn cubic_after_a_loss(datagrams: u64, now: u64) -> Cubic {
    let mut cubic = Cubic::new(DATAGRAM);
    let flight = flight(false, 50 * MILLI);
    while cubic.window() < datagrams * SIZE {
        acked(&mut cubic, now - 1, now - 2, &flight);
    }
    cubic.congestion(Time(now), Time(now - 1), &flight);
    cubic
}

/// RFC 9438 section 4.6: a congestion event multiplies the window by
/// beta, 0.7, and section 4.7: a second one that comes before the window
/// is back at W_max lowers W_max to (1 + beta) / 2 of the window.
#[test]
fn cubic_cuts_to_seven_tenths() {
    let now = 10 * SECOND;
    let mut cubic = cubic_after_a_loss(1000, now);
    let peak = 1000 * SIZE;
    assert_eq!(cubic.w_max(), peak);
    assert!(
        cubic.window().abs_diff(peak * 7 / 10) <= 1,
        "{}",
        cubic.window()
    );
    assert_eq!(cubic.threshold(), Some(cubic.window()));

    // A packet sent after the first event is lost, with the window still
    // short of the peak.
    let window = cubic.window();
    cubic.congestion(
        Time(now + SECOND),
        Time(now + 1),
        &flight(false, 50 * MILLI),
    );
    assert!(
        cubic.w_max().abs_diff(window * 17 / 20) <= 1,
        "{}",
        cubic.w_max()
    );
    assert!(
        cubic.window().abs_diff(window * 7 / 10) <= 1,
        "{}",
        cubic.window()
    );
}

/// RFC 9438 section 4.2: after a reduction the window climbs back to
/// W_max in K seconds, K = cbrt((W_max - cwnd_epoch) / C), flattens there,
/// and then grows past it faster and faster. It never falls while it is
/// acknowledged, and one round trip never adds more than half the window.
#[test]
fn cubic_returns_to_the_peak_in_k_seconds() {
    let rtt = 50 * MILLI;
    let start = 10 * SECOND;
    let mut cubic = cubic_after_a_loss(2000, start);
    let peak = cubic.w_max();
    // In datagrams and seconds, with C = 0.4.
    let k = ((peak - cubic.window()) as f64 / SIZE as f64 / 0.4).cbrt();
    let flight = flight(false, rtt);

    // A window's worth of acknowledgments each round trip, spread evenly.
    let mut now = start + rtt;
    let mut reached = None;
    let mut growth_at_peak = None;
    for _round in 0..(3.0 * k * SECOND as f64 / rtt as f64) as u64 {
        let before = cubic.window();
        let packets = before / SIZE;
        for packet in 0..packets {
            let at = now + rtt * packet / packets;
            acked(&mut cubic, at, at - rtt, &flight);
            assert!(cubic.window() >= before);
        }
        now += rtt;
        let grown = cubic.window() - before;
        assert!(grown <= before / 2 + SIZE, "grew {grown} from {before}");
        if reached.is_none() && cubic.window() >= peak {
            reached = Some((now - start) as f64 / SECOND as f64);
            growth_at_peak = Some(grown);
        }
    }
    let reached = reached.expect("the window comes back to the peak");
    assert!(
        (0.9 * k..=1.1 * k).contains(&reached),
        "peak after {reached} s, K is {k} s"
    );
    // Flat at the peak: under a twentieth of a datagram a round trip
    // there, and far above it by twice K.
    assert!(growth_at_peak.unwrap() <= SIZE, "{growth_at_peak:?}");
    let above = cubic.window() - peak;
    assert!(above > 50 * SIZE, "only {above} above the peak at three K");
}

/// RFC 9438 section 4.3: where the cubic curve is slow, with a small
/// window and a long round trip, CUBIC grows as Reno would, about one
/// datagram each round trip once W_est has passed cwnd_prior.
#[test]
fn cubic_is_no_slower_than_reno() {
    let rtt = 400 * MILLI;
    let start = 10 * SECOND;
    let mut cubic = cubic_after_a_loss(20, start);
    let mut reno = NewReno::new(DATAGRAM);
    let quick = flight(false, rtt);
    while reno.window() < 20 * SIZE {
        acked(&mut reno, start - 1, start - 2, &quick);
    }
    reno.congestion(Time(start), Time(start - 1), &quick);

    let mut now = start + rtt;
    for _round in 0..60 {
        for controller in 0..2 {
            let packets = if controller == 0 {
                cubic.window() / SIZE
            } else {
                reno.window() / SIZE
            };
            for packet in 0..packets {
                let at = now + rtt * packet / packets;
                if controller == 0 {
                    acked(&mut cubic, at, at - rtt, &quick);
                } else {
                    acked(&mut reno, at, at - rtt, &quick);
                }
            }
        }
        now += rtt;
    }
    assert!(
        cubic.window() >= reno.window(),
        "CUBIC {} under Reno {}",
        cubic.window(),
        reno.window()
    );
}

/// RFC 9002 section 7.8 and RFC 9438 section 5.8: a sender that is not
/// using its window does not grow it, and for CUBIC the curve's clock
/// does not run while it is idle.
#[test]
fn an_idle_sender_does_not_grow_its_window() {
    let rtt = 50 * MILLI;
    let start = 10 * SECOND;
    let mut cubic = cubic_after_a_loss(1000, start);
    let (busy, idle) = (flight(false, rtt), flight(true, rtt));
    acked(&mut cubic, start + rtt, start + 1, &busy);
    let before = cubic.window();
    // Ten seconds of acknowledgments while limited.
    for round in 1..200 {
        acked(
            &mut cubic,
            start + rtt + round * rtt,
            start + round * rtt,
            &idle,
        );
    }
    assert_eq!(cubic.window(), before);
    // Busy again: the window picks up where the curve left off. Had the
    // clock run on, it would be far up the convex side and the window
    // would leap toward half again as much.
    let now = start + 201 * rtt;
    acked(&mut cubic, now, now - rtt, &busy);
    assert!(
        cubic.window() - before <= SIZE,
        "leapt by {}",
        cubic.window() - before
    );

    let mut reno = NewReno::new(DATAGRAM);
    let before = reno.window();
    acked(&mut reno, start, start - 1, &idle);
    assert_eq!(reno.window(), before);
}
