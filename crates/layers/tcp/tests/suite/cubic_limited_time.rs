//! An application that sends little for a while does not end CUBIC's
//! congestion avoidance stage: `W_est` is set to cwnd only "at the start of
//! the congestion avoidance stage" (RFC 9438 section 4.3). "The elapsed time
//! _t_ in Figure 1 MUST NOT include periods during which _cwnd_ has not been
//! updated due to application-limited behavior" (section 4.2).

use crate::common::{
    A_TO_B, B_TO_A, F_ECE, FireTimers, Host, Opens, Opts, drain, pair, row_receive, row_send,
    row_set, with_flags,
};
use fictionet_core::layer::Layer;
use fictionet_interface_streams::tcp::TcpSetting;
use fictionet_layer_tcp::{Recovery, Syns};

const MSS: usize = 1460;

struct Link {
    a: Host,
    b: Host,
    now: u64,
}

impl Link {
    /// One round trip of 100 ms: the application sends `text` octets, and the
    /// first segment is lost with `lose`.
    fn round(&mut self, text: usize, lose: bool) {
        let _ = row_send(&mut self.a, 0, &vec![1; text]);
        let sent = drain(&mut self.a, self.now);
        self.now += 50;
        let mut acks = Vec::new();
        for s in sent.iter().skip(usize::from(lose)) {
            let _ = self.b.take(&A_TO_B, s, Syns::Taken, 0, self.now, 0);
            acks.append(&mut drain(&mut self.b, self.now));
        }
        let ready = self.b.row_unread(0);
        row_receive(&mut self.b, 0, ready).expect("the octets are ready");
        acks.append(&mut drain(&mut self.b, self.now));
        self.now += 50;
        for s in &acks {
            let _ = self.a.take(&B_TO_A, s, Syns::Taken, 0, self.now, 0);
        }
    }

    /// A round with more text than the window takes: no ACK is
    /// application-limited.
    fn full(&mut self) {
        self.round(200_000, false);
        assert!(self.a.rows[0].unsent() > 0);
    }

    fn cwnd(&self) -> u64 {
        self.a.rows[0].incarnation.congestion.cwnd
    }

    fn estimate(&self) -> u64 {
        self.a.rows[0].incarnation.cc.cubic.w_est
    }

    /// `t`, the elapsed time of the stage.
    fn elapsed(&self) -> u64 {
        self.now - self.a.rows[0].incarnation.cc.cubic.t_epoch
    }

    /// A CUBIC sender in congestion avoidance after a loss, `rounds` in.
    fn avoiding(rounds: usize) -> Self {
        Self::avoiding_with_ecn(rounds, false)
    }

    fn avoiding_with_ecn(rounds: usize, ecn: bool) -> Self {
        let opts = Opts {
            cubic_a: true,
            ecn,
            bytes: 262_144,
            ..Opts::PLAIN
        };
        let (a, b) = pair(opts, 5);
        let mut link = Self { a, b, now: 10 };
        while link.cwnd() < 80_000 {
            link.round(100_000, false);
        }
        link.round(100_000, true);
        for _ in 0..rounds {
            link.round(100_000, false);
        }
        // What waits in the send buffer goes out, and is acknowledged.
        while link.a.rows[0].unsent() > 0 {
            link.round(0, false);
        }
        let c = link.a.rows[0].incarnation.congestion;
        assert!(matches!(c.recovery, Recovery::None));
        assert!(c.ssthresh < c.cwnd, "congestion avoidance");
        link
    }
}

#[test]
fn a_little_text_keeps_the_estimate() {
    let mut link = Link::avoiding(40);
    let (cwnd, estimate) = (link.cwnd(), link.estimate());
    assert_ne!(estimate, cwnd, "W_est apart from cwnd shows a new stage");
    for _ in 0..10 {
        link.round(MSS, false);
        assert_eq!(link.cwnd(), cwnd);
        assert_eq!(link.estimate(), estimate);
        assert!(link.a.rows[0].incarnation.cc.cubic.epoch_active);
    }
    // The next ACK of a full window adds to the estimate as Figure 4 has it.
    link.full();
    let grown = link.estimate() - estimate;
    assert!(
        link.estimate() >= estimate && grown <= MSS as u64 + MSS as u64 / 10,
        "W_est {estimate} to {}, cwnd {cwnd}",
        link.estimate()
    );
}

/// Two senders do the same but for `limited`, which takes the time of the
/// second one while cwnd stands: after it both grow alike.
fn pause_is_left_out(limited: impl Fn(&mut Link)) {
    let mut steady = Link::avoiding(8);
    let mut paused = Link::avoiding(8);
    // Both stages have their last ACK with the window not filled.
    steady.round(MSS, false);
    paused.round(MSS, false);
    assert_eq!(steady.cwnd(), paused.cwnd());
    limited(&mut paused);
    let before = steady.cwnd();
    for round in 0..20 {
        steady.full();
        paused.full();
        assert_eq!(paused.elapsed(), steady.elapsed(), "round {round}: t");
        // The target is for one smoothed RTT ahead, and the paused sender has
        // taken more samples of it, so cwnd differs by some octets, and with
        // it what each ACK adds to W_est.
        assert!(
            paused.cwnd().abs_diff(steady.cwnd()) < MSS as u64 / 4,
            "round {round}: {} after the pause, {} without",
            paused.cwnd(),
            steady.cwnd()
        );
        assert!(
            paused.estimate().abs_diff(steady.estimate()) < MSS as u64 / 4,
            "round {round}: W_est {} after the pause, {} without",
            paused.estimate(),
            steady.estimate()
        );
    }
    assert!(before + 10 * MSS as u64 <= steady.cwnd(), "cwnd grows");
}

/// 3 s with one segment in flight at a time.
#[test]
fn time_with_little_in_flight_is_left_out() {
    pause_is_left_out(|link| {
        for _ in 0..30 {
            link.round(MSS, false);
        }
    });
}

/// 100 ms with nothing in flight, which is less than the RTO.
#[test]
fn a_short_idle_time_is_left_out() {
    pause_is_left_out(|link| link.now += 100);
}

/// The time from the last ACK that is not application-limited to the first
/// one that is counts in `t`, here one round trip; the time after it does not.
#[test]
fn only_the_round_trip_before_the_first_limited_ack_counts() {
    let mut link = Link::avoiding(8);
    // A full window, with one or two segments of text left for the next round.
    let full_and_little = |link: &mut Link| {
        let text = link.cwnd() as usize + MSS;
        link.round(text, false);
        assert!((1..=2 * MSS as u64).contains(&link.a.rows[0].unsent()));
    };
    full_and_little(&mut link);
    for _ in 0..6 {
        let before = link.elapsed();
        link.round(0, false);
        assert_eq!(link.a.rows[0].unsent(), 0);
        assert_eq!(link.elapsed(), before + 100);
        full_and_little(&mut link);
        assert_eq!(link.elapsed(), before + 100);
    }
}

/// What ends a stage, by name.
type End = (&'static str, fn(&mut Link));

/// Whatever ends a stage while the application is limited, the next stage
/// counts its own time only.
#[test]
fn a_new_stage_starts_its_own_time() {
    let ends: [End; 4] = [
        ("a loss", |link| {
            link.round(200_000, true);
        }),
        ("a timeout and slow start", |link| {
            let _ = row_send(&mut link.a, 0, &[1; MSS]);
            assert_eq!(drain(&mut link.a, link.now).len(), 1);
            link.now += 60_000;
            link.a.fire_timers(link.now);
            link.round(0, false);
        }),
        ("a restart after idle", |link| {
            link.now += 120_000;
            link.round(MSS, false);
        }),
        ("a change of algorithm", |link| {
            row_set(&mut link.a, 0, TcpSetting::Cubic(false));
            row_set(&mut link.a, 0, TcpSetting::Cubic(true));
        }),
    ];
    for (what, end) in ends {
        let mut link = Link::avoiding(8);
        let old = link.a.rows[0].incarnation.cc.cubic.t_epoch;
        link.round(MSS, false);
        let open = link.a.rows[0].incarnation.cc.cubic.limited_since;
        assert!(open <= link.now, "{what}: a limited period is open");
        link.now += 100;
        end(&mut link);
        assert!(
            !link.a.rows[0].incarnation.cc.cubic.epoch_active,
            "{what} ends the stage"
        );
        let mut rounds = 0;
        while !link.a.rows[0].incarnation.cc.cubic.epoch_active {
            link.full();
            rounds += 1;
            assert!(rounds < 200, "{what}: no new stage");
        }
        let cubic = link.a.rows[0].incarnation.cc.cubic;
        assert!(old < cubic.t_epoch, "{what}");
        assert_eq!(cubic.t_epoch, link.now, "{what}: the stage starts here");
        assert_eq!(cubic.limited_since, u64::MAX, "{what}: an old period");
    }
}

#[test]
fn the_next_connection_has_no_old_period() {
    let mut link = Link::avoiding(8);
    link.round(MSS, false);
    let old = link.a.rows[0].incarnation;
    assert!(old.cc.cubic.epoch_active);
    assert!(old.cc.cubic.limited_since <= link.now);
    link.a.rows[0].abort().expect("ABORT");
    let _ = drain(&mut link.a, link.now);
    link.a
        .connect(0, old.ends, link.now)
        .expect("the next OPEN of the row");
    let cubic = link.a.rows[0].incarnation.cc.cubic;
    assert!(!cubic.epoch_active);
    assert_eq!(cubic.limited_since, u64::MAX);
}

/// A public OPEN with a peer that advertises the given MSS, and the peer's
/// next ACK ready to fill in with a cumulative acknowledgment.
fn small_cubic_peer(
    mss: u16,
) -> (
    crate::common::two_hosts::World,
    fictionet_interface_streams::tcp::TcpName,
    fictionet_proto_tcp::segment::Outgoing,
) {
    use crate::common::two_hosts::{World, address};
    use crate::common::{F_ACK, F_SYN, bytes_of, seq_of};
    use fictionet_core::Address;
    use fictionet_interface_streams::tcp::{TcpHostAnswer, TcpHostCall};
    use fictionet_proto_tcp::segment::{Outgoing, Summary};

    let mut w = World::new(5);
    let TcpHostAnswer::Named(name) = w.call(
        0,
        TcpHostCall::OpenActive {
            row: 0,
            local_address: Address::v4(address(0)),
            local_port: 10000,
            remote_address: Address::v4(address(1)),
            remote_port: 80,
        },
    ) else {
        panic!("the active OPEN");
    };
    let setting = TcpSetting::Cubic(true);
    assert_eq!(
        w.call(0, TcpHostCall::Set { name, setting }),
        TcpHostAnswer::Taken
    );

    let syn = w.send_one(0).expect("the SYN");
    let first = seq_of(&syn).wrapping_add(1);
    let mut peer = Outgoing {
        source_port: 80,
        destination_port: 10000,
        sequence: 5000,
        acknowledgment: first,
        flags: F_SYN | F_ACK,
        window: 4000,
        urgent: 0,
        options: Summary {
            mss: Some(mss),
            ..Summary::absent()
        },
    };
    w.now = 10;
    let _ = w.arrive(0, &bytes_of(&B_TO_A, &peer, &[]));
    let _ = w.send_one(0).expect("the handshake ACK");
    peer.sequence += 1;
    peer.flags = F_ACK;
    peer.options = Summary::absent();
    (w, name, peer)
}

#[test]
fn idle_within_the_restart_window_keeps_the_avoidance_stage() {
    use crate::common::two_hosts::World;
    use crate::common::{bytes_of, seq_of, text_len};
    use fictionet_core::layer::Layer;
    use fictionet_interface_streams::tcp::TcpHostAnswer;

    const SMALL_MSS: usize = 64;
    let (mut w, name, peer) = small_cubic_peer(SMALL_MSS as u16);
    let first = peer.acknowledgment;
    let ack = |w: &mut World, segments: u32| {
        let mut peer = peer;
        peer.acknowledgment = first.wrapping_add(segments * SMALL_MSS as u32);
        w.now += 50;
        let _ = w.arrive(0, &bytes_of(&B_TO_A, &peer, &[]));
    };
    let send = |w: &mut World, segments: usize| {
        assert_eq!(
            w.send(0, name, &vec![7; SMALL_MSS * segments], false),
            TcpHostAnswer::Taken
        );
    };

    // Lose a one-segment flight to start slow start below the restart window.
    send(&mut w, 1);
    let _ = w.send_one(0).expect("the lost segment");
    w.now = w.hosts[0].wake();
    let retry = w.send_one(0).expect("the timeout retransmission");
    assert_eq!(seq_of(&retry), first);
    send(&mut w, 5);
    for acknowledged in [1, 2, 3] {
        ack(&mut w, acknowledged);
        while let Some(data) = w.send_one(0) {
            assert_eq!(text_len(&data), SMALL_MSS);
        }
    }
    ack(&mut w, 6);

    let before = w.hosts[0].rows[0].incarnation;
    assert!(before.cc.cubic.epoch_active, "the sender is in avoidance");
    assert!(before.congestion.cwnd <= 4 * SMALL_MSS as u64);
    assert_eq!(before.send.una, before.send.max);
    w.now += w.hosts[0].rows[0].rto_ms() + 1;
    send(&mut w, 1);
    assert_eq!(
        text_len(&w.send_one(0).expect("data after the idle")),
        SMALL_MSS
    );

    let after = w.hosts[0].rows[0].incarnation;
    assert_eq!(after.congestion.cwnd, before.congestion.cwnd);
    assert!(after.cc.cubic.epoch_active, "the window did not restart");
    assert_eq!(after.cc.cubic.w_est, before.cc.cubic.w_est);
    assert_eq!(after.cc.cubic.est_rem, before.cc.cubic.est_rem);

    let elapsed = before.cc.cubic.limited_since - before.cc.cubic.t_epoch;
    send(&mut w, 5);
    ack(&mut w, 7);
    let resumed = w.hosts[0].rows[0].incarnation.cc.cubic;
    assert_eq!(w.now - resumed.t_epoch, elapsed);
    assert_eq!(resumed.limited_since, u64::MAX);
}

/// Retransmit a lost window, with its last ACK optionally echoing ECN.
fn after_timeout(echo: bool) -> Link {
    let mut link = Link::avoiding_with_ecn(8, true);
    let text = vec![1; link.cwnd() as usize];
    let _ = row_send(&mut link.a, 0, &text);
    assert!(drain(&mut link.a, link.now).len() > 1);
    let due = link.a.wake();
    assert!(due > link.now && due < u64::MAX);
    link.now = due;

    for _ in 0..200 {
        let sent = drain(&mut link.a, link.now);
        assert!(!sent.is_empty(), "the lost flight still has a retry");
        link.now += 50;
        let mut acks = Vec::new();
        for segment in &sent {
            let _ = link.b.take(&A_TO_B, segment, Syns::Taken, 0, link.now, 0);
            acks.append(&mut drain(&mut link.b, link.now));
        }
        let ready = link.b.row_unread(0);
        row_receive(&mut link.b, 0, ready).expect("the octets are ready");
        acks.append(&mut drain(&mut link.b, link.now));
        link.now += 50;
        let last = acks.last().expect("an ACK");
        let row = &link.a.rows[0].incarnation;
        if crate::common::ack_of(last) == row.send.max as u32 {
            assert!(row.cc.cubic.epoch_active);
            assert_eq!(row.ecn.reduced_until, row.send.max);
            let ack = if echo {
                with_flags(&B_TO_A, last, F_ECE, 0)
            } else {
                last.clone()
            };
            let _ = link.a.take(&B_TO_A, &ack, Syns::Taken, 0, link.now, 0);
            return link;
        }
        for ack in &acks {
            let _ = link.a.take(&B_TO_A, ack, Syns::Taken, 0, link.now, 0);
        }
    }
    panic!("the lost flight was not acknowledged");
}

#[test]
fn an_ecn_echo_before_idle_leaves_idle_time_out() {
    let mut plain = after_timeout(false);
    let mut echo = after_timeout(true);
    assert_eq!(plain.cwnd(), echo.cwnd());
    let idle = 100;
    assert!(idle < echo.a.rows[0].rto_ms());
    plain.now += idle;
    echo.now += idle;
    plain.full();
    echo.full();
    assert_eq!(
        plain.elapsed(),
        echo.elapsed(),
        "CUBIC elapsed time after idle"
    );
}
