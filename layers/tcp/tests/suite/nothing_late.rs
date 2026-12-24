//! What is due when the layer has no segment left to give and none is put off
//! (`TcpLate` and `ShouldEnd` of the whole-stack theorem): the runs that
//! decide each of their arms. One host and a peer written by hand, driven by
//! the calls a stack makes.

use crate::common::two_hosts::{World, address};
use crate::common::{
    B_TO_A, F_ACK, F_FIN, F_PSH, F_SYN, ack_of, bytes_of, flags_of, seq_of, text_len,
};
use fictionet_core::Address;
use fictionet_core::layer::Layer;
use fictionet_interface_streams::tcp::{TcpHostAnswer, TcpHostCall, TcpName, TcpSetting, TcpState};
use fictionet_proto_tcp::segment::{Outgoing, Permitted, SackBlock, Summary};

/// The host 0, connected to a peer the test writes.
struct Run {
    w: World,
    name: TcpName,
    /// The peer's next sequence number, and what it acknowledges.
    seq: u32,
    ack: u32,
}

impl Run {
    fn set(&mut self, setting: TcpSetting) {
        let name = self.name;
        let answer = self.w.call(0, TcpHostCall::Set { name, setting });
        assert_eq!(answer, TcpHostAnswer::Taken);
    }

    /// A segment of the peer arrives.
    fn peer_sends(&mut self, flags: u8, window: u16, text: &[u8]) {
        self.peer_sends_with(flags, window, text, Summary::absent());
    }

    /// An ACK arrives that has a SACK block from `left` to `right`, counted from what it
    /// acknowledges.
    fn peer_sacks(&mut self, window: u16, left: u32, right: u32) {
        let mut options = Summary::absent();
        options.sack[0] = SackBlock {
            left: self.ack.wrapping_add(left),
            right: self.ack.wrapping_add(right),
        };
        options.sack_len = 1;
        self.peer_sends_with(F_ACK, window, &[], options);
    }

    fn peer_sends_with(&mut self, flags: u8, window: u16, text: &[u8], options: Summary) {
        let out = Outgoing {
            source_port: 80,
            destination_port: 1000,
            sequence: self.seq,
            acknowledgment: self.ack,
            flags,
            window,
            urgent: 0,
            options,
        };
        let _ = self.w.arrive(0, &bytes_of(&B_TO_A, &out, text));
        let controls = u32::from(flags & F_SYN != 0) + u32::from(flags & F_FIN != 0);
        self.seq = self.seq.wrapping_add(text.len() as u32 + controls);
    }

    /// The host opens at 1; the peer answers `rtt` later.
    fn open(rtt: u64, window: u16, before: &[TcpSetting]) -> Self {
        Self::open_mss(rtt, window, before, None)
    }

    /// [`open`](Self::open) to a peer whose SYN has the MSS option `mss`.
    fn open_mss(rtt: u64, window: u16, before: &[TcpSetting], mss: Option<u16>) -> Self {
        let mut w = World::new(7);
        let call = TcpHostCall::OpenActive {
            row: 0,
            local_address: Address::v4(address(0)),
            local_port: 1000,
            remote_address: Address::v4(address(1)),
            remote_port: 80,
        };
        let TcpHostAnswer::Named(name) = w.call(0, call) else {
            panic!("the OPEN is taken")
        };
        let mut run = Self {
            w,
            name,
            seq: 5000,
            ack: 0,
        };
        for s in before {
            run.set(*s);
        }
        let syn = run.w.send_one(0).expect("the SYN");
        run.ack = seq_of(&syn).wrapping_add(1);
        run.w.now += rtt;
        let mut options = Summary::absent();
        options.sack_permitted = Permitted::Yes;
        options.mss = mss;
        run.peer_sends_with(F_SYN | F_ACK, window, &[], options);
        let _ = run.all();
        assert_eq!(run.state(), Some(TcpState::Established));
        run
    }

    fn state(&self) -> Option<TcpState> {
        self.w.hosts[0].row_state(0)
    }

    fn send(&mut self, count: usize) {
        let name = self.name;
        let answer = self.w.send(0, name, &vec![7; count], false);
        assert_eq!(answer, TcpHostAnswer::Taken);
    }

    /// Every segment the host has at this time.
    fn all(&mut self) -> Vec<Vec<u8>> {
        core::iter::from_fn(|| self.w.send_one(0)).collect()
    }

    /// The host has one segment, `text` octets from `at` past what it knows as acknowledged.
    fn one(&mut self, at: u32, text: usize) {
        let sent = self.all();
        assert_eq!(sent.len(), 1);
        let first = seq_of(&sent[0]).wrapping_sub(self.ack);
        assert_eq!((first, text_len(&sent[0])), (at, text));
    }

    /// `prepare` has no segment, and nothing waits below.
    fn quiet(&mut self) {
        let now = self.w.now;
        assert!(Layer::prepare(&mut self.w.hosts[0], now).is_none());
        assert!(!self.w.hosts[0].waits_below());
    }

    /// The program closes the connection, and the FIN goes.
    fn close(&mut self) {
        let name = self.name;
        let _ = self.w.call(0, TcpHostCall::Close { name });
        let sent = self.all();
        assert_eq!(flags_of(sent.last().expect("the FIN")) & F_FIN, F_FIN);
        self.ack = self.ack.wrapping_add(1);
    }
}

/// The timer expires as a segment that closes the window arrives: the first
/// segment goes again (RFC 9293 3.10.8, "send the segment at the front of the
/// retransmission queue again").
#[test]
fn the_first_segment_goes_again_after_an_expiry_seen_by_an_arrival() {
    let mut r = Run::open(0, 4000, &[]);
    r.w.now = 1000;
    r.send(100);
    assert_eq!(r.all().len(), 1);
    r.w.now = 2500;
    r.peer_sends(F_ACK, 0, &[]);
    let sent = r.all();
    r.quiet();
    assert_eq!(sent.len(), 1, "the timer expired at 2000");
    assert_eq!(seq_of(&sent[0]), r.ack);
    assert_eq!(text_len(&sent[0]), 1);
}

/// 500 octets of 100 each are in flight when the timer expires, and the arrival that sees it closes
/// the window. The first octet goes into the closed window, and once only: when the window opens, 99
/// octets go from the next one ("a segment is never retransmitted too early, i.e., less than one RTO
/// after the previous transmission of that segment", RFC 6298 section 5).
fn rest_goes_when_the_window_opens() -> Run {
    let mut r = Run::open_mss(0, 4000, &[], Some(100));
    r.send(400);
    assert_eq!(r.all().len(), 4);
    r.ack = r.ack.wrapping_add(400);
    r.peer_sends(F_ACK, 4000, &[]);
    r.w.now = 1000;
    r.send(500);
    assert_eq!(r.all().len(), 5);
    r.w.now = 2500;
    r.peer_sends(F_ACK, 0, &[]);
    r.one(0, 1);
    r.peer_sends(F_ACK, 0, &[]);
    r.quiet();
    r.peer_sends(F_ACK, 4000, &[]);
    r.one(1, 99);
    r
}

/// The peer acknowledges `octets`, the rest goes again, and the timer expires. ssthresh before and
/// after.
fn ssthresh_over_an_expiry(r: &mut Run, octets: u32) -> (u64, u64) {
    r.ack = r.ack.wrapping_add(octets);
    r.peer_sends(F_ACK, 4000, &[]);
    let _ = r.all();
    let ssthresh = |r: &Run| r.w.hosts[0].rows[0].incarnation.congestion.ssthresh;
    let before = ssthresh(r);
    r.w.now = Layer::wake(&r.w.hosts[0]);
    r.one(0, 100);
    (before, ssthresh(r))
}

/// An octet went again by the timer, so its next expiry holds ssthresh constant (RFC 5681 section
/// 3.1): the first and the last of the 99.
#[test]
fn a_second_expiry_keeps_ssthresh() {
    for octets in [1, 99] {
        let mut r = rest_goes_when_the_window_opens();
        assert_eq!(ssthresh_over_an_expiry(&mut r, octets), (250, 250));
    }
}

/// The octet after the 99 did not go again by the timer, so its expiry sets ssthresh to half of the
/// 400 octets in flight (RFC 5681 section 3.1, equation (4)).
#[test]
fn an_expiry_past_the_timers_resends_sets_ssthresh() {
    let mut r = rest_goes_when_the_window_opens();
    assert_eq!(ssthresh_over_an_expiry(&mut r, 100), (250, 200));
}

/// The octet that went into the closed window counts as a probe, not as a resend of the timer, until
/// it goes again with the window open.
#[test]
fn an_octet_into_a_closed_window_is_no_resend_of_the_timer() {
    let mut r = rest_goes_when_the_window_opens();
    let resent = |r: &Run| {
        let i = &r.w.hosts[0].rows[0].incarnation;
        let run = i.send_cold.timer_resent;
        let run = run.start..run.end;
        (run.contains(&i.send.una), run.contains(&(i.send.una + 1)))
    };
    assert_eq!(resent(&r), (false, true));
    r.w.now = Layer::wake(&r.w.hosts[0]);
    r.one(0, 100);
    assert_eq!(resent(&r), (true, true));
}

/// The timer expires after a fast retransmit, with the window shut, and a SACK
/// block arrives before the next segment goes: the first segment goes again and
/// not the next hole (RFC 6298 5.4; RFC 6675 section 2, `HighRxt` is of the
/// current recovery).
#[test]
fn the_first_segment_goes_again_after_an_expiry_that_follows_a_fast_retransmit() {
    let mut r = Run::open(0, 4000, &[TcpSetting::Nagle(false)]);
    r.w.now = 1000;
    for _ in 0..4 {
        r.send(100);
        assert_eq!(r.all().len(), 1);
    }
    r.w.now = 1100;
    for right in [200, 300, 400] {
        r.peer_sacks(4000, 100, right);
    }
    let fast = r.all();
    assert_eq!(fast.len(), 1);
    assert_eq!(seq_of(&fast[0]), r.ack);
    r.w.now = 1500;
    r.peer_sends(F_ACK, 0, &[]);
    let _ = r.all();
    r.w.now = 2500;
    r.peer_sends(F_ACK, 4000, &[]);
    r.peer_sacks(4000, 200, 300);
    let sent = r.all();
    r.quiet();
    assert!(!sent.is_empty(), "the timer expired");
    assert_eq!(seq_of(&sent[0]), r.ack);
}

/// 100 octets are lost in a closed window. The layer below holds the last resend back until R2 has
/// passed, so it does not go (RFC 9293 3.8.3 (c)).
fn stopped_by_r2() -> Run {
    let mut r = Run::open(0, 4000, &[TcpSetting::R2Ms(31_500)]);
    r.w.now = 1000;
    r.send(100);
    assert_eq!(r.all().len(), 1);
    let next = r.seq;
    r.seq = next.wrapping_add(100);
    r.peer_sends(F_ACK, 0, &[1]);
    r.seq = next;
    let _ = r.all();
    for _ in 0..4 {
        r.w.now = Layer::wake(&r.w.hosts[0]);
        assert_eq!(r.all().len(), 1);
    }
    r.w.now = Layer::wake(&r.w.hosts[0]);
    let now = r.w.now;
    assert!(Layer::prepare(&mut r.w.hosts[0], now).is_some());
    Layer::deferred(&mut r.w.hosts[0], now);
    r.w.now += 3000;
    r.quiet();
    r
}

/// An old octet of the peer comes again, and is answered with one ACK alone.
fn old_octet(r: &mut Run) {
    let next = r.seq;
    r.seq = next.wrapping_sub(1);
    r.peer_sends(F_ACK, 0, &[1]);
    r.seq = next;
    let sent = r.all();
    assert_eq!(sent.len(), 1);
    assert_eq!(text_len(&sent[0]), 0);
    r.quiet();
}

/// After R2 stopped a resend, the host sleeps until the next expiry, which ends the connection.
#[test]
fn a_resend_stopped_by_r2_waits_for_the_next_expiry() {
    let mut r = stopped_by_r2();
    let expiry = Layer::wake(&r.w.hosts[0]);
    assert!(expiry > r.w.now);
    for old in [false, true, false, true] {
        if old {
            old_octet(&mut r);
        }
        r.quiet();
        assert_eq!(Layer::wake(&r.w.hosts[0]), expiry);
        r.w.now += 1;
    }
    r.w.now = expiry;
    assert!(r.all().iter().all(|s| text_len(s) == 0));
    assert_eq!(r.state(), None);
}

/// R2 stopped the resend of a probe, and then the peer answers, in a segment older than its last
/// window update: the connection stays open (RFC 9293 3.8.6.1), and the resend goes at once.
#[test]
fn an_answer_after_r2_lets_the_probe_go_again() {
    for old in [false, true] {
        let mut r = stopped_by_r2();
        if old {
            old_octet(&mut r);
        }
        r.peer_sends(F_ACK, 0, &[]);
        let sent = r.all();
        r.quiet();
        assert_eq!(
            sent.len(),
            1,
            "R2 is not reached any more; an old octet before: {old}"
        );
        assert_eq!(seq_of(&sent[0]), r.ack);
        assert_eq!(text_len(&sent[0]), 1);
    }
}

/// R2 stopped the resend of a probe, and then the user raises R2: the resend the last expiry asked for goes at once
/// (RFC 6298 5.4; RFC 9293 3.8.3, MUST-21).
#[test]
fn a_raised_r2_lets_the_resend_go_again() {
    for ms in [100_000, u64::MAX] {
        let mut r = stopped_by_r2();
        r.set(TcpSetting::R2Ms(ms));
        let sent = r.all();
        r.quiet();
        assert_eq!(sent.len(), 1, "R2 is not reached any more: {ms}");
        assert_eq!(seq_of(&sent[0]), r.ack);
        assert_eq!(text_len(&sent[0]), 1);
    }
}

/// The user timeout of a connection nothing waits below for.
#[test]
fn a_user_timeout_ends_a_connection() {
    let mut r = Run::open(0, 4000, &[]);
    r.set(TcpSetting::UserTimeoutMs(700));
    r.w.now = 1000;
    r.send(100);
    assert_eq!(r.all().len(), 1);
    r.w.now = 1699;
    r.quiet();
    assert_eq!(r.state(), Some(TcpState::Established));
    r.w.now = 1700;
    r.quiet();
    assert_eq!(r.state(), None);
}

/// The first keep-alive goes one interval after the last segment or call,
/// also at a late poll (RFC 9293 3.8.4).
#[test]
fn the_first_keep_alive_goes_after_its_interval() {
    for late in [0, 1, 7000] {
        let mut r = Run::open(0, 4000, &[TcpSetting::KeepAliveMs(3000)]);
        r.w.now = 1000;
        r.send(100);
        assert_eq!(r.all().len(), 1);
        r.w.now = 1100;
        r.ack = r.ack.wrapping_add(100);
        r.peer_sends(F_ACK, 4000, &[]);
        r.w.now = 4100;
        r.quiet();
        r.w.now = 4101 + late;
        let sent = r.all();
        assert_eq!(sent.len(), 1);
        assert_eq!(seq_of(&sent[0]), r.ack.wrapping_sub(1));
        r.quiet();
    }
}

/// An ACK owed for 500 ms and more goes at a late poll, or waits for the layer
/// below (RFC 9293 3.8.6.3).
#[test]
fn an_ack_owed_for_long_goes_or_waits_below() {
    let mut r = Run::open(0, 4000, &[]);
    r.w.now = 1000;
    r.peer_sends(F_ACK | F_PSH, 4000, &[7; 100]);
    r.w.now = 1700;
    let now = r.w.now;
    assert!(Layer::prepare(&mut r.w.hosts[0], now).is_some());
    Layer::deferred(&mut r.w.hosts[0], now);
    assert!(Layer::prepare(&mut r.w.hosts[0], now).is_none());
    assert!(r.w.hosts[0].waits_below());
    // What was put off earlier is asked for again at the next time.
    r.w.now = 1701;
    let sent = r.all();
    assert_eq!(sent.len(), 1);
    assert_eq!(ack_of(&sent[0]), r.seq);
    r.quiet();
}

/// TIME-WAIT is over after two MSL, also at a late poll (RFC 9293 3.6.1).
#[test]
fn time_wait_ends_after_two_msl() {
    for late in [0, 9000] {
        let mut r = Run::open(0, 4000, &[]);
        r.w.now = 1000;
        r.close();
        r.peer_sends(F_ACK | F_FIN, 4000, &[]);
        let _ = r.all();
        assert_eq!(r.state(), Some(TcpState::TimeWait));
        r.w.now = 1000 + 240_000 - 1;
        r.quiet();
        assert_eq!(r.state(), Some(TcpState::TimeWait));
        r.w.now += 1 + late;
        r.quiet();
        assert_eq!(r.state(), None);
    }
}

/// The ACK of the FIN ends a connection the peer closed first, at once
/// (RFC 9293 3.10.7.4, LAST-ACK STATE).
#[test]
fn the_ack_of_the_fin_ends_last_ack() {
    let mut r = Run::open(0, 4000, &[]);
    r.w.now = 1000;
    r.peer_sends(F_ACK | F_FIN, 4000, &[]);
    let _ = r.all();
    r.close();
    r.quiet();
    assert_eq!(r.state(), Some(TcpState::LastAck));
    r.peer_sends(F_ACK, 4000, &[]);
    assert_eq!(r.state(), None);
}
