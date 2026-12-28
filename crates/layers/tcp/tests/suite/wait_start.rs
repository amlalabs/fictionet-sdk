//! Text or a FIN waits with nothing unacknowledged: a closed window is probed
//! after the retransmission timeout (RFC 9293 3.8.6.1), and text held back for a
//! larger window goes after the override timeout (3.8.6.2.1). The first runs from the time the
//! window closed, the second from the arrival that left the text waiting, however
//! late the polls come. A call may be told an old time, so what it leaves waiting
//! in an open window waits from the next poll or arrival.
//!
//! A read by place moves the clock to its own time, and the wake follows
//! (`PlaceCallsOk` of the layer's acceptance).

use crate::common::two_hosts::{World, address};
use crate::common::{
    B_TO_A, F_ACK, F_ECE, F_FIN, F_RST, F_SYN, bytes_of, flags_of, seq_of, text_len,
};
use fictionet_core::Address;
use fictionet_core::layer::Layer;
use fictionet_interface_streams::tcp::{TcpHostAnswer, TcpHostCall, TcpName, TcpSetting, TcpState};
use fictionet_proto_tcp::segment::{Outgoing, Summary, Timestamps};

/// The host 0, connected to a peer the test writes.
struct Run {
    w: World,
    name: TcpName,
    /// The peer's next sequence number, and what it acknowledges.
    seq: u32,
    ack: u32,
    /// The peer's `TSval`, once `Timestamps` is set.
    stamp: Option<u32>,
}

impl Run {
    fn set(&mut self, setting: TcpSetting) {
        let name = self.name;
        let answer = self.w.call(0, TcpHostCall::Set { name, setting });
        assert_eq!(answer, TcpHostAnswer::Taken);
    }

    /// A segment of the peer arrives.
    fn peer_sends(&mut self, flags: u8, window: u16, text: &[u8]) {
        let mut options = Summary::absent();
        options.timestamps = self.stamp.map(|value| Timestamps { value, echo: 0 });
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
        Self::answered(rtt, window, F_SYN | F_ACK, before)
    }

    /// As `open`, with the flags of the peer's answer.
    fn answered(rtt: u64, window: u16, flags: u8, before: &[TcpSetting]) -> Self {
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
            stamp: before
                .contains(&TcpSetting::Timestamps(true))
                .then_some(1000),
        };
        for s in before {
            run.set(*s);
        }
        let syn = run.w.send_one(0).expect("the SYN");
        run.ack = seq_of(&syn).wrapping_add(1);
        run.w.now += rtt;
        run.peer_sends(flags, window, &[]);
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

    /// The host has one segment, the probe of the closed window: empty, one before SND.UNA.
    fn probes(&mut self) {
        let sent = self.all();
        assert_eq!(sent.len(), 1);
        assert_eq!(seq_of(&sent[0]), self.ack.wrapping_sub(1));
        assert_eq!((text_len(&sent[0]), flags_of(&sent[0])), (0, F_ACK));
    }

    /// `prepare` has no segment, and nothing waits below.
    fn quiet(&mut self) {
        let now = self.w.now;
        assert!(Layer::prepare(&mut self.w.hosts[0], now).is_none());
        assert!(!self.w.hosts[0].waits_below());
    }

    /// The host has one segment, and the layer below puts it off.
    fn put_off(&mut self) {
        let now = self.w.now;
        let host = &mut self.w.hosts[0];
        assert!(Layer::prepare(host, now).is_some());
        Layer::deferred(host, now);
        assert!(Layer::prepare(host, now).is_none());
        assert!(host.waits_below());
    }

    fn wake(&self) -> u64 {
        Layer::wake(&self.w.hosts[0])
    }
}

/// A closed window stood for longer than the retransmission timeout with text
/// waiting and nothing sent, and the poll came late (RFC 9293 3.8.6.1).
#[test]
fn a_closed_window_is_probed_at_a_late_poll() {
    let mut r = Run::open(0, 4000, &[]);
    r.w.now = 1000;
    r.send(100);
    r.peer_sends(F_ACK, 0, &[]);
    r.w.now = 4000;
    let sent = r.all();
    r.quiet();
    assert_eq!(sent.len(), 1, "a window closed for 3 s, timeout 1 s");
}

/// An arrival left text waiting for a larger window, and the poll came late
/// (RFC 9293 3.8.6.2.1).
#[test]
fn text_held_back_goes_at_a_late_poll() {
    let mut r = Run::open(0, 500, &[]);
    r.w.now = 1000;
    r.send(400);
    r.peer_sends(F_ACK, 100, &[]);
    r.w.now = 4000;
    let sent = r.all();
    r.quiet();
    assert_eq!(sent.len(), 1, "text held for 3 s, override 1 s at most");
}

/// A poll before the probe is due does not put it off, nor does another SEND.
#[test]
fn a_poll_or_a_send_does_not_put_the_probe_off() {
    let mut r = Run::open(0, 4000, &[]);
    r.w.now = 1000;
    r.send(100);
    r.peer_sends(F_ACK, 0, &[]);
    r.w.now = 1900;
    r.quiet();
    assert_eq!(r.wake(), 2000);
    r.send(100);
    r.quiet();
    assert_eq!(r.wake(), 2000);
}

/// The FIN alone waits behind a closed window as text does.
#[test]
fn a_fin_behind_a_closed_window_is_probed_at_a_late_poll() {
    let mut r = Run::open(0, 4000, &[]);
    r.w.now = 1000;
    let name = r.name;
    assert_eq!(
        r.w.call(0, TcpHostCall::Close { name }),
        TcpHostAnswer::Taken
    );
    r.peer_sends(F_ACK, 0, &[]);
    r.w.now = 4000;
    r.probes();
}

/// A window that opens by a little after a long closed one: the text goes after
/// the override timeout, not after the probe's backed-off timer.
#[test]
fn a_window_that_opens_a_little_ends_the_probe_timer() {
    let mut r = Run::open(0, 4000, &[]);
    r.w.now = 1000;
    r.peer_sends(F_ACK, 0, &[]);
    r.send(400);
    r.quiet();
    for _ in 0..5 {
        r.w.now = r.wake();
        r.probes();
    }
    r.w.now += 5;
    r.peer_sends(F_ACK, 0, &[]);
    r.quiet();
    assert!(r.wake() > r.w.now + 10_000);
    r.w.now += 45;
    r.peer_sends(F_ACK, 100, &[]);
    r.quiet();
    assert_eq!(r.wake(), r.w.now + 200);
    r.w.now += 200;
    let sent = r.all();
    assert_eq!(sent.len(), 1);
    assert_eq!(text_len(&sent[0]), 100);
}

/// Text that waits for a larger window goes the moment an ECN-Echo's hold ends:
/// "The sending TCP will then be able to send a new packet only when the
/// retransmit timer expires" (RFC 3168 6.1.2), and the override timeout, one
/// second at most (RFC 9293 3.8.6.2.1), has run out by then.
#[test]
fn text_held_back_goes_when_an_ecn_hold_ends() {
    for queued_first in [false, true] {
        let ecn = [TcpSetting::Ecn(true)];
        let mut r = Run::answered(10, 4000, F_SYN | F_ACK | F_ECE, &ecn);
        // Each ECN-Echo halves cwnd. The third finds one segment and holds.
        for round in 1..=3 {
            r.w.now += 100;
            r.send(200);
            let sent = r.all();
            assert_eq!(sent.iter().map(|s| text_len(s)).sum::<usize>(), 200);
            if queued_first && round == 3 {
                r.send(200);
            }
            r.w.now += 10;
            r.ack = r.ack.wrapping_add(200);
            r.peer_sends(F_ACK | F_ECE, 4000, &[]);
            r.quiet();
        }
        if !queued_first {
            r.send(200);
        }
        r.peer_sends(F_ACK, 100, &[]);
        r.quiet();
        let held = r.w.now;
        for _ in 0..4 {
            r.w.now = r.wake();
            let sent = r.all();
            if !sent.is_empty() {
                assert_eq!(text_len(&sent[0]), 100);
                break;
            }
        }
        assert_eq!(r.w.now, held + 1000, "the text came first: {queued_first}");
    }
}

/// Text the layer below put off waits for that layer: the override timer does
/// not wake the host for it, also after another SEND.
#[test]
fn text_put_off_below_has_no_override_timer() {
    let mut r = Run::open(0, 4000, &[]);
    r.w.now = 1000;
    r.send(100);
    r.put_off();
    assert_eq!(r.wake(), 2000);
    r.send(100);
    r.w.now = 1001;
    r.put_off();
    assert_eq!(r.wake(), 2000);
    r.w.hosts[0].unblocked();
    let sent = r.all();
    assert_eq!(sent.len(), 1);
    assert_eq!(text_len(&sent[0]), 200);
}

/// The host leaves something waiting: 400 octets by either SEND, those and a
/// FIN, or a FIN alone.
fn leave_waiting(r: &mut Run, call: usize) {
    match call {
        0 => {
            let now = r.w.now;
            assert_eq!(r.w.hosts[0].write_send_at(now, 0, &[7; 400]), Ok(400));
        }
        1 | 2 => r.send(400),
        _ => {}
    }
    if call >= 2 {
        let name = r.name;
        let answer = r.w.call(0, TcpHostCall::Close { name });
        assert_eq!(answer, TcpHostAnswer::Taken);
    }
}

/// What a call leaves waiting in an open window waits its whole timeout from
/// the poll after the call, or from an arrival before that poll: the time the
/// host is told at the call may be older than the call. Until then the wake is
/// at once.
#[test]
fn a_call_waits_from_the_next_poll() {
    for (call, sleep) in (0..4).flat_map(|call| [0, 50, 199, 500, 5000].map(|s| (call, s))) {
        for arrives in [false, true] {
            let mut r = Run::open(0, 500, &[]);
            r.w.now = 1000;
            r.peer_sends(F_ACK, 100, &[]);
            r.quiet();
            leave_waiting(&mut r, call);
            assert!(r.wake() <= 1000, "call {call}");
            r.w.now += sleep;
            if call == 3 {
                // A FIN alone does not wait for a larger window.
                assert_eq!(r.all().len(), 1);
                continue;
            }
            let due = r.w.now + 200;
            if arrives {
                r.peer_sends(F_ACK, 100, &[]);
                r.w.now += 10;
            }
            r.quiet();
            assert_eq!(r.wake(), due, "call {call}, {sleep} ms");
            r.w.now = due;
            assert_eq!(r.all().len(), 1);
        }
    }
}

/// "The transmitting host SHOULD send the first zero-window probe when a zero
/// window has existed for the retransmission timeout period" (RFC 9293
/// 3.8.6.1): the time runs from the segment that closed the window at 1000,
/// whenever the text or the FIN comes and whatever ACKs come after.
#[test]
fn a_call_behind_a_closed_window_is_probed_from_its_closing() {
    for (call, sleep) in (0..4).flat_map(|call| [0, 50, 900, 999, 1000, 4000].map(|s| (call, s))) {
        for (late, arrives) in [(0, false), (0, true), (400, false), (400, true)] {
            let mut r = Run::open(0, 500, &[]);
            r.w.now = 1000;
            r.peer_sends(F_ACK, 0, &[]);
            r.quiet();
            r.w.now += late;
            r.quiet();
            leave_waiting(&mut r, call);
            assert!(r.wake() <= r.w.now, "call {call}");
            r.w.now += sleep;
            if arrives {
                r.peer_sends(F_ACK, 0, &[]);
            }
            if r.w.now < 2000 {
                r.quiet();
                assert_eq!(
                    r.wake(),
                    2000,
                    "call {call}, {late} ms after the closing, {sleep} ms"
                );
                r.w.now = 2000;
            }
            r.probes();
        }
    }
}

/// A window the peer's SYN,ACK closes, one that closes later, and one that
/// closes again each start the probe's wait anew.
#[test]
fn a_probe_waits_the_whole_timeout_from_each_closing() {
    let mut r = Run::open(300, 0, &[]);
    let closed = r.w.now;
    r.w.now += 100;
    r.send(400);
    r.quiet();
    assert_eq!(r.wake(), closed + 1000);
    let mut r = Run::open(0, 0, &[]);
    r.w.now = 400;
    r.peer_sends(F_ACK, 4000, &[]);
    r.w.now = 700;
    r.peer_sends(F_ACK, 0, &[]);
    r.quiet();
    r.send(400);
    r.w.now = 800;
    r.quiet();
    assert_eq!(r.wake(), 1700);
}

/// The peer answers a probe and keeps the window closed: the next probe waits
/// the whole timeout, backed off as it is, from the last one.
#[test]
fn a_probe_after_an_answered_one_waits_the_whole_backed_off_timeout() {
    let mut r = Run::open(0, 4000, &[]);
    r.w.now = 1000;
    r.send(100);
    r.peer_sends(F_ACK, 0, &[]);
    r.quiet();
    for due in [2000, 3000, 5000] {
        assert_eq!(r.wake(), due);
        r.w.now = due;
        r.probes();
    }
    r.w.now = 5100;
    r.peer_sends(F_ACK, 0, &[]);
    r.quiet();
    assert_eq!(r.wake(), 9000);
    r.w.now = 8999;
    r.quiet();
    r.w.now = 9000;
    r.probes();
}

/// Text sent in a sleep, behind a closed window that opens by a little before
/// the next poll, waits the whole override timeout too, however long the sleep
/// was (RFC 9293 section 3.8.6.2.1: at least 0.1 seconds).
#[test]
fn a_window_that_opens_after_a_sleep_does_not_cut_the_override_timeout() {
    for sleep in [0, 500, 800, 850, 950, 999, 1000, 1001, 5000] {
        let mut r = Run::open(0, 4000, &[]);
        r.w.now = 1000;
        r.peer_sends(F_ACK, 0, &[]);
        r.quiet();
        r.send(400);
        r.w.now += sleep;
        r.peer_sends(F_ACK, 100, &[]);
        r.quiet();
        assert_eq!(r.wake(), r.w.now + 200, "opened after {sleep} ms");
        r.w.now += 200;
        let sent = r.all();
        assert_eq!(sent.len(), 1);
        assert_eq!(text_len(&sent[0]), 100);
    }
}

/// A peer opens its window by a little and closes it, again and again. The
/// text goes at the first override timeout that ends in an open window (RFC
/// 9293 section 3.8.6.2.1). A window that closes sooner is probed once it has
/// been closed for the retransmission timeout (section 3.8.6.1), and not before.
#[test]
fn a_window_that_opens_and_closes_is_probed_one_timeout_after_it_last_closed() {
    for step in [10, 50, 90, 110, 150, 190, 210, 500] {
        let mut r = Run::open(0, 4000, &[]);
        r.w.now = 1000;
        r.send(400);
        r.peer_sends(F_ACK, 0, &[]);
        r.quiet();
        let end = 1000 + 20 * step;
        let mut window = 0;
        let mut sent = Vec::new();
        while sent.is_empty() && r.w.now < end {
            r.w.now += 1;
            if (r.w.now - 1000).is_multiple_of(step) {
                window = 100 - window;
                r.peer_sends(F_ACK, window, &[]);
            }
            sent = r.all();
        }
        if step > 200 {
            assert_eq!(r.w.now, 1000 + step + 200, "steps of {step} ms");
            assert_eq!(text_len(&sent[0]), 100);
        } else {
            assert!(sent.is_empty(), "steps of {step} ms: sent at {}", r.w.now);
            assert_eq!(r.wake(), end + 1000, "steps of {step} ms");
            r.w.now = end + 1000;
            r.probes();
        }
    }
}

/// The peer took all of a window of 400 octets, and says so in a segment older than the last
/// window update, which offers `offered` more: SND.WND stays 400 (RFC 9293 section 3.10.7.4).
fn after_an_older_ack(offered: u16) -> Run {
    let mut r = Run::open(0, 400, &[TcpSetting::Nagle(false)]);
    r.w.now = 1000;
    r.send(400);
    let sent: usize = r.all().iter().map(|s| text_len(s)).sum();
    assert_eq!(sent, 400);
    let next = r.seq;
    r.seq = next.wrapping_add(100);
    r.peer_sends(F_ACK, 400, &[1]);
    r.seq = next;
    r.ack = r.ack.wrapping_add(400);
    r.peer_sends(F_ACK, offered, &[]);
    let _ = r.all();
    r
}

/// After an older segment acknowledged all, text goes at once up to the edge it offered. With no
/// edge ahead it is probed once, one timeout after that segment (RFC 9293 section 3.8.6.1).
#[test]
fn text_after_an_older_ack_goes_at_once_or_is_probed_once() {
    for count in [1, 2, 300] {
        let mut r = after_an_older_ack(400);
        r.w.now = 1400;
        r.send(count);
        let sent = r.all();
        assert_eq!(sent.len(), 1, "{count} octets");
        assert_eq!(text_len(&sent[0]), count);
        assert_eq!(r.wake(), 2400, "{count} octets");
        r.quiet();

        let mut r = after_an_older_ack(0);
        r.w.now = 1400;
        r.send(count);
        r.quiet();
        assert_eq!(r.wake(), 2000, "{count} octets");
        r.w.now = 2000;
        r.probes();
        r.quiet();
    }
}

/// Text sent after an older segment acknowledged all is lost. The poll or an older segment sees
/// the expiry, and what is first unacknowledged goes again at once (RFC 9293 section 3.10.8).
#[test]
fn text_after_an_older_ack_goes_again_at_the_timeout() {
    for arrives in [false, true] {
        for count in [1, 2, 300] {
            let mut r = after_an_older_ack(400);
            r.send(count);
            let first = r.all();
            assert_eq!(first.len(), 1);
            r.w.now = r.wake();
            assert_eq!(r.w.now, 2000);
            if arrives {
                r.peer_sends(F_ACK, 400, &[]);
                assert!(r.wake() <= r.w.now, "{count} octets");
            }
            let again = r.all();
            assert_eq!(again.len(), 1, "{count} octets, arrival {arrives}");
            assert_eq!(seq_of(&again[0]), seq_of(&first[0]));
            assert!(text_len(&again[0]) >= 1);
            r.quiet();
        }
    }
}

/// Text the layer below put off, and that then no longer fits the window: a
/// smaller window came, or a SEND made it more. It has waited since it was
/// first put off, so a poll 4 s later sends what fits (RFC 9293 3.8.6.2.1).
#[test]
fn text_put_off_and_then_held_back_goes_at_a_late_poll() {
    for shrinks in [true, false] {
        let mut r = Run::open(0, 4000, &[]);
        r.w.now = 1000;
        if shrinks {
            r.send(400);
            r.put_off();
            r.w.now = 1100;
            r.peer_sends(F_ACK, 100, &[]);
        } else {
            r.peer_sends(F_ACK, 100, &[]);
            r.send(100);
            r.put_off();
            r.send(300);
        }
        r.w.hosts[0].unblocked();
        r.w.now = 1150;
        r.quiet();
        assert_eq!(r.wake(), 1200, "a smaller window: {shrinks}");
        r.w.now = 5000;
        let sent = r.all();
        assert_eq!(sent.len(), 1);
        assert_eq!(text_len(&sent[0]), 100);
    }
}

/// An ACK is put off below while text waits for a larger window. The text has
/// waited since that poll, so a poll 4 s later sends what fits (RFC 9293
/// 3.8.6.2.1).
#[test]
fn text_held_back_beside_a_put_off_ack_goes_at_a_late_poll() {
    for sends_first in [true, false] {
        let mut r = Run::open(0, 4000, &[]);
        r.w.now = 1000;
        r.peer_sends(F_ACK | F_FIN, 100, &[]);
        if sends_first {
            r.send(400);
        }
        r.put_off();
        if !sends_first {
            r.send(400);
            r.put_off();
        }
        r.w.now = 5000;
        let sent: usize = r.all().iter().map(|s| text_len(s)).sum();
        assert_eq!(sent, 100, "the SEND came first: {sends_first}");
    }
}

/// Ten ready octets are read by place at `now`, and no window update is owed.
/// The wake before the read and the wake after it.
fn wakes_of_read(r: &mut Run, now: u64) -> (u64, u64) {
    let before = r.wake();
    let read = r.w.hosts[0].read_recv_at(now, 0, &mut [0; 10]);
    assert_eq!(read, Ok((10, false)));
    (before, r.wake())
}

/// A read by place moves the clock, and a segment the layer below put off at an
/// earlier clock is due at once: the wake comes sooner though the read leaves
/// nothing owed (`PlaceCallsOk` asks `waitsBelow` for this).
#[test]
fn a_read_at_a_later_time_makes_a_put_off_segment_due() {
    for (now, after) in [(5, 1005), (6, 0)] {
        let mut r = Run::open(0, 4000, &[]);
        r.w.now = 5;
        r.peer_sends(F_ACK, 4000, &[7; 10]);
        let _ = r.all();
        r.send(100);
        r.put_off();
        assert_eq!(wakes_of_read(&mut r, now), (1005, after), "read at {now}");
    }
}

/// In FIN-WAIT-2 no timer runs. From the middle of the clock's range on the
/// host wakes at `u64::MAX - 1` for such a connection, so a read by place that
/// moves the clock there brings the wake forward with nothing put off or owed
/// (`PlaceCallsOk` asks for a time below `u64::MAX / 2` for this).
#[test]
fn a_read_in_the_last_half_of_the_clock_brings_the_wake_forward() {
    const HALF: u64 = u64::MAX / 2;
    for (now, after) in [(HALF - 1, u64::MAX), (HALF, u64::MAX - 1)] {
        let mut r = Run::open(0, 4000, &[]);
        let name = r.name;
        let answer = r.w.call(0, TcpHostCall::Close { name });
        assert_eq!(answer, TcpHostAnswer::Taken);
        assert_eq!(r.all().len(), 1);
        r.ack = r.ack.wrapping_add(1);
        r.peer_sends(F_ACK, 4000, &[7; 10]);
        let _ = r.all();
        r.quiet();
        assert_eq!(r.state(), Some(TcpState::FinWait2));
        assert_eq!(wakes_of_read(&mut r, now), (u64::MAX, after), "at {now}");
    }
}

/// Text is held back for a larger window, and a segment comes that TCP refuses,
/// answers with an ACK alone, or takes nothing from. The text has waited since
/// that segment all the same, so a poll 4 s later sends what fits (RFC 9293
/// 3.8.6.2.1).
#[test]
fn text_held_back_waits_from_a_segment_that_changes_nothing() {
    // What comes, its flags, and how far its SEG.SEQ and SEG.ACK lie from
    // RCV.NXT and SND.UNA.
    let segments: [(&str, u8, i32, i32, &[u8]); 10] = [
        ("the SYN,ACK again", F_SYN | F_ACK, -1, 0, &[]),
        ("an octet again", F_ACK, -1, 0, &[1]),
        ("an octet past the window", F_ACK, 1 << 30, 0, &[1]),
        ("a SYN in the window", F_SYN, 0, 0, &[]),
        ("a reset past RCV.NXT", F_RST, 1, 0, &[]),
        ("a reset past the window", F_RST, 1 << 30, 0, &[]),
        ("no ACK", 0, 0, 0, &[]),
        ("an ACK of octets never sent", F_ACK, 0, 1, &[]),
        ("an older ACK", F_ACK, 0, -5, &[]),
        ("an old timestamp", F_ACK, 0, 0, &[]),
    ];
    for (what, flags, seq, ack, text) in segments {
        let old_stamp = what == "an old timestamp";
        let mut r = Run::open(0, 500, &[TcpSetting::Timestamps(old_stamp)]);
        r.w.now = 1000;
        r.send(10);
        assert_eq!(r.all().len(), 1);
        r.ack = r.ack.wrapping_add(10);
        r.peer_sends(F_ACK, 100, &[]);
        r.quiet();
        r.send(400);
        r.seq = r.seq.wrapping_add_signed(seq);
        r.ack = r.ack.wrapping_add_signed(ack);
        r.stamp = r.stamp.map(|value| value - 1);
        r.peer_sends(flags, 100, text);
        r.w.now = 5000;
        let sent: usize = r.all().iter().map(|s| text_len(s)).sum();
        assert_eq!(sent, 100, "{what}");
    }
}
