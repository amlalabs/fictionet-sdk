//! A peer that stops answering the probes of its closed window: R1, R2
//! (section 3.8.3) and the user timeout (section 3.9.1) count from the first
//! probe without an answer, and keep-alives have no part in it.

use fictionet_interface_streams::tcp::{TcpReport, TcpSetting, TcpState};
use fictionet_layer_tcp::RESETS;
use fictionet_proto_tcp::tcp::flags::{ACK, FIN, RST};

use crate::peer::{Open, Peer, Says, Waits, closed};

/// R1 is reported at the third timeout with a probe unanswered, and the
/// connection ends at the first past R2.
#[test]
fn a_peer_that_never_answers_ends_the_connection() {
    for waits in [Waits::Text, Waits::Fin] {
        let (mut p, una) = closed(waits);
        assert_eq!(p.times(una, 3, false), (vec![1020, 2020, 4020], None));
        assert_eq!(p.end.reports(4020), []);
        assert_eq!(p.times(una, 1, false), (vec![8020], None));
        assert_eq!(p.end.reports(8020), [TcpReport::ExcessiveRetransmission]);
        let rest = (vec![16_020, 32_020, 64_020, 124_020], Some(184_020));
        assert_eq!(p.times(una, 100, false), rest, "{waits:?}");
    }
}

/// A segment that arrives as the probes give up finds the connection closed.
/// Its reset needs a place among the resets the host owes: with all of them
/// taken the segment is dropped and only the owed ones go.
#[test]
fn a_segment_for_a_connection_the_probes_ended_is_reset_if_a_reset_has_room() {
    for (strangers, resets) in [(0, 1), (RESETS - 1, RESETS), (RESETS, RESETS)] {
        let (mut p, una) = closed(Waits::Text);
        assert_eq!(p.times(una, 8, false).1, None);
        for _ in 0..strangers {
            p.stranger(184_020);
        }
        p.tells(184_020, una, 0);
        assert_eq!(p.end.state(), None, "{strangers} resets owed before");
        let sent = p.hears(184_020);
        assert!(sent.iter().all(|s| s.flags & RST != 0), "{sent:?}");
        assert_eq!(sent.len(), resets, "{strangers} resets owed before");
    }
}

/// An answer ends the count and the stall: R1 is reported again only after
/// three more timeouts, and R2 runs from the next probe.
#[test]
fn an_answer_starts_the_count_again() {
    let (mut p, una) = closed(Waits::Text);
    let _ = p.times(una, 4, false);
    assert_eq!(p.end.reports(8020), [TcpReport::ExcessiveRetransmission]);
    p.tells(8021, una, 0);
    let (at, _) = p.times(una, 3, false);
    assert_eq!(at, [16_020, 32_020, 64_020]);
    assert_eq!(p.end.reports(64_020), []);
    assert_eq!(p.times(una, 1, false), (vec![124_020], None));
    assert_eq!(p.end.reports(124_020), [TcpReport::ExcessiveRetransmission]);
    assert_eq!(p.times(una, 100, false), (vec![184_020], Some(244_020)));
}

/// Answers that stop: R2 runs from the first probe without an answer.
#[test]
fn a_peer_that_stops_answering_ends_the_connection() {
    let (mut p, una) = closed(Waits::Text);
    assert_eq!(p.times(una, 4, true), (vec![1020, 2020, 4020, 8020], None));
    let rest = vec![16_020, 32_020, 64_020, 124_020, 184_020];
    assert_eq!(p.times(una, 100, false), (rest, Some(244_020)));
}

/// The user timeout runs from the first unanswered probe.
#[test]
fn the_user_timeout_of_a_closed_window() {
    for (answered, sent, end) in [
        (0, vec![1020, 2020, 4020], 6020),
        (2, vec![4020, 8020], 9020),
    ] {
        let (mut p, una) = closed(Waits::Text);
        p.end.set(20, TcpSetting::UserTimeoutMs(5000));
        assert_eq!(p.times(una, answered, true).1, None);
        assert_eq!(p.times(una, 100, false), (sent, Some(end)));
    }
}

/// While text or the FIN waits for a closed window only its probes go, on
/// their own clock, whatever the keep-alive interval, and none is counted as
/// a keep-alive. Once the window opens and all is acknowledged the
/// keep-alives go again, and two unanswered ones end the connection.
#[test]
fn probes_are_no_keep_alives() {
    for waits in [Waits::Text, Waits::Fin] {
        for answers in [true, false] {
            let (mut p, una) = closed(waits);
            p.end.set(20, TcpSetting::KeepAliveMs(300));
            p.end.set(20, TcpSetting::KeepAliveProbes(2));
            let (at, _) = p.times(una, 5, answers);
            assert_eq!(at, [1020, 2020, 4020, 8020, 16_020], "{waits:?} {answers}");
            p.tells(16_100, una, 4000);
            let mut sent = p.hears(16_100);
            assert_eq!(sent[0].seq, una);
            let mut end = una;
            while let Some(last) = sent.last() {
                end = last
                    .seq
                    .wrapping_add(last.text as u32 + u32::from(last.is_fin()));
                p.tells(16_110, end, 4000);
                sent = p.hears(16_110);
            }
            assert_eq!(p.end.wake(), 16_411, "{waits:?} {answers}");
            assert!(p.hears_one(16_411).is_probe(end));
            let (at, ended) = p.times(end, 100, false);
            assert_eq!((at.len(), ended.is_some()), (1, true), "{at:?} {ended:?}");
        }
    }
}

/// A keep-alive user timeout does not delete a connection whose text or FIN
/// waits for a closed window: the window's probes take over from the
/// keep-alives, as Linux's keep-alive timer leaves a connection with text to
/// send alone. The FIN waits in CLOSE-WAIT.
#[test]
fn keep_alive_user_timeout_waits_for_the_window_probe() {
    for (waits, flags, state) in [
        (Waits::Text, ACK, TcpState::Established),
        (Waits::Fin, ACK | FIN, TcpState::CloseWait),
    ] {
        let (mut p, first) = Peer::open(Open::default());
        p.end.send(&[7; 100]);
        assert_eq!(p.hears_one(10).text, 100);
        let una = first.wrapping_add(100);
        let shut = Says {
            ahead: 0,
            flags,
            ack: una,
            window: 0,
            text: &[],
        };
        p.says(20, shut);
        assert_eq!(p.hears(20).len(), usize::from(waits == Waits::Fin));
        p.end.set(20, TcpSetting::KeepAliveMs(10_000));
        p.end.set(20, TcpSetting::UserTimeoutMs(60_000));
        let (keep_alives, ended) = p.times(una, 2, false);
        assert_eq!(ended, None, "{waits:?}: gone before two keep-alives");
        let now = keep_alives[1] + 500;
        p.hears_nothing(now);
        let over = p.end.wake();
        match waits {
            Waits::Text => p.end.send(&[8; 100]),
            Waits::Fin => p.end.close(now),
        }
        // Asked late, when the keep-alives' user timeout is over.
        assert!(p.hears_one(over).is_probe(una));
        assert_eq!(p.end.state(), Some(state));
        p.hears_nothing(over);
        assert!(p.end.wake() > over, "asks to be called at {over} again");
    }
}

/// The peer never answered the probes at 1020, 2020, 4020 and 8020. R2 ends
/// one millisecond after the time of the next.
fn one_probe_before_r2() -> (Peer, u32, u64) {
    let (mut p, una) = closed(Waits::Text);
    let (at, _) = p.times(una, 4, false);
    assert_eq!(at, [1020, 2020, 4020, 8020]);
    let due = p.end.wake();
    p.end.set(8020, TcpSetting::R2Ms(due - at[0] + 1));
    assert_eq!(p.end.wake(), due);
    (p, una, due)
}

/// No probe goes at `now` or later, and the connection ends.
fn no_probe_from(p: &mut Peer, una: u32, now: u64) {
    let sent = p.hears(now);
    assert!(
        !sent.iter().any(|s| s.is_probe(una)),
        "R2 is over: {sent:?}"
    );
    if p.end.state().is_some() {
        let (at, ended) = p.times(una, 100, false);
        assert!(at.is_empty() && ended.is_some(), "{at:?} {ended:?}");
    }
}

/// A probe asked for at its time goes, before the end of R2.
#[test]
fn a_probe_before_the_end_of_r2_goes() {
    let (mut p, una, due) = one_probe_before_r2();
    assert!(p.hears_one(due).is_probe(una));
    let next = p.end.wake();
    no_probe_from(&mut p, una, next);
}

/// A segment arrives when the probe is due, and the host is asked for
/// segments one millisecond later, past R2: no probe goes.
#[test]
fn a_probe_due_as_a_segment_arrives_waits_for_no_r2() {
    let (mut p, una, due) = one_probe_before_r2();
    let outside = Says {
        ahead: 1_000_000,
        flags: ACK,
        ack: una,
        window: 0,
        text: &[],
    };
    p.says(due, outside);
    no_probe_from(&mut p, una, due + 1);
}

/// The layer below puts the probe off past R2: it does not go.
#[test]
fn a_probe_put_off_below_waits_for_no_r2() {
    let (mut p, una, due) = one_probe_before_r2();
    p.end.puts_off(due);
    p.end.unblocks();
    no_probe_from(&mut p, una, due + 1);
}

/// The window that counts is the one the host may use: an old segment that
/// acknowledges everything updates no window (section 3.10.7.4) and leaves
/// none, though the peer's last was open. Its probes reach R1; an ACK then
/// opens the window, and only a new silence reaches R1 again.
#[test]
fn a_window_used_up_by_an_old_acknowledgment_is_probed() {
    let (mut p, first) = Peer::open(Open {
        window: 320,
        ..Open::default()
    });
    p.sends_text(10, first, &[5; 10]);
    p.tells(11, first, 320);
    p.end.send(&[1; 420]);
    let una = first.wrapping_add(320);
    let mut now = 11;
    while p.hears(now).last().is_none_or(|s| s.end() != una) {
        now = p.end.wake();
        assert!(now < 1000, "the window fills");
    }
    let old = Says {
        ahead: 5_u32.wrapping_sub(10),
        flags: ACK,
        ack: una,
        window: 0,
        text: &[5; 10],
    };
    p.says(now + 1, old);
    p.next = p.next.wrapping_add(5);
    assert!(p.hears(now + 1).iter().all(|s| s.text == 0));
    let mut told = Vec::new();
    for _ in 0..4 {
        assert_eq!(told, []);
        now = p.end.wake();
        assert!(p.hears_one(now).is_probe(una));
        told = p.end.reports(now);
    }
    assert_eq!(told, [TcpReport::ExcessiveRetransmission]);
    p.tells(now + 1, una, 320);
    let (at, _) = p.times(una, 3, false);
    assert_eq!(p.end.reports(at[2]), [], "{at:?}");
    let (at, _) = p.times(una, 1, false);
    assert_eq!(p.end.reports(at[0]), [TcpReport::ExcessiveRetransmission]);
}

/// Once text waits for a closed window the window's probe is the segment
/// that asks the peer, and no keep-alive goes, though its interval is 5 ms:
/// a keep-alive goes, the layer below puts the text off, and the peer closes
/// its window and answers nothing more. The retry of the text has backed off
/// the RTO once before the probe is due.
#[test]
fn text_waiting_for_a_closed_window_stops_the_keep_alives() {
    let (mut p, una) = Peer::open(Open::default());
    p.end.set(1, TcpSetting::KeepAliveMs(5));
    p.hears_nothing(1);
    let now = p.end.wake();
    assert_eq!(now, 7);
    assert!(p.hears_one(now).is_probe(una), "a keep-alive");
    p.end.send(&[0x5a; 100]);
    p.end.puts_off(10);
    p.end.unblocks();
    p.tells(11, una, 0);
    p.hears_nothing(11);
    assert_eq!(p.times(una, 1, false), (vec![2011], None));
}
