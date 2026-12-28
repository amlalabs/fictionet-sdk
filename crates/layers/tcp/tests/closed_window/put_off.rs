//! The layer below answers `Sending::Later` for a segment into a closed
//! window.

use fictionet_interface_streams::tcp::{TcpReport, TcpSetting};
use fictionet_proto_tcp::tcp::flags::ACK;

use crate::peer::{Open, Peer, Says, Waits, closed};

/// The probe stays owed, goes when the layer below can send again, and the
/// next one waits from then.
#[test]
fn a_probe_put_off_below_goes_later() {
    let (mut p, una) = closed(Waits::Text);
    let due = p.end.wake();
    p.end.puts_off(due);
    p.end.unblocks();
    assert!(p.hears_one(due + 7).is_probe(una));
    assert_eq!(p.end.wake(), due + 7 + 1000);
}

/// While the link takes no probe, only the retransmission timer runs: the row
/// is asked for again when the link is free, and no earlier than that timer.
#[test]
fn a_probe_put_off_again_leaves_one_timer() {
    for answered in [0, 1] {
        let (mut p, una) = closed(Waits::Text);
        let _ = p.times(una, answered, true);
        let due = p.end.wake();
        p.end.puts_off(due);
        for again in [100, 200, 900] {
            assert_eq!(p.end.wake(), due + 1000);
            p.end.unblocks();
            p.end.puts_off(due + again);
        }
        assert_eq!(p.end.wake(), due + 1000);
    }
}

/// A first segment put off, and then the window closed before it went: its
/// retry has backed off the RTO once (RFC 6298 section 5.5) before the first
/// probe is due, so that one waits 2 s from the time the window closed (RFC
/// 9293 section 3.8.6.1, SHLD-29), and the waits double from there. Each
/// timeout counts once.
#[test]
fn probes_after_a_segment_put_off_wait_the_backed_off_rto() {
    let (mut p, una) = Peer::open(Open::default());
    p.end.send(&[7; 100]);
    p.end.puts_off(10);
    p.end.unblocks();
    p.tells(20, una, 0);
    p.hears_nothing(20);
    let (at, _) = p.times(una, 3, false);
    assert_eq!(at, [2020, 4020, 8020]);
    assert_eq!(p.end.reports(8020), []);
    let (at, ended) = p.times(una, 100, false);
    assert_eq!(at, [16_020, 32_020, 64_020, 124_020]);
    assert_eq!(ended, Some(184_020));
}

/// A first segment put off goes at its retry, one RTO later, or put off
/// again at the next, twice as long after: before a keep-alive that fell due
/// while it waited, and no retry leaves a timer behind.
#[test]
fn a_segment_put_off_goes_before_the_keep_alive() {
    for (puts_off, goes) in [(&[10][..], 1010), (&[10, 1010], 3010)] {
        let (mut p, una) = Peer::open(Open::default());
        p.end.set(1, TcpSetting::KeepAliveMs(5));
        p.end.send(&[0x5a; 100]);
        for &at in puts_off {
            p.end.puts_off(at);
            assert!(p.end.wake() > at);
            p.end.unblocks();
        }
        let text = p.hears_one(goes);
        assert_eq!((text.seq, text.text), (una, 100));
        assert!(p.end.wake() > goes);
    }
}

/// Text that an older right edge has room for is put off below while the
/// window is closed, and then held back behind more text.
fn text_put_off_into_a_closed_window() -> (Peer, u32) {
    let (mut p, first) = Peer::open(Open::default());
    p.end.send(&[7; 100]);
    assert_eq!(p.hears_one(10).text, 100);
    let una = first.wrapping_add(100);
    for (at, ahead, ack, window) in [(20, 10, first, 100), (21, 0, una, 5000)] {
        let says = Says {
            ahead,
            flags: ACK,
            ack,
            window,
            text: &[1],
        };
        p.says(at, says);
        assert_eq!(p.hears_one(at).text, 0);
    }
    p.end.send(&[8; 10]);
    p.end.puts_off(30);
    p.end.send(&[9; 1000]);
    (p, una)
}

/// The user timeout runs from the time the text was put off, and the probes go
/// on with it.
#[test]
fn the_probes_after_text_put_off_go_on_with_its_time() {
    let (mut p, una) = text_put_off_into_a_closed_window();
    p.end.set(30, TcpSetting::UserTimeoutMs(5000));
    p.end.unblocks();
    let (at, ended) = p.times(una, 100, false);
    assert_eq!((at, ended), (vec![1021, 2021, 4021], Some(5030)));
    assert_eq!(p.end.reports(5030), [TcpReport::UserTimeout]);
}

/// While the link takes nothing the retransmission timer counts to R1, and the
/// timer of the probes, which also runs, does not: the third timeout, after 1,
/// 2 and 4 seconds, reaches R1 (RFC 9293 section 3.8.3).
#[test]
fn one_timer_counts_what_is_put_off() {
    let (mut p, _) = text_put_off_into_a_closed_window();
    let mut told = Vec::new();
    let mut now = 30;
    while told.is_empty() {
        now = p.end.wake();
        p.end.has_no_route(now);
        told = p.end.reports(now);
    }
    assert_eq!(
        (now, told),
        (7030, vec![TcpReport::ExcessiveRetransmission])
    );
}

/// A probe that the layer below never takes counts as text does that it never
/// takes: R2 ends the connection (RFC 9293 section 3.8.3), whether it is the
/// first one or comes after one that the peer answered, or did not.
#[test]
fn a_probe_put_off_for_ever_ends_the_connection() {
    for (before, answers) in [(0, false), (1, true), (1, false)] {
        let (mut p, una) = closed(Waits::Text);
        let _ = p.times(una, before, answers);
        let mut now = p.end.wake();
        while p.end.state().is_some() {
            p.end.has_no_route(now);
            now += 500;
            assert!(now < 400_000, "R2 is long over");
        }
        let told = p.end.reports(now);
        assert_eq!(
            told,
            [TcpReport::ExcessiveRetransmission, TcpReport::Aborted]
        );
    }
}

/// The count to R2 and the user timeout runs from the time a probe was first
/// put off, not from the time it went (RFC 9293 sections 3.8.3 and 3.10.8): a
/// link that is full now and then does not move the end.
#[test]
fn a_probe_put_off_counts_from_then() {
    for (setting, went, end) in [
        (
            TcpSetting::UserTimeoutMs(20_000),
            &[11_000, 19_000][..],
            21_000,
        ),
        (TcpSetting::R2Ms(13_000), &[11_000], 19_000),
    ] {
        for (answered, begun) in [(0, 20), (1, 1020)] {
            let (mut p, una) = closed(Waits::Text);
            p.end.set(20, setting);
            let _ = p.times(una, answered, true);
            for ms in [1000, 2500, 4000, 5500] {
                assert!(p.end.has_no_route(begun + ms));
            }
            assert!(p.hears_one(begun + 7000).is_probe(una));
            let (at, ended) = p.times(una, 100, false);
            let went: Vec<_> = went.iter().map(|ms| begun + ms).collect();
            assert_eq!((at, ended), (went, Some(begun + end)));
        }
    }
}

/// Text is put off, then the window closes, and the layer below takes no
/// probe either: R2 counts from the first probe put off and ends the
/// connection (RFC 9293 section 3.8.3).
#[test]
fn a_probe_put_off_after_its_text_counts_to_r2() {
    let (mut p, una) = Peer::open(Open::default());
    p.end.set(1, TcpSetting::R2Ms(20_000));
    p.end.send(&[7; 100]);
    assert!(p.end.has_no_route(10));
    p.tells(20, una, 0);
    let mut now = 20;
    while p.end.state().is_some() {
        p.end.has_no_route(now);
        now += 500;
        assert!(now < 60_000, "R2 is long over");
    }
    let told = p.end.reports(now);
    assert_eq!(
        told,
        [TcpReport::ExcessiveRetransmission, TcpReport::Aborted]
    );
}

/// The peer answered text that went again into its closed window, and then
/// took it. That says nothing of the next text: a probe for it that the link
/// never takes counts to R2 (RFC 9293 section 3.8.3).
#[test]
fn an_answer_to_older_text_does_not_answer_a_probe_put_off() {
    let (mut p, first) = Peer::open(Open::default());
    p.end.send(&[7; 100]);
    assert_eq!(p.hears_one(10).text, 100);
    p.tells(20, first, 0);
    assert_eq!(p.hears_one(1010).text, 1);
    p.tells(1020, first, 0);
    p.tells(1030, first.wrapping_add(100), 0);
    p.end.send(&[8; 100]);
    p.hears_nothing(1030);
    p.end.set(1030, TcpSetting::R2Ms(20_000));
    let mut now = p.end.wake();
    while p.end.state().is_some() {
        p.end.has_no_route(now);
        now += 500;
        assert!(now < 400_000, "R2 is long over");
    }
}

/// R2 stops the probe that the layer below put off, and that layer can send
/// again before the retransmission timer runs out: the probe does not go, and
/// that timer ends the connection (RFC 9293 section 3.8.3).
#[test]
fn a_probe_that_r2_stops_leaves_the_timer_that_ends_the_connection() {
    let (mut p, _) = closed(Waits::Text);
    p.end.set(20, TcpSetting::R2Ms(20_000));
    for at in [1020, 2020, 4020, 8020, 16_020] {
        assert_eq!(p.end.wake(), at);
        p.end.puts_off(at);
    }
    p.end.unblocks();
    p.hears_nothing(25_000);
    assert_eq!(p.end.wake(), 32_020);
    p.hears_nothing(32_020);
    assert!(p.end.state().is_none());
}
