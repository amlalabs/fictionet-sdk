//! The probe of a closed window is an empty segment at SND.UNA - 1: the peer
//! answers it with its window, as it answers every segment before its window
//! (section 3.10.7.4, first check). Nothing is outstanding after it, so what
//! waited goes from SND.UNA as soon as the window opens, whatever the time of
//! the next probe.

use fictionet_interface_streams::tcp::{TcpSetting, TcpState};
use fictionet_proto_tcp::tcp::flags::ACK;

use crate::end::Sent;
use crate::peer::{MSS, Open, Peer, Says, Waits, closed, closed_on};

#[test]
fn the_probe_is_empty_and_leaves_nothing_outstanding() {
    for waits in [Waits::Text, Waits::Fin] {
        for timestamps in [false, true] {
            let open = Open {
                timestamps,
                ..Open::default()
            };
            let (mut p, una) = closed_on(open, waits);
            let mut now = 0;
            for _ in 0..5 {
                now = p.end.wake();
                let probe = p.hears_one(now);
                assert!(probe.is_probe(una), "{waits:?} {timestamps}: {probe:?}");
            }
            // An ACK past SND.NXT is answered with SND.NXT (section 3.10.7.4,
            // fifth check): the probes moved nothing.
            p.tells(now + 1, una.wrapping_add(1), 0);
            let answer = p.hears_one(now + 1);
            assert_eq!((answer.seq, answer.text, answer.flags), (una, 0, ACK));
        }
    }
}

/// The first probe goes one RTO after the window closed, the next one RTO
/// later, and from then on each wait is twice the last, to the RTO's ceiling
/// (SHLD-29 and SHLD-30), answered or not.
#[test]
fn the_probes_waits_double() {
    let expected = [
        1020, 2020, 4020, 8020, 16_020, 32_020, 64_020, 124_020, 184_020,
    ];
    for waits in [Waits::Text, Waits::Fin] {
        let (mut p, una) = closed(waits);
        assert_eq!(p.times(una, 9, true), (expected.to_vec(), None));
        assert_eq!(p.end.reports(184_021), [], "answered probes are no failure");
        let (mut p, una) = closed(waits);
        let silent = (expected[..8].to_vec(), Some(184_020));
        assert_eq!(p.times(una, 9, false), silent);
    }
}

/// Probes go, the peer answering all but the last with a closed window; then
/// its window opens to `window`. How long the text waited after that, its
/// distance from SND.UNA and its octets.
fn text_after_the_window_opened(probes: usize, window: u16) -> (u64, u32, usize) {
    let (mut p, una) = closed(Waits::Text);
    let _ = p.times(una, probes - 1, true);
    let (last, _) = p.times(una, 1, false);
    let opened = last[0] + 1;
    p.tells(opened, una, window);
    let mut now = opened;
    loop {
        let sent = p.hears(now);
        if let Some(s) = sent.iter().find(|s| s.text > 0) {
            return (now - opened, s.seq.wrapping_sub(una), s.text);
        }
        now = p.end.wake();
        assert_ne!(now, u64::MAX);
    }
}

/// The window opens for one segment: it goes at once and from SND.UNA,
/// however far apart the probes were.
#[test]
fn a_window_that_opens_is_used_at_once_from_snd_una() {
    for probes in [1, 2, 5, 8] {
        for window in [MSS, 2 * MSS, 4000] {
            assert_eq!(
                text_after_the_window_opened(probes, window),
                (0, 0, usize::from(MSS)),
                "{probes} probes, window {window}"
            );
        }
    }
}

/// The window opens for less than a segment: the text waits for the override
/// timeout (section 3.8.6.2.1), not for the time of the next probe.
#[test]
fn a_small_window_after_long_probes_waits_for_the_override_only() {
    for probes in [1, 5, 8] {
        assert_eq!(text_after_the_window_opened(probes, 100), (200, 0, 100));
    }
}

/// The window opens for less than a segment and closes again before the
/// override timeout: the first probe goes one RTO after it closed (SHLD-29),
/// not at the override timeout of the window that was open.
#[test]
fn a_window_that_closes_again_is_probed_one_rto_later() {
    for probes in [0, 1, 2, 5] {
        for open in [0, 1, 199] {
            let (mut p, una) = closed(Waits::Text);
            let (at, _) = p.times(una, probes, false);
            let opened = at.last().copied().unwrap_or(500);
            p.tells(opened, una, 10);
            p.hears_nothing(opened);
            let closed = opened + open;
            p.tells(closed, una, 0);
            p.hears_nothing(closed);
            let expected = [1000, 2000, 4000].map(|wait| closed + wait);
            assert_eq!(
                p.times(una, 3, true),
                (expected.to_vec(), None),
                "{probes} probes, open for {open} ms"
            );
        }
    }
}

/// The host is asked late, after the time of a probe, and text goes in its
/// place: an older segment acknowledged the flight and left SND.WND (section
/// 3.10.7.4, fifth check). The next closed window is probed one RTO after it
/// closed (SHLD-29).
#[test]
fn text_that_goes_in_place_of_a_probe_ends_the_wait_for_it() {
    let (mut p, una) = Peer::open(Open {
        window: 60,
        ..Open::default()
    });
    let ahead = Says {
        ahead: 10,
        flags: ACK,
        ack: una,
        window: 60,
        text: &[1],
    };
    p.says(10, ahead);
    p.end.send(&[7; 4000]);
    assert_eq!(p.hears_one(10).text, 60);
    let una = una.wrapping_add(60);
    p.tells(20, una, 60);
    let late = 1020;
    assert_eq!(p.hears_one(late).text, 60);
    let closed = late + 100;
    p.tells(closed, una.wrapping_add(60), 0);
    p.hears_nothing(closed);
    let (at, _) = p.times(una.wrapping_add(60), 2, true);
    assert_eq!(at, [closed + 1000, closed + 2000]);
}

/// The FIN goes from SND.UNA as soon as the window has a place for it.
#[test]
fn the_fin_goes_when_the_window_opens() {
    for probes in [1, 5, 12] {
        let (mut p, una) = closed(Waits::Fin);
        let (at, _) = p.times(una, probes, true);
        let now = at[probes - 1] + 2;
        p.tells(now, una, 1);
        let fin = p.hears_one(now);
        assert_eq!((fin.seq, fin.text, fin.is_fin()), (una, 0, true));
        p.tells(now + 1, una.wrapping_add(1), 1);
        assert_eq!(p.end.state(), Some(TcpState::FinWait2));
    }
}

/// An acknowledgment the host holds back goes before the probe, from
/// SND.UNA: the peer reads no ACK field in the probe.
#[test]
fn a_delayed_acknowledgment_goes_before_the_probe() {
    let (mut p, una) = closed(Waits::Text);
    p.end.set(20, TcpSetting::AckDelayMs(40));
    let due = p.end.wake();
    p.sends_text(due - 1, una, &[5; 10]);
    p.hears_nothing(due - 1);
    assert_eq!(p.end.wake(), due, "text from the peer leaves the time");
    let sent: Vec<_> = p
        .hears(due)
        .iter()
        .map(|s| (s.seq, s.ack, s.text))
        .collect();
    let before = una.wrapping_sub(1);
    assert_eq!(sent, [(una, p.next, 0), (before, p.next, 0)]);
}

/// Text sent before the window closed is still outstanding: no probe goes
/// but its first octet again, by the retransmission timer (section 3.8.6.1,
/// "or retransmit").
#[test]
fn text_sent_before_the_window_closed_goes_by_the_retransmission_timer() {
    let (mut p, una) = Peer::open(Open::default());
    p.end.send(&[7; 100]);
    assert_eq!(p.hears_one(10).text, 100);
    p.tells(20, una, 0);
    p.hears_nothing(20);
    let mut sent = Vec::new();
    for _ in 0..3 {
        let now = p.end.wake();
        let s = p.hears_one(now);
        sent.push((now, s.seq.wrapping_sub(una), s.text));
    }
    assert_eq!(sent, [(1010, 0, 1), (3010, 0, 1), (7010, 0, 1)]);
}

/// One octet waits for a closed window: the empty probe goes and the octet
/// only when the window has a place. A FIN then waits for the next closed
/// window with a probe of its own.
#[test]
fn an_octet_and_then_the_fin_wait_with_a_probe_each() {
    let (mut p, una) = Peer::open(Open::default());
    p.tells(10, una, 0);
    p.end.send(&[6]);
    p.hears_nothing(10);
    let now = p.end.wake();
    assert!(p.hears_one(now).is_probe(una));
    p.tells(now, una, 1);
    let octet = p.hears_one(now);
    assert_eq!((octet.seq, octet.text, octet.is_fin()), (una, 1, false));
    let una = una.wrapping_add(1);
    p.tells(now + 1, una, 0);
    p.end.close(now + 1);
    p.hears_nothing(now + 1);
    let now = p.end.wake();
    assert!(p.hears_one(now).is_probe(una));
    p.tells(now, una, 1);
    let fin = p.hears_one(now);
    assert_eq!((fin.seq, fin.text, fin.is_fin()), (una, 0, true));
}

/// A FIN waits behind text that fills the window; the peer takes the text
/// and closes its window: the FIN is probed for from then on.
#[test]
fn a_fin_queued_before_the_window_closed_is_probed_for() {
    let (mut p, first) = Peer::open(Open::default());
    p.tells(10, first, 1024);
    p.end.send(&[7; 1024]);
    p.end.close(11);
    let sent = p.hears(11);
    assert_eq!(sent.iter().map(|s| s.text).sum::<usize>(), 1024);
    assert!(!sent.iter().any(Sent::is_fin), "no place for the FIN");
    let una = first.wrapping_add(1024);
    p.tells(20, una, 0);
    p.hears_nothing(20);
    assert_eq!(p.end.wake(), 1020);
    assert!(p.hears_one(1020).is_probe(una));
}

/// An acknowledgment that goes while text or the FIN waits leaves the
/// probe's time, and goes from SND.UNA, in the closed window (section 3.4),
/// before a probe and after one that was answered.
#[test]
fn acknowledgments_leave_the_probes_time_and_go_from_snd_una() {
    for waits in [Waits::Text, Waits::Fin] {
        let (mut p, una) = closed(waits);
        for due in [1020, 2020] {
            // Two whole segments ask for an ACK at once.
            for _ in 0..2 {
                p.sends_text(due - 500, una, &[9; MSS as usize]);
            }
            let sent = p.hears(due - 500);
            let ack = sent.last().expect("an ACK");
            assert_eq!((ack.seq, ack.ack, ack.text), (una, p.next, 0));
            assert_eq!(p.end.wake(), due);
            assert!(p.hears_one(due).is_probe(una));
            p.tells(due + 1, una, 0);
            p.hears_nothing(due + 1);
        }
    }
}
