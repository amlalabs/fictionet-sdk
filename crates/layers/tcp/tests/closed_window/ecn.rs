//! ECN and the probes of a closed window.

use fictionet_interface_streams::tcp::TcpSetting;
use fictionet_proto_tcp::tcp::flags::{ACK, CWR, ECE};

use crate::end::Sent;
use crate::peer::{MSS, Open, Peer, Says, Waits, closed_on};

const ECN: Open = Open {
    bytes: 32_768,
    timestamps: false,
    ecn: true,
    mss: MSS,
    scale: None,
    window: 32_768,
};

/// The ECN field of a datagram that says its transport knows ECN.
const ECT_0: u8 = 2;

fn text_of(sent: &[Sent]) -> usize {
    sent.iter().map(|s| s.text).sum()
}

fn has_cwr(sent: &[Sent]) -> bool {
    sent.iter().any(|s| s.flags & CWR != 0)
}

/// A probe that times out is no loss: the congestion window is not cut and
/// no CWR goes. So an ECN-Echo for the text after it is the first since the
/// last reduction: the congestion window is cut and the next new text
/// carries CWR (RFC 3168 section 6.1.2), as after Linux's `tcp_probe_timer`.
#[test]
fn an_ecn_echo_after_unanswered_probes_is_answered() {
    let (mut p, una) = closed_on(ECN, Waits::Text);
    let (at, _) = p.times(una, 2, false);
    let now = at[1] + 5;
    p.tells(now, una, 32_768);
    let sent = p.hears(now);
    assert!(sent.len() > 1, "no cut for a probe");
    assert!(!has_cwr(&sent), "no CWR for a probe");
    p.echoes(now + 5, una, 32_768);
    assert_eq!(text_of(&p.hears(now + 5)), 0, "the cut window is full");
    let end = sent[sent.len() - 1].end();
    p.tells(now + 10, end, 32_768);
    let next = p.hears(now + 10);
    assert!(next[0].text > 0 && next[0].flags & CWR != 0, "{next:?}");
    assert!(text_of(&next) < text_of(&sent), "the window was cut");
}

/// "the TCP data sender MUST NOT set either an ECT codepoint or the CWR bit
/// on window probe packets" (RFC 3168 section 6.1.6). The window that counts
/// is the one the host may use: old text of the peer acknowledges everything
/// without a window update (RFC 9293 section 3.10.7.4). The CWR its ECN-Echo
/// asks for goes on the first new text, once the window opens.
#[test]
fn a_probe_carries_neither_ect_nor_cwr() {
    let window = 3 * MSS;
    let (mut p, first) = Peer::open(Open { window, ..ECN });
    p.tells(2, first, window);
    p.end.send(&[b'd'; 3 * MSS as usize]);
    let sent = p.hears(3);
    assert_eq!(text_of(&sent), usize::from(window));
    assert!(sent.iter().all(|s| s.tos & 3 == ECT_0));
    let una = sent[sent.len() - 1].end();
    let later = Says {
        ahead: 100,
        flags: ACK,
        ack: first,
        window,
        text: &[b'p'; 10],
    };
    p.says(4, later);
    assert_eq!(text_of(&p.hears(4)), 0);
    let older = Says {
        ahead: 0,
        flags: ACK | ECE,
        ack: una,
        window: 0,
        text: &[b'o'; 10],
    };
    p.says(5, older);
    assert_eq!(text_of(&p.hears(5)), 0);
    p.end.send(b"more");
    p.hears_nothing(6);
    let due = p.end.wake();
    let probe = p.hears_one(due);
    assert!(probe.is_probe(una), "{probe:?}");
    assert_eq!(probe.tos & 3, 0);
    let opens = Says {
        ack: una,
        text: &[],
        ..later
    };
    p.says(due + 1, opens);
    let text = p.hears_one(due + 1);
    assert_eq!((text.seq, text.text, text.tos & 3), (una, 4, ECT_0));
    assert_ne!(text.flags & CWR, 0);
}

/// With the congestion window at one segment an ECN-Echo holds new text for
/// an RTO (RFC 3168 section 6.1.2). A probe the layer below put off is no new
/// text: it goes under the hold, and the next waits a whole RTO from it.
#[test]
fn a_probe_put_off_goes_under_the_ecn_hold() {
    for closed in [true, false] {
        let (mut p, mut una) = Peer::open(ECN);
        let window = 8 * MSS;
        for (now, taken) in [(10, 1), (20, 0), (26, 2)] {
            p.end.send(&[7]);
            assert_eq!(p.hears_one(now).text, 1);
            una = una.wrapping_add(taken);
            p.echoes(now + 2, una, window);
            p.hears_nothing(now + 2);
        }
        p.tells(40, una, 0);
        p.end.send(&[9; 100]);
        p.hears_nothing(40);
        let due = p.end.wake();
        p.end.puts_off(due);
        p.end.unblocks();
        let held = due + 100;
        p.echoes(held, una, if closed { 0 } else { window });
        let sent = p.hears(held + 1);
        if closed {
            assert!(sent.len() == 1 && sent[0].is_probe(una), "{sent:?}");
            let next = (vec![held + 1 + 1000], None);
            assert_eq!(p.times(una, 1, false), next);
        } else {
            assert_eq!(text_of(&sent), 0, "the hold");
        }
    }
}

/// The congestion window is one segment and text went since it was last cut,
/// so the next ECN-Echo holds new text for an RTO. What is sent next waits
/// for a probe of the window that closed at 50,002.
fn one_segment_and_uncut_text() -> (Peer, u32) {
    let (mut p, mut una) = Peer::open(ECN);
    p.end.set(1, TcpSetting::Nagle(false));
    let mut sends_one = |p: &mut Peer, now| {
        p.end.send(&[7]);
        assert_eq!(p.hears_one(now).text, 1);
        una = una.wrapping_add(1);
        una
    };
    for round in 0..8 {
        let now = 10 + 5000 * round;
        let end = sends_one(&mut p, now);
        p.echoes(now + 2, end, 8 * MSS);
        p.hears_nothing(now + 4000);
    }
    let end = sends_one(&mut p, 45_000);
    p.tells(45_002, end, 8 * MSS);
    let cut = sends_one(&mut p, 50_000);
    sends_one(&mut p, 50_000);
    p.echoes(50_001, cut, 8 * MSS);
    sends_one(&mut p, 50_001);
    let end = sends_one(&mut p, 50_001);
    p.tells(50_002, end, 0);
    (p, end)
}

/// The peer's ECN-Echo answers a probe that the layer below put off, and the
/// count to R2 starts again (RFC 9293 section 3.8.6.1). Before the first
/// timeout it also starts a hold (RFC 3168 section 6.1.2), which moves the
/// timer to one RTO after it. Each later timeout comes one RTO, doubled, after
/// the one before, up to the end by R2.
#[test]
fn an_ecn_echo_starts_the_count_of_a_probe_put_off_again() {
    for (timeouts, old, later) in [
        (0, 0, &[52_102, 54_102, 58_102, 66_102, 82_102][..]),
        (0, 1, &[52_102, 54_102, 58_102, 66_102, 82_102][..]),
        (4, 0, &[82_002, 114_002, 174_002, 234_002]),
        (4, 1, &[82_002, 114_002, 174_002, 234_002]),
    ] {
        let (mut p, una) = one_segment_and_uncut_text();
        p.end.send(&[9; 100]);
        p.hears_nothing(50_002);
        p.end.set(50_002, TcpSetting::R2Ms(20_000));
        let mut now = 0;
        for _ in 0..=timeouts {
            now = p.end.wake();
            p.end.puts_off(now);
        }
        p.echoes(now + 100, una.wrapping_sub(old), 0);
        p.end.puts_off(now + 100);
        let mut wakes = Vec::new();
        while p.end.state().is_some() {
            wakes.push(p.end.wake());
            p.end.has_no_route(wakes[wakes.len() - 1]);
        }
        assert_eq!(wakes, later, "{timeouts} timeouts, {old} old");
    }
}

/// The layer below never takes the text, and the peer sends an ECN-Echo every
/// 300 ms. Only the first one moves the retransmission timer, to one RTO
/// after it, since no text goes between them (RFC 3168 section 6.1.2). So the
/// timeouts, at 51,120 and then an RTO, doubled, after the one before, count
/// up to R2, which ends the connection (RFC 9293 section 3.8.3).
#[test]
fn ecn_echoes_for_ever_do_not_keep_text_put_off_alive() {
    let (mut p, una) = one_segment_and_uncut_text();
    p.tells(50_003, una, 8 * MSS);
    p.end.set(50_003, TcpSetting::R2Ms(20_000));
    p.end.send(&[9; 100]);
    assert!(p.end.has_no_route(50_010));
    let mut now = 50_010;
    while p.end.state().is_some() {
        now += 10;
        assert!(now < 400_000, "R2 is long over");
        if now % 300 == 20 {
            p.echoes(now, una, 8 * MSS);
        }
        p.end.has_no_route(now);
    }
    assert_eq!(now, 81_120);
}
