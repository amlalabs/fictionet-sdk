//! What went before the window closed goes again by the retransmission timer.
//! A FIN or text sent again into a closed window is counted toward R1 and R2
//! (section 3.8.3) and the user timeout (section 3.9.1) like any other
//! retransmission, whatever probes went or were answered before: a peer that
//! answers once and then falls silent does not hold the connection open
//! forever (section 3.8.6.1 asks only that it stay open while the peer keeps
//! answering).

use fictionet_interface_streams::tcp::{TcpReport, TcpSetting};

use crate::peer::{DAY, Open, Peer, Waits, closed};

/// What starts at `at` is outstanding, the peer's window is closed and the
/// peer says nothing more. The times at which it goes again and the time the
/// connection was gone.
fn silent(p: &mut Peer, at: u32) -> (Vec<u64>, u64) {
    let mut again = Vec::new();
    while again.len() < 100 {
        let now = p.end.wake();
        assert!(now < DAY, "something is outstanding: next call at {now}");
        let sent = p.hears(now);
        if p.end.state().is_none() {
            return (again, now);
        }
        if sent.iter().any(|s| s.seq == at && s.end() != at) {
            again.push(now);
        }
    }
    panic!("never closed: sent again at {again:?}");
}

fn set_user_timeout(p: &mut Peer, now: u64, ms: Option<u64>) {
    if let Some(ms) = ms {
        p.end.set(now, TcpSetting::UserTimeoutMs(ms));
    }
}

/// The probe of the closed window went and was answered; the window opened
/// for the FIN, which went; the peer closed its window again without taking
/// it. The host, the FIN's place, and when it went into the closed window
/// again if it did.
fn after_an_answered_probe(user_timeout: Option<u64>) -> (Peer, u32, Option<u64>) {
    let (mut p, una) = closed(Waits::Fin);
    set_user_timeout(&mut p, 20, user_timeout);
    p.hears_nothing(20);
    let probe = p.end.wake();
    assert!(p.hears_one(probe).is_probe(una));
    p.tells(probe + 1, una, 0);
    p.tells(probe + 2, una, 1);
    assert!(p.hears_one(probe + 2).is_fin());
    p.tells(probe + 3, una, 0);
    p.hears_nothing(probe + 3);
    (p, una, None)
}

/// Text and the FIN went before the window closed; the peer took the first
/// octet of the text sent again, then the rest, each time with its window
/// closed, but not the FIN.
fn after_an_answered_resend(user_timeout: Option<u64>) -> (Peer, u32, Option<u64>) {
    let (mut p, una) = Peer::open(Open::default());
    p.end.send(&[7; 100]);
    p.end.close(1);
    set_user_timeout(&mut p, 1, user_timeout);
    assert!(p.hears(10).iter().any(|s| s.is_fin()), "text and FIN go");
    p.tells(20, una, 0);
    p.hears_nothing(20);
    let again = p.end.wake();
    assert_eq!(p.hears_one(again).text, 1, "the first octet again");
    p.tells(again + 1, una.wrapping_add(1), 0);
    let fin = una.wrapping_add(100);
    p.tells(again + 2, fin, 0);
    let sent = p.hears_one(again + 2);
    assert_eq!((sent.seq, sent.is_fin()), (fin, true), "the FIN again");
    (p, fin, Some(again + 2))
}

/// The probe of the closed window went; the ACK that answered it opened the
/// window for the FIN, which went, and went twice more into the open window;
/// then an ACK at SND.UNA closed the window without taking the FIN, and the
/// user timeout was set.
fn closed_again_after_the_window_opened(user_timeout: Option<u64>) -> (Peer, u32, Option<u64>) {
    let (mut p, una) = closed(Waits::Fin);
    let probe = p.end.wake();
    assert!(p.hears_one(probe).is_probe(una));
    p.tells(probe + 1, una, 1);
    assert!(p.hears_one(probe + 1).is_fin());
    for _ in 0..2 {
        let now = p.end.wake();
        assert!(p.hears_one(now).is_fin());
    }
    let at = p.end.wake() - 1;
    p.tells(at, una, 0);
    p.hears_nothing(at);
    set_user_timeout(&mut p, at, user_timeout);
    (p, una, None)
}

/// A probe was answered and the window opened; the text went; the peer took
/// the first segment and closed its window again.
fn closed_again_on_text(user_timeout: Option<u64>) -> (Peer, u32, Option<u64>) {
    let (mut p, una) = closed(Waits::Text);
    set_user_timeout(&mut p, 20, user_timeout);
    p.hears_nothing(20);
    let probe = p.end.wake();
    assert!(p.hears_one(probe).is_probe(una));
    p.tells(probe, una, 0);
    p.tells(probe, una, 32_768);
    let sent = p.hears(probe);
    assert!(sent.len() >= 2);
    p.tells(probe, sent[0].end(), 0);
    p.hears_nothing(probe);
    (p, sent[0].end(), None)
}

#[test]
fn a_silent_peer_ends_the_connection() {
    for make in [
        after_an_answered_probe,
        after_an_answered_resend,
        closed_again_after_the_window_opened,
        closed_again_on_text,
    ] {
        let (mut p, at, _) = make(None);
        let (_, ended) = silent(&mut p, at);
        let told = p.end.reports(ended);
        assert!(told.contains(&TcpReport::ExcessiveRetransmission));
    }
}

/// The user timeout runs from the first segment that went into the closed
/// window without an answer; the answer to a probe before the window opened
/// does not stop it.
#[test]
fn the_user_timeout_ends_a_silent_closed_window() {
    for (make, ms) in [
        (after_an_answered_probe as fn(_) -> _, 5000),
        (after_an_answered_resend, 5000),
        (closed_again_after_the_window_opened, 300),
        (closed_again_after_the_window_opened, 5000),
        (closed_again_on_text, 5000),
    ] {
        let (mut p, at, first) = make(Some(ms));
        let (again, ended) = silent(&mut p, at);
        let first = first.unwrap_or(again[0]);
        assert_eq!(ended, first + ms, "sent again at {again:?}");
    }
}

/// The largest window there is, 65535 * 2^14 octets (RFC 7323 section 2.3).
const LARGEST: usize = 65535 << 14;

/// The largest window is full with more text queued, then the peer closes it
/// without acknowledging anything and stays silent: no timeout, and no close,
/// sends a sequence number that had not gone before.
#[test]
fn timeouts_in_a_closed_largest_window_send_nothing_new() {
    let mss = 65495;
    let open = Open {
        bytes: LARGEST + 16,
        mss,
        scale: Some(14),
        ..Open::default()
    };
    let (mut p, mut una) = Peer::open(open);
    p.tells(1, una, u16::MAX);
    // Slow start until one window goes at once.
    let text = vec![6; LARGEST + 16];
    p.end.send(&text);
    let mut now = 1;
    let end = loop {
        now += 1;
        let from = una;
        let mut end = una;
        let mut sent = Vec::new();
        while let Some(s) = p.end.sends_next(now) {
            end = s.end();
            sent.push(end);
        }
        let went = end.wrapping_sub(from) as usize;
        assert!(went > 0 && went <= LARGEST);
        if went > LARGEST - 65535 {
            break end;
        }
        for ack in sent {
            p.tells(now, ack, u16::MAX);
        }
        una = end;
        p.end.send(&text[..went]);
    };
    p.tells(now, una, 0);
    let mut again = 0;
    for round in 0..12 {
        if round == 6 {
            p.end.close(now);
        }
        for s in p.hears(now) {
            assert!(end.wrapping_sub(s.end()) as usize <= LARGEST, "{round}");
            again += 1;
        }
        if p.end.state().is_none() {
            break;
        }
        now = now.max(p.end.wake());
    }
    assert!(again > 2, "the timer sends again: {again}");
}
