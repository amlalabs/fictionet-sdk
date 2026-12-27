//! The FIN takes a sequence number (RFC 9293 section 3.4), and "the range
//! of new sequence numbers that may be emitted by a TCP implementation lies
//! between SND.NXT and SND.UNA + SND.WND - 1" (section 4, "send window").
//! So the FIN goes only where the peer's window has a place for it. Into a
//! window of zero it goes alone at SND.UNA, as the probe, once the window
//! has been zero for the retransmission timeout (section 3.8.6.1).
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use crate::common;

use common::*;
use fictionet_layer_tcp::{FAR, Syns, wire};

/// Buffers small enough for a window without a scale.
const SMALL: Opts = Opts {
    bytes: 32_768,
    ..Opts::PLAIN
};

/// What the peer tells A: everything up to `ack` arrived, `window` is free.
fn tell(a: &mut Host, b: &Host, ack: u64, window: u16, now: u64) {
    assert_eq!(a.rows[0].incarnation.agreed.send_shift, 0);
    let seg = pure_ack(&B_TO_A, b, ack, window, F_ACK);
    let _ = a.take(&B_TO_A, &seg, Syns::Taken, now);
}

/// What A sends at `now`: sequence number, octets, whether with a FIN.
fn sends(a: &mut Host, now: u64) -> Vec<(u32, usize, bool)> {
    drain(a, now)
        .iter()
        .map(|s| (seq_of(s), text_len(s), flags_of(s) & F_FIN != 0))
        .collect()
}

/// Two hosts, and A told that the peer's window is `window`.
fn offered(window: u16, seed: u32) -> (Host, Host, u64) {
    let (mut a, b) = pair(SMALL, seed);
    let una = a.rows[0].incarnation.send.una;
    tell(&mut a, &b, una, window, 10);
    assert_eq!(sends(&mut a, 10), []);
    (a, b, una)
}

#[test]
fn the_last_text_fills_the_window_and_the_fin_waits() {
    let (mut a, b, una) = offered(1024, 5731);
    assert_eq!(row_send(&mut a, 0, &[7; 1024]).unwrap(), 1024);
    a.rows[0].close().unwrap();
    assert_eq!(sends(&mut a, 11), [(wire(una), 1024, false)]);
    // The next window has a place: the FIN goes at once.
    tell(&mut a, &b, una + 1024, 1024, 12);
    assert_eq!(sends(&mut a, 12), [(wire(una + 1024), 0, true)]);
    tell(&mut a, &b, una + 1025, 1024, 13);
    assert_eq!(
        a.rows[0].incarnation.state,
        fictionet_layer_tcp::State::FinWait2
    );
}

#[test]
fn one_place_after_the_text_takes_the_fin() {
    let (mut a, _b, una) = offered(1025, 5732);
    assert_eq!(row_send(&mut a, 0, &[7; 1024]).unwrap(), 1024);
    a.rows[0].close().unwrap();
    assert_eq!(sends(&mut a, 11), [(wire(una), 1024, true)]);
}

#[test]
fn a_fin_alone_waits_while_the_text_before_it_fills_the_window() {
    let (mut a, b, una) = offered(1024, 5733);
    assert_eq!(row_send(&mut a, 0, &[7; 1024]).unwrap(), 1024);
    assert_eq!(sends(&mut a, 11), [(wire(una), 1024, false)]);
    a.rows[0].close().unwrap();
    assert_eq!(sends(&mut a, 12), []);
    // The text is lost: it goes again at the timeout, again without the FIN.
    let due = a.rows[0].incarnation.timers.wake;
    assert_ne!(due, FAR, "the close is never without a timer");
    let again = sends(&mut a, due);
    assert!(!again.is_empty());
    assert!(again.iter().all(|(_, _, fin)| !fin), "{again:?}");
    tell(&mut a, &b, una + 1024, 1, due + 1);
    assert_eq!(sends(&mut a, due + 1), [(wire(una + 1024), 0, true)]);
}

#[test]
fn a_zero_window_gets_the_fin_as_its_probe_after_the_timeout() {
    let (mut a, b, una) = offered(1024, 5734);
    assert_eq!(row_send(&mut a, 0, &[7; 1024]).unwrap(), 1024);
    a.rows[0].close().unwrap();
    assert_eq!(sends(&mut a, 11), [(wire(una), 1024, false)]);
    tell(&mut a, &b, una + 1024, 0, 20);
    assert_eq!(sends(&mut a, 20), [], "no probe yet");
    let rto = a.rows[0].rto_ms();
    let due = a.rows[0].incarnation.timers.wake;
    assert_eq!(due, 20 + rto, "the timer of the first probe");
    assert_eq!(sends(&mut a, due - 1), []);
    let mut now = due;
    let mut last = rto;
    // The peer answers each probe and keeps its window closed: the probes
    // go on, each after a longer wait, and the connection stays.
    for _ in 0..12 {
        assert_eq!(sends(&mut a, now), [(wire(una + 1024), 0, true)]);
        tell(&mut a, &b, una + 1024, 0, now + 1);
        assert_eq!(sends(&mut a, now + 1), []);
        let next = a.rows[0].incarnation.timers.wake;
        assert_ne!(next, FAR);
        assert!(next - now >= last, "{} after {last}", next - now);
        last = next - now;
        now = next;
    }
}

#[test]
fn a_window_that_opens_before_the_probe_gets_the_fin_at_once() {
    let (mut a, b, una) = offered(0, 5735);
    a.rows[0].close().unwrap();
    assert_eq!(sends(&mut a, 11), []);
    assert_ne!(a.rows[0].incarnation.timers.wake, FAR);
    tell(&mut a, &b, una, 1, 300);
    assert_eq!(sends(&mut a, 300), [(wire(una), 0, true)]);
}

/// An acknowledgment sent while the FIN waits leaves the probe's timer.
#[test]
fn an_acknowledgment_alone_keeps_the_probe_timer() {
    let (mut a, mut b, una) = offered(0, 5736);
    a.rows[0].close().unwrap();
    assert_eq!(sends(&mut a, 11), []);
    let due = a.rows[0].incarnation.timers.wake;
    assert_ne!(due, FAR);
    assert_eq!(row_send(&mut b, 0, &[9; 10]).unwrap(), 10);
    let text = drain(&mut b, 12);
    let mut seg = text[0].clone();
    seg[14..16].copy_from_slice(&0u16.to_be_bytes());
    fix(&B_TO_A, &mut seg);
    let _ = a.take(&B_TO_A, &seg, Syns::Taken, 12);
    a.rows[0].incarnation.ack_owed = true;
    a.rows[0].owes = true;
    let acks = sends(&mut a, 13);
    assert!(acks.iter().all(|(_, n, fin)| *n == 0 && !fin), "{acks:?}");
    assert_eq!(a.rows[0].incarnation.timers.persist, due);
    assert_eq!(sends(&mut a, due), [(wire(una), 0, true)]);
}

/// The text and the FIN went in an open window, the peer then took the
/// window back to the end of the text: the fast retransmit carries no FIN.
#[test]
fn a_fast_retransmit_leaves_the_fin_out_of_a_window_taken_back() {
    let mut o = SMALL;
    o.sack = false;
    let (mut a, b) = pair(o, 5737);
    // RFC 6582 section 3.2 step 2: one segment acknowledged first.
    assert_eq!(row_send(&mut a, 0, &[1; 100]).unwrap(), 100);
    assert_eq!(sends(&mut a, 5).len(), 1);
    let una = a.rows[0].incarnation.send.max;
    tell(&mut a, &b, una, 1000, 6);
    assert_eq!(row_send(&mut a, 0, &[7; 100]).unwrap(), 100);
    a.rows[0].close().unwrap();
    assert_eq!(sends(&mut a, 7), [(wire(una), 100, true)]);
    let mut again = Vec::new();
    for now in 8..12 {
        tell(&mut a, &b, una, 100, now);
        again.extend(sends(&mut a, now));
    }
    let due = a.rows[0].incarnation.timers.wake;
    again.extend(sends(&mut a, due));
    assert!(again.contains(&(wire(una), 100, false)), "{again:?}");
    assert!(again.iter().all(|(_, _, fin)| !fin), "{again:?}");
}

/// CLOSE in SYN-RECEIVED: the SYN and the FIN take two places.
#[test]
fn a_fin_in_syn_received_waits_for_a_window_of_two() {
    for (window, goes) in [(0u16, false), (1, false), (2, true)] {
        let mut a = made(4096, 5738);
        let mut b = made(4096, 5739);
        b.listen(0, 80, fictionet_layer_tcp::Bound::Any).unwrap();
        a.connect(
            0,
            fictionet_layer_tcp::Ends {
                network: A_TO_B,
                local_port: 10000,
                remote_port: 80,
            },
            1,
        )
        .unwrap();
        let mut syn = drain(&mut a, 1).remove(0);
        syn[14..16].copy_from_slice(&window.to_be_bytes());
        fix(&A_TO_B, &mut syn);
        let _ = b.take(&A_TO_B, &syn, Syns::Taken, 1);
        assert_eq!(drain(&mut b, 1).len(), 1, "the SYN,ACK");
        b.rows[0].close().unwrap();
        let out = sends(&mut b, 2);
        assert_eq!(
            out.iter().any(|(_, _, fin)| *fin),
            goes,
            "window {window}: {out:?}"
        );
        assert_ne!(b.rows[0].incarnation.timers.wake, FAR);
    }
}
