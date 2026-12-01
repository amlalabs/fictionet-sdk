//! Targeted runs for the arrival classes of the open `peerFin` `other_fin`
//! and `dataQuiet` `other_go` pieces that random runs reach rarely: a row
//! (ESTABLISHED, FIN-WAIT-1 with our FIN unacknowledged, FIN-WAIT-2) keeping
//! a FIN that came ahead of RCV.NXT, then text in order before it, ahead of
//! RCV.NXT, old, reaching it, past it, with and without URG; a second FIN
//! at, before or after the kept one; a FIN at the window's right edge; a
//! FIN into a zero receive window. Run with feature `trace` and
//! `FALSIFY_OUT` set (and `CLAUSE_TRACE_DIR` naming any directory): every
//! host's run is checked by `src/trace/falsify.rs` as it is dropped. Each
//! test asserts only that its run reached the class it is for.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

mod witness_common;

use fictionet_layer_tcp::{State, Syns, wire};
use fictionet_proto_tcp::segment::{self, Outgoing, Summary};
use witness_common::*;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
enum Start {
    Established,
    FinWait1,
    FinWait2,
}

const STARTS: [Start; 3] = [Start::Established, Start::FinWait1, Start::FinWait2];

/// A in `start` after B sent `pre` octets of text (taken by A, unread),
/// with A's segments to B delivered only through the handshake (and, for
/// FIN-WAIT-2, B's ACK of A's FIN). Answers A, B and B's next sequence
/// number.
fn setup(start: Start, bytes: usize, seed: u32, pre: usize) -> (Host, Host, u64) {
    let mut o = Opts::PLAIN;
    o.bytes = bytes;
    let (mut a, mut b) = pair(o, seed);
    if pre > 0 {
        b.rows[0].send(&vec![0x61; pre]).unwrap();
        settle(&mut a, &mut b, 2);
    }
    match start {
        Start::Established => {}
        Start::FinWait1 => {
            a.rows[0].close().unwrap();
            let _ = drain(&mut a, 3);
            assert_eq!(a.rows[0].incarnation.state, State::FinWait1);
        }
        Start::FinWait2 => {
            a.rows[0].close().unwrap();
            settle(&mut a, &mut b, 3);
            assert_eq!(a.rows[0].incarnation.state, State::FinWait2);
        }
    }
    let next = a.rows[0].incarnation.recv.next;
    (a, b, next)
}

/// B's segment to A at lifted `seq` with `text` octets, `flags` (ACK
/// always), urgent pointer `urgent`, acknowledging A's SND.UNA (so our FIN
/// stays unacknowledged in FIN-WAIT-1).
fn inject(a: &mut Host, seq: u64, text: usize, flags: u8, urgent: u16, now: u64) {
    let r = a.rows[0].incarnation;
    let out = Outgoing {
        source_port: r.ends.remote_port,
        destination_port: r.ends.local_port,
        sequence: wire(seq),
        acknowledgment: wire(r.send.una),
        flags: flags | F_ACK,
        window: u16::MAX,
        urgent,
        options: Summary::absent(),
    };
    let payload = vec![0x62u8; text];
    let n = segment::header_len(&B_TO_A, &out, 0, text).expect("header");
    let mut buf = vec![0u8; n + text];
    buf[n..].copy_from_slice(&payload);
    assert!(segment::write(&B_TO_A, &out, &[], n, &mut buf));
    let _ = a.take(&B_TO_A, &buf, Syns::Taken, now);
    let _ = drain(a, now);
}

/// A FIN held ahead of RCV.NXT, then each kind of follow-up.
#[test]
fn kept_fin_follow_ups() {
    let mut seed = 500;
    let mut kept_seen = 0;
    for start in STARTS {
        for case in 0..12 {
            for urg in [false, true] {
                seed += 1;
                let (mut a, _b, n) = setup(start, 65536, seed, 40);
                let u = if urg { F_URG } else { 0 };
                // The held run [n + 10, n + 20) and its FIN at n + 20.
                inject(&mut a, n + 10, 10, F_FIN, 0, 10);
                let kept = a.rows[0].incarnation.recv_cold.early_fin;
                assert_eq!(kept, n + 20, "{start:?}: the FIN is kept");
                kept_seen += 1;
                let (seq, text, fin) = match case {
                    0 => (n, 5, false),       // in order, before the run
                    1 => (n + 2, 6, false),   // ahead of RCV.NXT
                    2 => (n, 10, false),      // reaches the run, takes the FIN
                    3 => (n, 30, false),      // past the kept FIN
                    4 => (n - 20, 10, false), // old text
                    5 => (n - 5, 8, false),   // old text into new
                    6 => (n + 20, 0, true),   // the same FIN again
                    7 => (n + 25, 0, true),   // a FIN after the kept one
                    8 => (n + 15, 0, true),   // a FIN before the kept one
                    9 => (n, 10, true),       // text to the run with a FIN at the run
                    10 => (n, 20, true),      // text and FIN at the kept FIN
                    _ => (n + 3, 0, false),   // nothing but the ACK, ahead
                };
                let urgent = if urg { 3 } else { 0 };
                inject(
                    &mut a,
                    seq,
                    text,
                    u | if fin { F_FIN } else { 0 },
                    urgent,
                    11,
                );
            }
        }
    }
    assert!(kept_seen > 0);
}

/// Text filling the receive window exactly, with a FIN at the right edge
/// (outside the window), in each state.
#[test]
fn fin_at_the_right_edge() {
    let mut seed = 900;
    for start in STARTS {
        for urg in [false, true] {
            seed += 1;
            let (mut a, _b, n) = setup(start, 2048, seed, 0);
            let r = a.rows[0].incarnation;
            let room = (r.recv.edge - r.recv.next) as usize;
            assert!(room > 0);
            let u = if urg { F_URG } else { 0 };
            inject(&mut a, n, room, F_FIN | u, if urg { 2 } else { 0 }, 10);
            assert!(
                !a.rows[0].incarnation.recv.fin,
                "{start:?}: a FIN at the edge is not taken"
            );
        }
    }
}

/// A FIN (with and without text, URG) into a zero receive window.
#[test]
fn fin_into_a_zero_window() {
    let mut seed = 1300;
    for start in STARTS {
        for (text, urg) in [(0, false), (0, true), (5, false)] {
            seed += 1;
            let (mut a, mut b, _) = setup(Start::Established, 2048, seed, 0);
            // Fill A's receive buffer: B's text, unread.
            let r = a.rows[0].incarnation;
            let room = (r.recv.edge - r.recv.next) as usize;
            b.rows[0].send(&vec![0x63; room]).unwrap();
            settle(&mut a, &mut b, 4);
            match start {
                Start::Established => {}
                Start::FinWait1 => {
                    a.rows[0].close().unwrap();
                    let _ = drain(&mut a, 5);
                }
                Start::FinWait2 => {
                    a.rows[0].close().unwrap();
                    settle(&mut a, &mut b, 5);
                }
            }
            let r = a.rows[0].incarnation;
            assert_eq!(
                r.state,
                match start {
                    Start::Established => State::Established,
                    Start::FinWait1 => State::FinWait1,
                    Start::FinWait2 => State::FinWait2,
                }
            );
            assert_eq!(r.recv.edge, r.recv.next, "{start:?}: zero window");
            let n = r.recv.next;
            let u = if urg { F_URG } else { 0 };
            inject(&mut a, n, text, F_FIN | u, if urg { 1 } else { 0 }, 10);
        }
    }
}
