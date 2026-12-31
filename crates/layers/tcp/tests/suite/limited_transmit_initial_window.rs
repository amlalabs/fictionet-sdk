//! RFC 3042 section 2: the first two duplicate ACKs each let one new
//! segment go, "two segments beyond the congestion window". In the initial
//! window the bound is also a count of segments (RFC 5681 section 3.1), so
//! small segments stop at the count while cwnd has octets left. The two
//! segments go past that bound as past the octets: without them a lost
//! first segment draws too few duplicate ACKs to be resent before the
//! timer.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use crate::common::{
    A_TO_B, B_TO_A, F_ACK, Host, Opts, drain, pair, pure_ack, row_send, seq_of, settle, text_len,
};
use fictionet_layer_tcp::{Syns, wire};

/// The start and length of each segment with text in `segments`.
fn texts(segments: &[Vec<u8>]) -> Vec<(u32, usize)> {
    segments
        .iter()
        .filter(|s| text_len(s) > 0)
        .map(|s| (seq_of(s), text_len(s)))
        .collect()
}

/// Seven writes of 100 octets: the initial window's three segments go, and
/// the first is lost. B gets the other two, and answers each.
fn first_lost(o: Opts) -> (Host, Host, u64, Vec<Vec<u8>>) {
    let (mut a, mut b) = pair(o, 4242);
    let u = a.rows[0].incarnation.send.una;
    // The window as B's ACKs give it, scaled, so that they change nothing.
    let r = b.rows[0].incarnation;
    let window = (r.recv.edge - r.recv.next) >> r.agreed.receive_shift;
    let _ = a.take(
        &B_TO_A,
        &pure_ack(&B_TO_A, &b, u, window as u16, F_ACK),
        Syns::Taken,
        0,
        5,
        0,
    );
    let mut sent = Vec::new();
    for _ in 0..7 {
        row_send(&mut a, 0, &[2; 100]).unwrap();
        sent.extend(drain(&mut a, 10));
    }
    assert_eq!(
        texts(&sent),
        [(wire(u), 100), (wire(u + 100), 100), (wire(u + 200), 100)],
        "an initial window of three segments"
    );
    let mut acks = Vec::new();
    for s in &sent[1..] {
        let _ = b.take(&A_TO_B, s, Syns::Taken, 0, 20, 0);
        acks.extend(drain(&mut b, 20));
    }
    (a, b, u, acks)
}

#[test]
fn each_of_the_first_two_duplicate_acks_sends_a_segment_past_the_count() {
    for sack in [true, false] {
        for cubic_a in [false, true] {
            let o = Opts {
                sack,
                cubic_a,
                ..Opts::PLAIN
            };
            let (mut a, _, u, acks) = first_lost(o);
            assert_eq!(acks.len(), 2);
            let cwnd = a.rows[0].incarnation.congestion.cwnd;
            let _ = a.take(&B_TO_A, &acks[0], Syns::Taken, 0, 30, 0);
            assert_eq!(
                texts(&drain(&mut a, 30)),
                [(wire(u + 300), 400)],
                "{o:?}: one segment, of all that waits"
            );
            row_send(&mut a, 0, &[3; 100]).unwrap();
            assert_eq!(texts(&drain(&mut a, 30)), [], "{o:?}: no more than one");
            let _ = a.take(&B_TO_A, &acks[1], Syns::Taken, 0, 30, 0);
            assert_eq!(texts(&drain(&mut a, 30)), [(wire(u + 700), 100)], "{o:?}");
            row_send(&mut a, 0, &[3; 100]).unwrap();
            assert_eq!(texts(&drain(&mut a, 30)), [], "{o:?}: no third");
            let c = a.rows[0].incarnation;
            assert_eq!(c.congestion.cwnd, cwnd, "{o:?}: cwnd stays");
            assert_eq!(
                c.send_cold.limited_sent, 500,
                "{o:?}: left out of FlightSize"
            );
        }
    }
}

/// With SACK, a duplicate ACK that reports nothing new sends nothing (RFC
/// 3042 section 2, the note).
#[test]
fn a_duplicate_ack_that_reports_nothing_new_sends_nothing() {
    let (mut a, _, u, acks) = first_lost(Opts::PLAIN);
    let _ = a.take(&B_TO_A, &acks[0], Syns::Taken, 0, 30, 0);
    assert_eq!(texts(&drain(&mut a, 30)), [(wire(u + 300), 400)]);
    row_send(&mut a, 0, &[3; 100]).unwrap();
    let _ = a.take(&B_TO_A, &acks[0], Syns::Taken, 0, 30, 0);
    assert_eq!(texts(&drain(&mut a, 30)), []);
}

/// No loss: the count holds until the first ACK of data, as before.
#[test]
fn the_count_holds_without_duplicate_acks() {
    let (mut a, mut b) = pair(Opts::PLAIN, 4242);
    let u = a.rows[0].incarnation.send.una;
    let mut sent = Vec::new();
    for _ in 0..7 {
        row_send(&mut a, 0, &[2; 100]).unwrap();
        sent.extend(drain(&mut a, 10));
    }
    assert_eq!(texts(&sent).len(), 3);
    for s in &sent {
        let _ = b.take(&A_TO_B, s, Syns::Taken, 0, 20, 0);
    }
    settle(&mut a, &mut b, 20);
    assert_eq!(a.rows[0].incarnation.send.una, u + 700);
}
