//! What takes no sequence number goes at SND.UNA while the peer's window is
//! closed: RFC 9293 section 3.4 accepts a segment of length 0 in a window of
//! 0 only at "SEG.SEQ = RCV.NXT".
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use crate::common;

use common::*;
use fictionet_layer_tcp::{FAR, Syns, wire};
use fictionet_proto_tcp::segment::{self, Outgoing, Summary};

/// B's ACK to A of `ack` with `window`.
fn b_ack(a: &mut Host, seq: u64, ack: u64, window: u16, now: u64) {
    b_text(a, seq, ack, window, &[], now);
}

/// `b_ack` with `text` from `seq` on.
fn b_text(a: &mut Host, seq: u64, ack: u64, window: u16, text: &[u8], now: u64) {
    let r = a.rows[0].incarnation;
    let mut options = Summary::absent();
    options.sack_len = 0;
    let out = Outgoing {
        source_port: r.ends.remote_port,
        destination_port: r.ends.local_port,
        sequence: wire(seq),
        acknowledgment: wire(ack),
        flags: F_ACK,
        window,
        urgent: 0,
        options,
    };
    let n = segment::header_len(&B_TO_A, &out, 0, text.len()).expect("header");
    let mut buf = vec![0u8; n + text.len()];
    buf[n..].copy_from_slice(text);
    assert!(segment::write(&B_TO_A, &out, &[], n, &mut buf));
    let _ = a.take(&B_TO_A, &buf, Syns::Taken, now);
}

/// With B's window closed only SEG.SEQ = SND.UNA is in it (RFC 9293 section
/// 3.4), and B kept no octet of the probe. Linux takes no ACK field from a
/// segment past its window, so an ACK from SND.UNA + 1 leaves B resending
/// text A already has.
#[test]
fn an_ack_after_a_refused_probe_is_in_the_closed_window() {
    let (mut a, b) = pair(Opts::PLAIN, 616);
    let bseq = b.rows[0].incarnation.send.next;
    drop(b);
    let una = a.rows[0].incarnation.send.una;
    assert_eq!(row_send(&mut a, 0, &[7; 100]).unwrap(), 100);
    assert_eq!(drain(&mut a, 10).len(), 1);
    let una = una + 100;
    b_ack(&mut a, bseq, una, 0, 20);
    assert_eq!(row_send(&mut a, 0, &[7; 100]).unwrap(), 100);
    assert_eq!(drain(&mut a, 20).len(), 0, "the window is closed");
    let due = a.rows[0].incarnation.timers.persist;
    assert_ne!(due, FAR);
    assert_eq!(text_len(&drain(&mut a, due)[0]), 1, "the probe");
    b_ack(&mut a, bseq, una, 0, due + 1);
    // B's own text, and A's ACK of it.
    let text = [9; 1000];
    b_text(&mut a, bseq, una, 0, &text, due + 2);
    b_text(&mut a, bseq + 1000, una, 0, &text, due + 2);
    let out = drain(&mut a, due + 300);
    let ack = out.last().expect("an ACK");
    assert_eq!(text_len(ack), 0);
    assert_eq!(seq_of(ack), wire(una), "past B's window");
}

/// A with 100 octets out, or a FIN when `fin`, and the window then closed at
/// SND.UNA; the time and B's position.
fn closed_with_text_out(fin: bool) -> (Host, u64, u64) {
    let (mut a, b) = pair(Opts::PLAIN, 616);
    let bseq = b.rows[0].incarnation.send.next;
    drop(b);
    let una = a.rows[0].incarnation.send.una;
    if fin {
        a.rows[0].close().unwrap();
    } else {
        assert_eq!(row_send(&mut a, 0, &[7; 100]).unwrap(), 100);
    }
    assert_eq!(drain(&mut a, 10).len(), 1);
    b_ack(&mut a, bseq, una, 0, 11);
    (a, bseq, una)
}

#[test]
fn an_ack_past_text_or_a_fin_is_in_the_closed_window() {
    for fin in [false, true] {
        let (mut a, bseq, una) = closed_with_text_out(fin);
        b_text(&mut a, bseq, una, 0, &[9; 5], 12);
        let out = drain(&mut a, 212);
        assert_eq!(out.len(), 1, "fin {fin}");
        assert_eq!((text_len(&out[0]), seq_of(&out[0])), (0, wire(una)));
    }
}

/// With the window open, SEG.SEQ is SND.NXT again.
#[test]
fn an_ack_into_an_open_window_is_at_snd_nxt() {
    let (mut a, bseq, una) = closed_with_text_out(false);
    b_text(&mut a, bseq, una, 200, &[9; 5], 12);
    let out = drain(&mut a, 212);
    let ack = out.last().expect("an ACK");
    assert_eq!((text_len(ack), seq_of(ack)), (0, wire(una + 100)));
}

#[test]
fn an_abort_resets_inside_the_closed_window() {
    let (mut a, _, una) = closed_with_text_out(false);
    a.rows[0].abort().unwrap();
    let out = drain(&mut a, 12);
    assert_eq!(out.len(), 1);
    assert_ne!(flags_of(&out[0]) & F_RST, 0);
    assert_eq!(seq_of(&out[0]), wire(una));
}

/// Such an ACK is below SND.NXT and is no keep-alive (RFC 9293 section
/// 3.8.4: SEG.SEQ = SND.NXT-1, with nothing outstanding), so it counts as no
/// unanswered one.
#[test]
fn an_ack_into_a_closed_window_is_no_keep_alive() {
    let (mut a, bseq, una) = closed_with_text_out(false);
    a.rows[0].set_keep_alive(7_200_000);
    b_text(&mut a, bseq, una, 0, &[9; 5], 12);
    let out = drain(&mut a, 212);
    assert_eq!((text_len(&out[0]), seq_of(&out[0])), (0, wire(una)));
    let row = a.rows[0].incarnation;
    assert_eq!((row.probes_unanswered, row.last_keep_alive), (0, FAR));
}
