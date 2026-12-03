//! Witness (not for merge): a zero-window probe sent at `now = FAR`.
//! A sends 300 octets; B acknowledges none and closes its window; A's
//! retransmission timer, armed below `FAR`, is reached at `now = FAR` and
//! the oldest octets go again as a zero-window probe. `sent_zwp` starts the
//! probe clock at `now`, which is `FAR`: the native clock reads "off", while
//! the specification's `rtoProbeSince` records the probe at `2^64 - 1`.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

mod witness_common;

use fictionet_layer_tcp::{FAR, Syns, lift_seq, wire};
use fictionet_proto_tcp::segment::{self, Outgoing, Summary};
use witness_common::*;

fn b_ack(a: &mut Host, seq: u64, ack: u64, window: u16, now: u64) {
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
    let n = segment::header_len(&B_TO_A, &out, 0, 0).expect("header");
    let mut buf = vec![0u8; n];
    assert!(segment::write(&B_TO_A, &out, &[], n, &mut buf));
    let _ = a.take(&B_TO_A, &buf, Syns::Taken, now);
}

#[test]
fn zero_window_probe_at_far() {
    let (mut a, b) = pair(Opts::PLAIN, 616);
    let bseq = b.rows[0].incarnation.send.next;
    drop(b);
    let una = a.rows[0].incarnation.send.una;
    assert_eq!(a.rows[0].send(&[1; 300]).unwrap(), 300);
    assert_eq!(drain(&mut a, 10).len(), 1);
    b_ack(&mut a, bseq, una, 0, 20);
    let r = a.rows[0].incarnation;
    assert_eq!(r.send.window, 0, "the window is closed");
    assert_eq!(r.retrans.probe_since, FAR, "no probe clock before the probe");
    assert!(r.timers.retransmit < FAR, "the retransmission timer is armed");
    let out = drain(&mut a, FAR);
    let r2 = a.rows[0].incarnation;
    let probe = out
        .iter()
        .find(|s| text_len(s) > 0 && lift_seq(una, seq_of(s)) == una)
        .expect("the oldest octets go again at FAR");
    eprintln!(
        "WITNESS now=FAR probe seq {} len {} window {} probe_since {} (FAR = {})",
        lift_seq(una, seq_of(probe)),
        text_len(probe),
        r2.send.window,
        r2.retrans.probe_since,
        FAR
    );
    assert_eq!(r2.send.window, 0);
    assert!(r2.send.una < r2.send.max, "data outstanding");
    assert_eq!(r2.retrans.probe_since, FAR, "the clock started at now = FAR reads as off");
}

/// Nothing outstanding: B acknowledges A's 100 octets and closes its window;
/// A queues 100 more; the persist timer, armed below `FAR`, is reached at
/// `now = FAR` and the one-octet probe goes from nothing outstanding.
#[test]
fn persist_probe_at_far() {
    let (mut a, b) = pair(Opts::PLAIN, 717);
    let bseq = b.rows[0].incarnation.send.next;
    drop(b);
    assert_eq!(a.rows[0].send(&[1; 100]).unwrap(), 100);
    assert_eq!(drain(&mut a, 10).len(), 1);
    let end = a.rows[0].incarnation.send.max;
    b_ack(&mut a, bseq, end, 0, 20);
    assert_eq!(a.rows[0].incarnation.send.window, 0);
    assert_eq!(a.rows[0].send(&[2; 100]).unwrap(), 100);
    assert!(drain(&mut a, 20).is_empty(), "the window is closed");
    let r = a.rows[0].incarnation;
    assert_eq!(r.send.una, r.send.max, "nothing outstanding");
    assert_eq!(r.retrans.probe_since, FAR);
    let out = drain(&mut a, FAR);
    let r2 = a.rows[0].incarnation;
    eprintln!(
        "WITNESS persist at FAR: sent {} segments, una {} max {} window {} probe_since {}",
        out.len(),
        r2.send.una,
        r2.send.max,
        r2.send.window,
        r2.retrans.probe_since
    );
    assert_eq!(r2.send.max - r2.send.una, 1, "the one-octet probe is outstanding");
    assert_eq!(r2.retrans.probe_since, FAR, "the clock started at now = FAR reads as off");
}
