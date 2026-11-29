//! Failing-first tests for the native findings of the DST campaign of
//! 2026-11-28 (plans/dst-campaign-20261128.md). Each test names its seed.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_layer_tcp::{
    ACK, Arenas, Bound, Config, Conn, Ends, Memory, NO_RESET, Owed, PSH, RESETS, Run, Stamps,
    State, Syns, Tcp, acceptable, layout, runs_for, wire,
};
use fictionet_proto_tcp::segment::{self, Network, Outgoing, Summary};

struct Heap;

impl Memory for Heap {
    type Buffer = Vec<u8>;
    type Runs = Vec<Run>;
    type Listeners = [fictionet_layer_tcp::Listener; fictionet_layer_tcp::LISTENERS];
    type Rows = Vec<Conn<Vec<u8>, Vec<Run>>>;
    type Owed = Vec<Owed>;
}

type Host = Tcp<Heap>;

fn made(connections: usize, bytes: usize, seed: u32) -> Host {
    let config = Config {
        connections,
        receive_bytes: bytes,
        send_bytes: bytes,
        runs: runs_for(bytes),
        early_runs: fictionet_layer_tcp::EARLY_RUNS,
        resets: RESETS,
    };
    let need = layout(&config);
    let rows = (0..need.rows)
        .map(|_| {
            Conn::closed(
                vec![0; need.receive_bytes],
                vec![0; need.send_bytes],
                vec![Run::EMPTY; need.early],
                vec![Run::EMPTY; need.runs],
            )
        })
        .collect();
    let arenas = Arenas {
        rows,
        owed: vec![NO_RESET; need.owed],
    };
    let mut key = [0; 32];
    key[..4].copy_from_slice(&seed.to_le_bytes());
    Tcp::new(&config, arenas, key).expect("the arenas fit the layout")
}

const A: u32 = 0x0a00_0001;
const B: u32 = 0x0a00_0002;
const A_TO_B: Network = Network::V4 {
    source: A,
    destination: B,
};
const B_TO_A: Network = Network::V4 {
    source: B,
    destination: A,
};

fn settle(a: &mut Host, b: &mut Host, now: u64) -> usize {
    let mut out = vec![0u8; 70000];
    let mut count = 0;
    loop {
        let mut moved = false;
        while let Some(w) = a.pull(&mut out, now) {
            let _ = b.take(&A_TO_B, &out[..w.0], Syns::Taken, now);
            moved = true;
            count += 1;
        }
        while let Some(w) = b.pull(&mut out, now) {
            let _ = a.take(&B_TO_A, &out[..w.0], Syns::Taken, now);
            moved = true;
            count += 1;
        }
        if !moved || count > 10_000 {
            return count;
        }
    }
}

/// `a` connects to `b` (port 80); `b` has a receive buffer of `b_bytes`.
fn pair(b_bytes: usize) -> (Host, Host) {
    let mut a = made(1, 65536, 1000);
    let mut b = made(1, b_bytes, 900_000);
    b.listen(0, 80, Bound::Any).unwrap();
    let ends = Ends {
        network: A_TO_B,
        local_port: 10000,
        remote_port: 80,
    };
    a.connect(0, ends, 1).unwrap();
    settle(&mut a, &mut b, 1);
    assert_eq!(a.rows[0].incarnation.state, State::Established);
    assert_eq!(b.rows[0].incarnation.state, State::Established);
    (a, b)
}

fn seg_bytes(net: &Network, out: &Outgoing, payload: &[u8]) -> Vec<u8> {
    let header = segment::encode(net, out, payload).expect("fits");
    let mut v = header.bytes[..header.len as usize].to_vec();
    v.extend_from_slice(payload);
    v
}

fn outgoing(seq: u32, ack: u32, flags: u8, window: u16) -> Outgoing {
    Outgoing {
        source_port: 10000,
        destination_port: 80,
        sequence: seq,
        acknowledgment: ack,
        flags,
        window,
        urgent: 0,
        options: Summary::absent(),
    }
}

/// Seed 2002615 (`DST_PROFILE=stress`, ours>smol, "ack-delay ... only after
/// 13000 ms"): a segment that begins below RCV.NXT and ends past
/// RCV.NXT + RCV.WND occupies the whole receive window, yet the
/// acceptability test (arrive.rs `acceptable`) takes it as unacceptable,
/// because it checks only whether the first or the last octet lies inside
/// the window. RFC 9293 3.10.7.4 processes "the idealized segment that
/// begins at RCV.NXT and does not exceed the window", trimming what lies
/// outside; Linux (`tcp_sequence`: `!before(end_seq, rcv_wup) &&
/// !after(seq, rcv_nxt + window)`) accepts it and keeps the new part.
#[test]
fn a_segment_spanning_the_whole_window_is_acceptable() {
    let next = 1_000_000;
    let window = 69;
    // Begins 69 octets below RCV.NXT, 199 octets long: past the right edge.
    assert!(
        acceptable(next, window, (next - 69) as u32, 199),
        "a segment covering RCV.NXT .. RCV.NXT + RCV.WND is judged unacceptable"
    );
}

/// The same, end to end: the window's worth of new text in such a segment
/// is kept and acknowledged at once, not dropped (which costs the sender a
/// retransmission timeout per segment, 13 s in the seed).
#[test]
fn the_new_text_of_a_segment_spanning_the_window_is_kept() {
    let (mut a, mut b) = pair(1024);
    let _ = a.rows[0].send(&[1; 100]);
    settle(&mut a, &mut b, 10);
    assert_eq!(b.rows[0].receive_queue(), 100);
    let r = &b.rows[0];
    let next = r.incarnation.recv.next;
    let window = r.receive_window();
    assert!(window > 0, "b still has room");
    // Starts 100 octets below RCV.NXT (the text b has), ends 200 past the
    // right edge.
    let len = 100 + window as usize + 200;
    let seg = outgoing(
        wire(next).wrapping_sub(100),
        wire(r.incarnation.send.next),
        ACK | PSH,
        65535,
    );
    let bytes = seg_bytes(&A_TO_B, &seg, &vec![1; len]);
    let _ = b.take(&A_TO_B, &bytes, Syns::Taken, 20);
    assert_eq!(
        b.rows[0].incarnation.recv.next,
        next + window,
        "the octets RCV.NXT .. RCV.NXT + RCV.WND of the segment were not taken"
    );
}

/// DST round 6, seed 6100030 (`DST_PROFILE=stress`, ours>smol, conn 0):
/// the peer has filled our receive window (its SND.NXT is our
/// RCV.NXT + RCV.WND) and its first segment was lost, so every pure ACK it
/// sends carries SEG.SEQ = RCV.NXT + RCV.WND. Ours takes each as
/// unacceptable (zero length, window open: RCV.NXT =< SEG.SEQ <
/// RCV.NXT + RCV.WND), answers with an ACK and drops it, so the
/// acknowledgments of our own data in them are lost and we resend data the
/// peer already acknowledged (at 267 s and 299 s in the seed). Linux
/// (`tcp_sequence`: `!after(seq, rcv_nxt + tcp_receive_window(tp))`)
/// accepts a segment that starts at the right edge.
#[test]
fn an_ack_at_the_right_edge_of_the_window_is_acceptable() {
    let next = 1_000_000;
    let window = 2444;
    assert!(
        acceptable(next, window, (next + window) as u32, 0),
        "a zero-length segment at RCV.NXT + RCV.WND is judged unacceptable"
    );
}

/// b sends 50 octets that a takes without its ACK reaching b, then a's
/// pure ACK of them arrives at sequence number `at(RCV.NXT, RCV.WND)`;
/// returns whether b's SND.UNA reached SND.NXT.
fn ack_at(at: fn(u64, u64) -> u64) -> bool {
    let (mut a, mut b) = pair(1024);
    let _ = b.rows[0].send(&[2; 50]);
    let mut out = vec![0u8; 70000];
    while let Some(w) = b.pull(&mut out, 10) {
        let _ = a.take(&B_TO_A, &out[..w.0], Syns::Taken, 10);
    }
    while a.pull(&mut out, 10).is_some() {}
    let r = &b.rows[0];
    assert!(
        r.incarnation.send.una < r.incarnation.send.next,
        "in flight"
    );
    let seq = at(r.incarnation.recv.next, r.receive_window());
    let seg = outgoing(wire(seq), wire(r.incarnation.send.next), ACK, 65535);
    let bytes = seg_bytes(&A_TO_B, &seg, &[]);
    let _ = b.take(&A_TO_B, &bytes, Syns::Taken, 20);
    let r = &b.rows[0];
    r.incarnation.send.una == r.incarnation.send.next
}

/// The same, end to end: the peer's ACK at our right edge (it sent a whole
/// window whose first segment was lost) acknowledges the data we sent.
#[test]
fn an_ack_at_the_right_edge_of_the_window_acknowledges_our_data() {
    assert!(
        ack_at(|next, window| next + window),
        "the ACK at RCV.NXT + RCV.WND was dropped"
    );
}

/// Control: the same ACK at RCV.NXT is taken.
#[test]
fn an_ack_at_rcv_nxt_acknowledges_our_data() {
    assert!(ack_at(|next, _| next));
}

/// DST round 7, from round 6 seed 6102954 (`DST_PROFILE=stress`,
/// smol>ours, conn 1): ours agreed Timestamps from the peer's first
/// SYN,ACK; the peer (smoltcp) sent every later segment without a
/// Timestamps option, and ours dropped each (RFC 7323 3.2: "SHOULD be
/// silently dropped"), so it never took the peer's data and was reset
/// after 183 s. Ruling (2026-11-29, the Linux way): after Timestamps are
/// agreed, a non-RST segment without the option is accepted and not used
/// to update TS.Recent. Linux's `tcp_validate_incoming` applies PAWS only
/// when the segment carries the option (`saw_tstamp`).
fn without_stamps() -> (Host, Host, u64, u32) {
    let mut a = made(1, 65536, 1000);
    let mut b = made(1, 65536, 900_000);
    b.listen(0, 80, Bound::Any).unwrap();
    let ends = Ends {
        network: A_TO_B,
        local_port: 10000,
        remote_port: 80,
    };
    a.connect(0, ends, 1).unwrap();
    a.rows[0].set_timestamps(true);
    b.rows[0].set_timestamps(true);
    settle(&mut a, &mut b, 1);
    assert_eq!(b.rows[0].incarnation.state, State::Established);
    assert_eq!(a.rows[0].incarnation.agreed.stamps, Stamps::On);
    assert_eq!(b.rows[0].incarnation.agreed.stamps, Stamps::On);
    let next = b.rows[0].incarnation.recv.next;
    let recent = b.rows[0].incarnation.ts_recent;
    (a, b, next, recent)
}

#[test]
fn a_data_segment_without_timestamps_after_agreement_is_accepted() {
    let (_a, mut b, next, recent) = without_stamps();
    let r = &b.rows[0];
    let seg = outgoing(wire(next), wire(r.incarnation.send.next), ACK | PSH, 65535);
    let bytes = seg_bytes(&A_TO_B, &seg, &[3; 100]);
    let _ = b.take(&A_TO_B, &bytes, Syns::Taken, 20);
    assert_eq!(
        b.rows[0].incarnation.recv.next,
        next + 100,
        "the in-order segment without a Timestamps option was dropped"
    );
    assert_eq!(b.rows[0].receive_queue(), 100);
    assert_eq!(
        b.rows[0].incarnation.ts_recent, recent,
        "TS.Recent is not updated from a segment without the option"
    );
}

#[test]
fn an_ack_without_timestamps_after_agreement_acknowledges_our_data() {
    let (mut a, mut b, _next, _recent) = without_stamps();
    let _ = b.rows[0].send(&[2; 50]);
    let mut out = vec![0u8; 70000];
    while let Some(w) = b.pull(&mut out, 10) {
        let _ = a.take(&B_TO_A, &out[..w.0], Syns::Taken, 10);
    }
    let r = &b.rows[0];
    assert!(
        r.incarnation.send.una < r.incarnation.send.next,
        "in flight"
    );
    let seg = outgoing(
        wire(r.incarnation.recv.next),
        wire(r.incarnation.send.next),
        ACK,
        65535,
    );
    let bytes = seg_bytes(&A_TO_B, &seg, &[]);
    let _ = b.take(&A_TO_B, &bytes, Syns::Taken, 20);
    let r = &b.rows[0];
    assert_eq!(
        r.incarnation.send.una, r.incarnation.send.next,
        "the ACK without a Timestamps option was dropped"
    );
}

/// Control: the same in-order segment carrying a Timestamps option is taken.
#[test]
fn a_data_segment_with_timestamps_after_agreement_is_accepted() {
    let (_a, mut b, next, recent) = without_stamps();
    let r = &b.rows[0];
    let mut seg = outgoing(wire(next), wire(r.incarnation.send.next), ACK | PSH, 65535);
    seg.options.timestamps = Some(segment::Timestamps {
        value: recent.wrapping_add(1),
        echo: 0,
    });
    let bytes = seg_bytes(&A_TO_B, &seg, &[3; 100]);
    let _ = b.take(&A_TO_B, &bytes, Syns::Taken, 20);
    assert_eq!(b.rows[0].incarnation.recv.next, next + 100);
}
