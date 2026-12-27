//! Receive-side checks against RFC 9293, RFC 2018, RFC 3168 and RFC 7323.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use crate::common::FireTimers;
use crate::common::Opens;
use crate::common::row_set;
use fictionet_layer_tcp::{
    Arenas, Bound, Config, Conn, Ecn, Ends, Memory, NO_RESET, Owed, RESETS, Run, Sack, Scaling,
    State, Syns, Tcp, layout, runs_for,
};
use fictionet_proto_tcp::segment::{self, Network};

struct Heap;

impl Memory for Heap {
    type Buffer = Vec<u8>;
    type Runs = Vec<Run>;
    type Rows = Vec<Conn<Vec<u8>, Vec<Run>>>;
    type Owed = Vec<Owed>;
}

type Host = Tcp<Heap>;

const A: u32 = 0x0a00_0001;
const B: u32 = 0x0a00_0002;

fn up() -> Network {
    Network::V4 {
        source: A,
        destination: B,
    }
}

fn down() -> Network {
    Network::V4 {
        source: B,
        destination: A,
    }
}

fn made(receive_bytes: usize, send_bytes: usize, runs: usize, seed: u32) -> Host {
    let config = Config {
        connections: 1,
        receive_bytes,
        send_bytes,
        runs,
        early_runs: runs,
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
    let mut key = [0; 32];
    key[..4].copy_from_slice(&seed.to_le_bytes());
    Tcp::new(
        &config,
        Arenas {
            rows,
            owed: vec![NO_RESET; need.owed],
        },
        key,
    )
    .expect("the arenas fit the layout")
}

fn settle(a: &mut Host, b: &mut Host, now: u64) -> usize {
    let mut out = vec![0u8; 1600];
    let mut count = 0;
    loop {
        let mut moved = false;
        while let Some(w) = crate::common::pull(a, &mut out, now) {
            let _ = b.take(&up(), &out[..w.0], Syns::Taken, now);
            moved = true;
            count += 1;
        }
        while let Some(w) = crate::common::pull(b, &mut out, now) {
            let _ = a.take(&down(), &out[..w.0], Syns::Taken, now);
            moved = true;
            count += 1;
        }
        if !moved {
            return count;
        }
    }
}

fn pair(mut a: Host, mut b: Host, ecn: bool) -> (Host, Host) {
    b.listen(0, 80, Bound::Any).unwrap();
    let ends = Ends {
        network: up(),
        local_port: 20000,
        remote_port: 80,
    };
    a.connect(0, ends, 1).unwrap();
    if ecn {
        a.rows[0].set_ecn(true);
        b.rows[0].set_ecn(true);
    }
    assert_eq!(settle(&mut a, &mut b, 1), 3);
    assert_eq!(a.rows[0].incarnation.state, State::Established);
    assert_eq!(b.rows[0].incarnation.state, State::Established);
    (a, b)
}

/// `count` segments of 20 octets from `a`, none yet given to `b`. One
/// segment of 20 octets goes first and is acknowledged, so SND.UNA has
/// moved and the initial window's segment count (RFC 5681 section 3.1)
/// no longer limits the `count` that follow; `b` reads it, so its receive
/// buffer is empty and its run table untouched.
fn small_segments(a: &mut Host, b: &mut Host, count: usize) -> Vec<Vec<u8>> {
    row_set(
        a,
        0,
        fictionet_interface_streams::tcp::TcpSetting::Nagle(false),
    );
    crate::common::row_send(a, 0, &[7; 20]).unwrap();
    settle(a, b, 2);
    assert_eq!(
        a.rows[0].send_buffer.len, 0,
        "the first segment is acknowledged"
    );
    let have = b.rows[0].recv_buffer.len;
    b.rows[0].consume(have);
    let mut out = vec![0u8; 1600];
    (0..count)
        .map(|_| {
            crate::common::row_send(a, 0, &[7; 20]).unwrap();
            let (n, _) = crate::common::pull(a, &mut out, 2).unwrap();
            out[..n].to_vec()
        })
        .collect()
}

fn word(out: &[u8], at: usize) -> u32 {
    u32::from_be_bytes([out[at], out[at + 1], out[at + 2], out[at + 3]])
}

fn sack_blocks(out: &[u8]) -> Vec<(u32, u32)> {
    let decoded = segment::decode(&down(), out).expect("decodes");
    let n = decoded.options.sack_len as usize;
    (0..n)
        .map(|i| (decoded.options.sack[i].left, decoded.options.sack[i].right))
        .collect()
}

/// RFC 2018 section 4: SACK blocks after the first repeat the most
/// recently reported first SACK blocks.
#[test]
fn sack_blocks_after_the_first_repeat_the_most_recently_reported() {
    let (mut a_conn, mut b) = pair(made(4096, 4096, 64, 51), made(4096, 4096, 64, 52), false);
    assert!(matches!(b.rows[0].incarnation.agreed.sack, Sack::On));
    let segments = small_segments(&mut a_conn, &mut b, 12);
    let mut out = vec![0u8; 1600];
    let max_blocks = if matches!(
        b.rows[0].incarnation.agreed.stamps,
        fictionet_layer_tcp::Stamps::On
    ) {
        3
    } else {
        4
    };
    let order: Vec<usize> = (0..=max_blocks).map(|k| 2 * k + 1).collect();
    let mut firsts = Vec::new();
    let mut last = Vec::new();
    for &k in &order {
        b.take(&up(), &segments[k], Syns::Taken, 3);
        let (n, _) =
            crate::common::pull(&mut b, &mut out, 3).expect("an immediate ACK for early text");
        last = sack_blocks(&out[..n]);
        firsts.push(last[0]);
    }
    assert_eq!(last.len(), max_blocks, "as many blocks as fit");
    let want: Vec<(u32, u32)> = firsts.iter().rev().take(max_blocks).copied().collect();
    assert_eq!(
        last, want,
        "blocks after the first are the most recently reported first blocks"
    );
}

/// With the run table full, a segment that would open one more run is not
/// held and not reported, and nothing held is dropped for it (RFC 2018
/// section 8: reneging is discouraged): the first SACK block is the latest
/// run held (RFC 2018 section 4).
#[test]
fn a_segment_against_a_full_run_table_is_not_reported() {
    let (mut a, mut b) = pair(made(4096, 4096, 64, 53), made(4096, 4096, 2, 54), false);
    assert!(matches!(b.rows[0].incarnation.agreed.sack, Sack::On));
    let segments = small_segments(&mut a, &mut b, 6);
    let mut out = vec![0u8; 1600];
    for k in [1, 3] {
        b.take(&up(), &segments[k], Syns::Taken, 3);
        let _ = crate::common::pull(&mut b, &mut out, 3).expect("ACK");
    }
    assert_eq!(b.rows[0].early.len, 2, "the table is full");
    let held = b.rows[0].early.rows[..2].to_vec();
    b.take(&up(), &segments[5], Syns::Taken, 4);
    assert_eq!(&b.rows[0].early.rows[..b.rows[0].early.len], &held[..]);
    let (n, _) = crate::common::pull(&mut b, &mut out, 4).expect("an immediate ACK for early text");
    let blocks = sack_blocks(&out[..n]);
    let refused = word(&segments[5], 4);
    let latest = word(&segments[3], 4);
    assert!(
        !blocks.contains(&(refused, refused.wrapping_add(20))),
        "the segment not held is not reported: {blocks:?}"
    );
    assert_eq!(
        blocks[0],
        (latest, latest.wrapping_add(20)),
        "first block is the latest run held: {blocks:?}"
    );
}

/// RFC 3168 section 6.1.5: CE on an out-of-window segment is ignored.
#[test]
fn ce_on_an_out_of_window_segment_is_ignored() {
    let (mut a, mut b) = pair(made(4096, 4096, 8, 61), made(4096, 4096, 8, 62), true);
    assert!(matches!(b.rows[0].incarnation.agreed.ecn, Ecn::On));
    crate::common::row_send(&mut a, 0, &[9; 100]).unwrap();
    let mut out = vec![0u8; 1600];
    let (n, _) = crate::common::pull(&mut a, &mut out, 5).unwrap();
    let old = out[..n].to_vec();
    b.take(&up(), &old, Syns::Taken, 5);
    settle(&mut a, &mut b, 5);
    assert!(!b.rows[0].incarnation.ecn.ece_owed);
    b.take_with_ce(&up(), &old, Syns::Taken, true, 6);
    assert!(
        !b.rows[0].incarnation.ecn.ece_owed,
        "CE on an out-of-window segment must not turn ECE on"
    );
}

#[test]
fn ce_on_a_zero_window_ack_allowance_is_ignored() {
    let (_, mut b) = pair(made(4096, 4096, 8, 67), made(4096, 4096, 8, 68), true);
    assert!(matches!(b.rows[0].incarnation.agreed.ecn, Ecn::On));
    b.rows[0].incarnation.recv.edge = b.rows[0].incarnation.recv.next;
    let next = b.rows[0].incarnation.recv.next as u32;
    let acknowledgment = b.rows[0].incarnation.send.una as u32;
    let ack = |sequence, window| {
        let outgoing = segment::Outgoing {
            source_port: 20000,
            destination_port: 80,
            sequence,
            acknowledgment,
            flags: fictionet_layer_tcp::ACK,
            window,
            urgent: 0,
            options: segment::Summary::absent(),
        };
        let header = segment::header_len(&up(), &outgoing, 0, 0).unwrap();
        let mut bytes = vec![0; header];
        assert!(segment::write(&up(), &outgoing, &[], header, &mut bytes));
        bytes
    };

    let allowed = ack(next.wrapping_add(1), 321);
    b.take_with_ce(&up(), &allowed, Syns::Taken, true, 2);
    assert_eq!(b.rows[0].incarnation.last_rx_ack_window, 321);
    assert!(
        !b.rows[0].incarnation.ecn.ece_owed,
        "CE outside the window must be ignored"
    );

    let acceptable = ack(next, 654);
    b.take_with_ce(&up(), &acceptable, Syns::Taken, true, 2);
    assert_eq!(b.rows[0].incarnation.last_rx_ack_window, 654);
    assert!(
        b.rows[0].incarnation.ecn.ece_owed,
        "CE on the acceptable ACK must be echoed"
    );
}

#[test]
fn ce_on_data_without_ack_is_ignored() {
    let (mut a, mut b) = pair(made(4096, 4096, 8, 65), made(4096, 4096, 8, 66), true);
    assert!(matches!(b.rows[0].incarnation.agreed.ecn, Ecn::On));
    crate::common::row_send(&mut a, 0, &[9; 100]).unwrap();
    let mut sent = [0; 1600];
    let (len, _) = crate::common::pull(&mut a, &mut sent, 5).unwrap();
    let decoded = segment::decode(&up(), &sent[..len]).unwrap();
    let header = 4 * usize::from(decoded.fields.data_offset);
    let payload = &sent[header..len];
    let outgoing = segment::Outgoing {
        source_port: decoded.fields.source_port,
        destination_port: decoded.fields.destination_port,
        sequence: decoded.fields.sequence,
        acknowledgment: 0,
        flags: decoded.fields.flags & !fictionet_layer_tcp::ACK,
        window: decoded.fields.window,
        urgent: 0,
        options: decoded.options,
    };
    let header = segment::header_len(&up(), &outgoing, 0, payload.len()).unwrap();
    let mut without_ack = vec![0; header + payload.len()];
    without_ack[header..].copy_from_slice(payload);
    assert!(segment::write(
        &up(),
        &outgoing,
        &[],
        header,
        &mut without_ack
    ));

    b.take_with_ce(&up(), &without_ack, Syns::Taken, true, 6);
    assert_eq!(b.rows[0].recv_buffer.len, 0);
    assert!(!b.rows[0].incarnation.ecn.ece_owed);

    b.take_with_ce(&up(), &sent[..len], Syns::Taken, true, 6);
    assert_eq!(b.rows[0].recv_buffer.len, payload.len());
    assert!(b.rows[0].incarnation.ecn.ece_owed);
}

/// CE on a segment past the window is ignored.
#[test]
fn ce_on_a_segment_past_the_window_is_ignored() {
    let (mut a, mut b) = pair(made(4096, 4096, 8, 63), made(4096, 4096, 8, 64), true);
    crate::common::row_send(&mut a, 0, &[9; 100]).unwrap();
    let mut out = vec![0u8; 1600];
    let (n, _) = crate::common::pull(&mut a, &mut out, 5).unwrap();
    let mut spoof = out[..n].to_vec();
    let decoded = segment::decode(&up(), &spoof).unwrap();
    let seq = decoded.fields.sequence.wrapping_add(1_000_000);
    let header = 4 * usize::from(decoded.fields.data_offset);
    let payload = spoof[header..].to_vec();
    let outgoing = segment::Outgoing {
        source_port: decoded.fields.source_port,
        destination_port: decoded.fields.destination_port,
        sequence: seq,
        acknowledgment: decoded.fields.acknowledgment,
        flags: decoded.fields.flags,
        window: decoded.fields.window,
        urgent: 0,
        options: decoded.options,
    };
    let hlen = segment::header_len(&up(), &outgoing, 0, payload.len()).unwrap();
    spoof = vec![0u8; hlen + payload.len()];
    spoof[hlen..].copy_from_slice(&payload);
    assert!(segment::write(&up(), &outgoing, &[], hlen, &mut spoof));
    b.take_with_ce(&up(), &spoof, Syns::Taken, true, 6);
    assert!(
        !b.rows[0].incarnation.ecn.ece_owed,
        "CE on a segment past the window must not turn ECE on"
    );
}

/// RFC 7323 section 2.4: with a non-zero receive window scale factor,
/// downward rounding retracts the announced right edge by strictly less than
/// `2^shift` (at most `2^shift - 1`), while the internal right edge never moves
/// left.
#[test]
fn scaled_window_right_edge_retraction_bounded_by_scale_granularity() {
    let (mut a, mut b) = pair(
        made(4096, 4096, 8, 71),
        made(200_000, 4096, runs_for(200_000), 72),
        false,
    );
    assert!(matches!(b.rows[0].incarnation.agreed.scaling, Scaling::On));
    let shift = b.rows[0].incarnation.agreed.receive_shift;
    assert_eq!(shift, 2);
    row_set(
        &mut a,
        0,
        fictionet_interface_streams::tcp::TcpSetting::Nagle(false),
    );
    let mut out = vec![0u8; 1600];
    let mut edges = Vec::new();
    for (i, size) in [1000usize, 1001].into_iter().enumerate() {
        crate::common::row_send(&mut a, 0, &vec![5; size]).unwrap();
        let t = 10 + i as u64;
        let (n, _) = crate::common::pull(&mut a, &mut out, t).unwrap();
        b.take(&up(), &out[..n], Syns::Taken, t);
        let (m, _) = crate::common::pull(&mut b, &mut out, t).expect("ACK");
        let ack = word(&out, 8);
        let window = u32::from(u16::from_be_bytes([out[14], out[15]]));
        edges.push(ack.wrapping_add(window << shift));
        a.take(&down(), &out[..m], Syns::Taken, t);
    }
    let retracted = edges[0].wrapping_sub(edges[1]);
    assert!(
        retracted < (1u32 << shift) || retracted > 0x8000_0000,
        "right edge moved left by {retracted} octets (limit < {}): {edges:?}",
        1u32 << shift
    );
}

/// RFC 9293 section 3.10.7.4: ACKs reach a receiver whose window is zero
/// even after a zero-window probe.
#[test]
fn acks_reach_a_receiver_whose_window_is_zero() {
    let (mut a, mut b) = pair(made(4096, 4096, 8, 81), made(4096, 4096, 8, 82), false);
    row_set(
        &mut a,
        0,
        fictionet_interface_streams::tcp::TcpSetting::Nagle(false),
    );
    let mut t = 10;
    let mut sent = 0;
    while sent < 4096 {
        sent += crate::common::row_send(&mut a, 0, &vec![1; 4096 - sent]).unwrap();
        settle(&mut a, &mut b, t);
        t += 1;
    }
    assert_eq!(b.rows[0].receive_window(), 0, "b's window is closed");
    crate::common::row_send(&mut a, 0, &[2; 100]).unwrap();
    settle(&mut a, &mut b, t);
    for _ in 0..3 {
        t += 2_000;
        a.fire_timers(t);
        b.fire_timers(t);
        settle(&mut a, &mut b, t);
    }
    assert!(
        a.rows[0].incarnation.send.max > a.rows[0].incarnation.send.una,
        "a has a probe octet out"
    );
    crate::common::row_send(&mut b, 0, &[3; 100]).unwrap();
    t += 1;
    settle(&mut a, &mut b, t);
    assert_eq!(a.rows[0].recv_buffer.len, 100, "a took b's text");
    assert_eq!(
        b.rows[0].incarnation.send.una, b.rows[0].incarnation.send.max,
        "b learns that a acknowledged its text"
    );
}

/// A zero receive window with an active peer does not abort at R2.
#[test]
fn zero_receive_window_does_not_abort_a_live_connection() {
    let (mut a, mut b) = pair(made(4096, 4096, 8, 83), made(4096, 4096, 8, 84), false);
    row_set(
        &mut a,
        0,
        fictionet_interface_streams::tcp::TcpSetting::Nagle(false),
    );
    let mut t = 10;
    let mut sent = 0;
    while sent < 4096 {
        sent += crate::common::row_send(&mut a, 0, &vec![1; 4096 - sent]).unwrap();
        settle(&mut a, &mut b, t);
        t += 1;
    }
    crate::common::row_send(&mut a, 0, &[2; 100]).unwrap();
    settle(&mut a, &mut b, t);
    t += 2_000;
    a.fire_timers(t);
    b.fire_timers(t);
    settle(&mut a, &mut b, t);
    crate::common::row_send(&mut b, 0, &[3; 100]).unwrap();
    settle(&mut a, &mut b, t);
    let end = t + 400_000;
    while t < end && b.rows[0].incarnation.state != State::Closed {
        t += 500;
        a.fire_timers(t);
        b.fire_timers(t);
        settle(&mut a, &mut b, t);
    }
    assert_ne!(
        b.rows[0].incarnation.state,
        State::Closed,
        "b closed a connection whose peer acknowledged its text"
    );
}

/// RFC 9293 section 3.10.7.4 (SHLD-31): segments with higher beginning
/// sequence numbers SHOULD be held for later processing. A FIN that comes
/// ahead of RCV.NXT, with text or alone after held text, is kept with the
/// text; when the gap fills, the FIN is taken in order and the connection
/// goes to CLOSE-WAIT without the peer sending its FIN again.
#[test]
fn fin_ahead_of_rcv_nxt_is_taken_when_the_gap_fills() {
    for bare in [false, true] {
        let (mut a, mut b) = pair(made(4096, 4096, 8, 1), made(4096, 4096, 8, 2), false);
        let mut segs = small_segments(&mut a, &mut b, 2);
        crate::common::row_send(&mut a, 0, &[7; 20]).unwrap();
        let mut out = vec![0u8; 1600];
        if bare {
            let (n, _) = crate::common::pull(&mut a, &mut out, 2).unwrap();
            segs.push(out[..n].to_vec());
        }
        a.rows[0].close().unwrap();
        while let Some((n, _)) = crate::common::pull(&mut a, &mut out, 2) {
            segs.push(out[..n].to_vec());
        }
        let fin = segs.last().unwrap();
        assert_ne!(fin[13] & 1, 0, "the last segment carries the FIN");
        // Everything but the first segment, then the first.
        for s in segs[1..].iter().chain(segs[..1].iter()) {
            let _ = b.take(&up(), s, Syns::Taken, 3);
        }
        assert_eq!(
            b.rows[0].incarnation.state,
            State::CloseWait,
            "bare FIN {bare}: the held FIN is taken once the gap fills"
        );
        assert_eq!(b.rows[0].recv_buffer.len, 60);
        settle(&mut a, &mut b, 4);
        assert_eq!(
            a.rows[0].incarnation.state,
            State::FinWait2,
            "bare FIN {bare}"
        );
    }
}

/// The TCP checksum of `seg` from `A` to `B`, its checksum field taken as
/// zero.
fn checksum_up(seg: &[u8]) -> u16 {
    let mut sum: u32 = 0;
    for w in [
        A >> 16,
        A & 0xffff,
        B >> 16,
        B & 0xffff,
        6,
        seg.len() as u32,
    ] {
        sum += w;
    }
    for (i, pair) in seg.chunks(2).enumerate() {
        let hi = if i == 8 { 0 } else { pair[0] as u32 };
        let lo = if i == 8 {
            0
        } else {
            pair.get(1).copied().unwrap_or(0) as u32
        };
        sum += (hi << 8) | lo;
    }
    while sum > 0xffff {
        sum = (sum & 0xffff) + (sum >> 16);
    }
    !(sum as u16)
}

/// A segment with the header of `like`, sequence number `seq`, no FIN, and
/// `len` octets of text.
fn text_at(like: &[u8], seq: u32, len: usize) -> Vec<u8> {
    let off = (like[12] >> 4) as usize * 4;
    let mut seg = like[..off].to_vec();
    seg[4..8].copy_from_slice(&seq.to_be_bytes());
    seg[13] &= !1;
    seg.extend(std::iter::repeat_n(9u8, len));
    let sum = checksum_up(&seg);
    seg[16..18].copy_from_slice(&sum.to_be_bytes());
    seg
}

/// RFC 9293 section 3.10.7.4: once the FIN is kept ahead of RCV.NXT, text
/// after it cannot extend the stream. Text past the held FIN, out of order
/// or in a segment that fills the gap and runs past the FIN, is not taken;
/// when the gap fills, the FIN is taken and RCV.NXT is one past it.
#[test]
fn text_past_a_held_fin_does_not_extend_the_stream() {
    for in_order in [false, true] {
        let (mut a, mut b) = pair(made(4096, 4096, 8, 1), made(4096, 4096, 8, 2), false);
        let segs = small_segments(&mut a, &mut b, 2);
        let mut out = vec![0u8; 1600];
        a.rows[0].close().unwrap();
        let (n, _) = crate::common::pull(&mut a, &mut out, 2).unwrap();
        let fin = out[..n].to_vec();
        assert_ne!(fin[13] & 1, 0, "a bare FIN after the text");
        let first = word(&segs[0], 4);
        let fin_seq = word(&fin, 4);
        assert_eq!(fin_seq, first.wrapping_add(40));
        // The second segment and the FIN arrive ahead of RCV.NXT and are held.
        let _ = b.take(&up(), &segs[1], Syns::Taken, 3);
        let _ = b.take(&up(), &fin, Syns::Taken, 3);
        if in_order {
            // Text from RCV.NXT that runs 20 octets past the held FIN.
            let _ = b.take(&up(), &text_at(&segs[0], first, 60), Syns::Taken, 3);
        } else {
            // Text past the held FIN, then the segment that fills the gap.
            let _ = b.take(&up(), &text_at(&segs[0], fin_seq, 20), Syns::Taken, 3);
            let _ = b.take(&up(), &segs[0], Syns::Taken, 3);
        }
        assert_eq!(
            b.rows[0].incarnation.state,
            State::CloseWait,
            "in order {in_order}: the held FIN is taken when the gap fills"
        );
        assert_eq!(
            b.rows[0].recv_buffer.len, 40,
            "in order {in_order}: no text past the FIN is taken"
        );
        let (n, _) = crate::common::pull(&mut b, &mut out, 3).unwrap();
        assert_eq!(
            word(&out[..n], 8),
            fin_seq.wrapping_add(1),
            "in order {in_order}: the ACK is one past the FIN"
        );
    }
}

#[test]
fn the_earliest_retained_fin_ends_the_stream() {
    let (mut a, mut b) = pair(made(4096, 4096, 8, 1), made(4096, 4096, 8, 2), false);
    let segs = small_segments(&mut a, &mut b, 2);
    let first = word(&segs[0], 4);
    let next = b.rows[0].incarnation.recv.next;

    let later_text = text_at(&segs[0], first.wrapping_add(20), 2);
    let _ = b.take(&up(), &later_text, Syns::Taken, 3);
    assert_eq!(b.rows[0].early.len, 1);

    for (offset, len) in [(8, 2), (22, 0)] {
        let mut fin = text_at(&segs[0], first.wrapping_add(offset), len);
        fin[13] |= 1;
        let sum = checksum_up(&fin);
        fin[16..18].copy_from_slice(&sum.to_be_bytes());
        let _ = b.take(&up(), &fin, Syns::Taken, 3);
        assert_eq!(b.rows[0].incarnation.recv_cold.early_fin, next + 10);
    }
    assert_eq!(b.rows[0].early.len, 1);
    assert_eq!(
        b.rows[0].early.rows[0].end,
        next + 10,
        "held text stops at the retained FIN"
    );

    let gap = text_at(&segs[0], first, 22);
    let _ = b.take(&up(), &gap, Syns::Taken, 3);
    assert_eq!(b.rows[0].recv_buffer.len, 10);
    assert_eq!(b.rows[0].incarnation.state, State::CloseWait);
    let mut out = vec![0u8; 1600];
    let (n, _) = crate::common::pull(&mut b, &mut out, 3).unwrap();
    assert_eq!(word(&out[..n], 8), first.wrapping_add(11));
}

/// RFC 9293 sections 3.4 and 3.10.7.4: octets past the peer's FIN cannot be
/// stream data. A FIN inside a held run is kept at that run, which is cut at
/// the FIN, and the held runs after it are dropped; when the gap fills, the
/// FIN is taken and RCV.NXT is one past it. A held run that starts at or
/// after the FIN is dropped, and no FIN is kept.
#[test]
fn a_fin_inside_a_held_run_cuts_the_run() {
    for later_run in [false, true] {
        let (mut a, mut b) = pair(made(4096, 4096, 8, 1), made(4096, 4096, 8, 2), false);
        let segs = small_segments(&mut a, &mut b, 1);
        let first = word(&segs[0], 4);
        let next = b.rows[0].incarnation.recv.next;
        // Held [40, 70), and [80, 85) for the second case.
        let _ = b.take(
            &up(),
            &text_at(&segs[0], first.wrapping_add(40), 30),
            Syns::Taken,
            3,
        );
        if later_run {
            let _ = b.take(
                &up(),
                &text_at(&segs[0], first.wrapping_add(80), 5),
                Syns::Taken,
                3,
            );
        }
        // [50, 60) with a FIN at 60, inside the held run.
        let mut fin = text_at(&segs[0], first.wrapping_add(50), 10);
        fin[13] |= 1;
        let sum = checksum_up(&fin);
        fin[16..18].copy_from_slice(&sum.to_be_bytes());
        let _ = b.take(&up(), &fin, Syns::Taken, 3);
        assert_eq!(
            b.rows[0].incarnation.recv_cold.early_fin,
            next + 60,
            "later run {later_run}: the FIN is kept at the run that reaches it"
        );
        assert_eq!(b.rows[0].early.len, 1, "later run {later_run}");
        assert_eq!(b.rows[0].early.rows[0].start, next + 40);
        assert_eq!(
            b.rows[0].early.rows[0].end,
            next + 60,
            "later run {later_run}: the run is cut at the FIN"
        );
        // [0, 40) fills the gap: the FIN is taken.
        let _ = b.take(&up(), &text_at(&segs[0], first, 40), Syns::Taken, 3);
        assert_eq!(b.rows[0].recv_buffer.len, 60, "later run {later_run}");
        assert_eq!(b.rows[0].incarnation.state, State::CloseWait);
        let mut out = vec![0u8; 1600];
        let (n, _) = crate::common::pull(&mut b, &mut out, 3).unwrap();
        assert_eq!(word(&out[..n], 8), first.wrapping_add(61));
    }
    // Held [40, 70); a bare FIN at 40 finds no run that reaches it.
    let (mut a, mut b) = pair(made(4096, 4096, 8, 1), made(4096, 4096, 8, 2), false);
    let segs = small_segments(&mut a, &mut b, 1);
    let first = word(&segs[0], 4);
    let _ = b.take(
        &up(),
        &text_at(&segs[0], first.wrapping_add(40), 30),
        Syns::Taken,
        3,
    );
    let mut fin = text_at(&segs[0], first.wrapping_add(40), 0);
    fin[13] |= 1;
    let sum = checksum_up(&fin);
    fin[16..18].copy_from_slice(&sum.to_be_bytes());
    let _ = b.take(&up(), &fin, Syns::Taken, 3);
    assert_eq!(
        b.rows[0].incarnation.recv_cold.early_fin,
        fictionet_layer_tcp::FAR,
        "no run reaches the FIN: it is not kept"
    );
    assert_eq!(b.rows[0].early.len, 0, "the run past the FIN is dropped");
}

/// A FIN kept ahead of RCV.NXT stays kept with its held text when the run
/// table is full: a segment that would open one more run is not held, and
/// nothing held is dropped for it (no RFC 2018 section 8 reneging). Text
/// that reaches the held run joins it and takes the FIN.
#[test]
fn a_kept_fin_stays_when_the_run_table_is_full() {
    let (mut a, mut b) = pair(made(4096, 4096, 1, 1), made(4096, 4096, 1, 2), false);
    let segs = small_segments(&mut a, &mut b, 2);
    let mut out = vec![0u8; 1600];
    a.rows[0].close().unwrap();
    let (n, _) = crate::common::pull(&mut a, &mut out, 2).unwrap();
    let fin = out[..n].to_vec();
    let first = word(&segs[0], 4);
    let fin_seq = word(&fin, 4);
    assert_eq!(fin_seq, first.wrapping_add(40));
    // [20, 40) and the FIN at 40 are held: the FIN is kept.
    let _ = b.take(&up(), &segs[1], Syns::Taken, 3);
    let beyond = text_at(&segs[0], first.wrapping_add(45), 5);
    let beyond = crate::common::with_flags(&up(), &beyond, crate::common::F_FIN, 0);
    let _ = b.take(&up(), &beyond, Syns::Taken, 3);
    assert_eq!(
        b.rows[0].incarnation.recv_cold.early_fin,
        fictionet_layer_tcp::FAR
    );
    let _ = b.take(&up(), &fin, Syns::Taken, 3);
    let kept = b.rows[0].incarnation.recv_cold.early_fin;
    assert_ne!(kept, fictionet_layer_tcp::FAR);
    let held = b.rows[0].early.rows[0];
    // [5, 10) arrives; the one-run table is full, so it is not held, and
    // [20, 40) and the FIN stay.
    let _ = b.take(
        &up(),
        &text_at(&segs[0], first.wrapping_add(5), 5),
        Syns::Taken,
        3,
    );
    assert_eq!(b.rows[0].early.len, 1);
    assert_eq!(b.rows[0].early.rows[0], held, "the held run stays");
    assert_eq!(
        b.rows[0].incarnation.recv_cold.early_fin, kept,
        "the FIN stays kept"
    );
    let later = 3 + 60 * b.rows[0].rto_ms();
    let _ = b.offer(0, later);
    assert_eq!(b.rows[0].early.rows[0], held);
    assert_eq!(b.rows[0].incarnation.recv_cold.early_fin, kept);
    // [0, 20) arrives in order: it joins [20, 40) and takes the FIN.
    let _ = b.take(&up(), &text_at(&segs[0], first, 20), Syns::Taken, later);
    assert_eq!(b.rows[0].recv_buffer.len, 40, "the held text joined");
    assert_eq!(
        b.rows[0].incarnation.state,
        State::CloseWait,
        "the kept FIN was taken"
    );
}

/// End to end: B holds at most 4 runs. Once A's window has grown, every
/// other segment A sends for the first time, from the 40th to the 80th,
/// is lost on the way, so more holes open than B holds runs and B refuses
/// segments. A's recovery and
/// retransmission timer resend what B did not hold, and B's stream ends
/// whole and in order.
#[test]
fn the_senders_retransmissions_fill_what_the_cap_refused() {
    let (mut a, mut b) = pair(
        made(65536, 65536, runs_for(65536), 1000),
        made(65536, 65536, 4, 900_000),
        false,
    );
    let total = 200_000u32;
    let data: Vec<u8> = (0..total).map(|offset| (offset % 251) as u8).collect();
    let mut sent = 0usize;
    let mut first_sends = std::collections::BTreeSet::new();
    let mut refused = 0;
    let mut got = Vec::new();
    let mut out = vec![0u8; 70000];
    let mut now = 1_000;
    for _ in 0..20_000 {
        if sent < data.len() {
            sent += crate::common::row_send(&mut a, 0, &data[sent..]).unwrap();
        }
        let mut moved = true;
        while moved {
            moved = false;
            while let Some((n, _)) = crate::common::pull(&mut a, &mut out, now) {
                moved = true;
                let seg = &out[..n];
                let seq = word(seg, 4);
                let len = crate::common::text_len(seg);
                if len > 0 && first_sends.insert(seq) {
                    let k = first_sends.len();
                    if (40..=80).contains(&k) && k % 2 == 0 {
                        continue;
                    }
                }
                let next = b.rows[0].incarnation.recv.next;
                let at = next + u64::from(seq.wrapping_sub(next as u32));
                let _ = b.take(&up(), seg, Syns::Taken, now);
                let early = &b.rows[0].early;
                let kept = early.rows[..early.len]
                    .iter()
                    .any(|r| r.start <= at && at < r.end);
                if len > 0 && at > next && at < next + 65536 && !kept {
                    assert_eq!(early.len, 4, "a segment is refused only at the cap");
                    refused += 1;
                }
            }
            while let Some((n, _)) = crate::common::pull(&mut b, &mut out, now) {
                moved = true;
                let _ = a.take(&down(), &out[..n], Syns::Taken, now);
            }
        }
        let (x, y) = b.rows[0].readable();
        let read = x.len() + y.len();
        got.extend_from_slice(x);
        got.extend_from_slice(y);
        b.rows[0].consume(read);
        if got.len() == data.len() {
            break;
        }
        now += 10;
    }
    assert!(refused > 0, "B refused segments past its cap");
    assert_eq!(got.len(), data.len(), "every octet arrives");
    assert!(got == data, "the stream is whole and in order");
}

/// Text that does not reach RCV.NXT in order on a row with a FIN kept ahead
/// of it: out-of-order text below the FIN is held and the FIN stays kept with
/// its run; out-of-order text at or past the FIN is not held (held text stops
/// at the FIN, RFC 9293 section 3.10.7.4) and the FIN stays; text all below
/// RCV.NXT only owes an ACK. RCV.NXT never moves and no FIN is taken.
#[test]
fn text_off_rcv_nxt_keeps_a_kept_fin() {
    let (mut a, mut b) = pair(made(4096, 4096, 8, 1), made(4096, 4096, 8, 2), false);
    let segs = small_segments(&mut a, &mut b, 2);
    let mut out = vec![0u8; 1600];
    a.rows[0].close().unwrap();
    let (n, _) = crate::common::pull(&mut a, &mut out, 2).unwrap();
    let fin = out[..n].to_vec();
    let first = word(&segs[0], 4);
    // [0, 10) in order, then [20, 40) and the FIN at 40 held.
    let _ = b.take(&up(), &text_at(&segs[0], first, 10), Syns::Taken, 3);
    let _ = b.take(&up(), &segs[1], Syns::Taken, 3);
    let _ = b.take(&up(), &fin, Syns::Taken, 3);
    let next = b.rows[0].incarnation.recv.next;
    let kept = b.rows[0].incarnation.recv_cold.early_fin;
    assert_eq!(kept, next + 30, "the FIN at 40 is kept");
    let runs = b.rows[0].early.len;
    // Out of order below the FIN: [12, 15) is held, the FIN stays.
    let _ = b.take(
        &up(),
        &text_at(&segs[0], first.wrapping_add(12), 3),
        Syns::Taken,
        3,
    );
    assert_eq!(b.rows[0].incarnation.recv.next, next);
    assert_eq!(b.rows[0].incarnation.recv_cold.early_fin, kept);
    assert_eq!(b.rows[0].early.len, runs + 1);
    assert!(b.rows[0].incarnation.ack_owed);
    let _ = crate::common::pull(&mut b, &mut out, 3);
    // Out of order at the FIN: [40, 50) is not held, the FIN stays.
    let _ = b.take(
        &up(),
        &text_at(&segs[1], first.wrapping_add(40), 10),
        Syns::Taken,
        3,
    );
    assert_eq!(b.rows[0].incarnation.recv.next, next);
    assert_eq!(b.rows[0].incarnation.recv_cold.early_fin, kept);
    assert_eq!(b.rows[0].early.len, runs + 1);
    assert!(b.rows[0].incarnation.ack_owed);
    let _ = crate::common::pull(&mut b, &mut out, 3);
    // All below RCV.NXT: [0, 10) again only owes an ACK.
    let _ = b.take(&up(), &text_at(&segs[0], first, 10), Syns::Taken, 3);
    assert_eq!(b.rows[0].incarnation.recv.next, next);
    assert_eq!(b.rows[0].incarnation.recv_cold.early_fin, kept);
    assert_eq!(b.rows[0].early.len, runs + 1);
    assert!(b.rows[0].incarnation.ack_owed);
    assert_eq!(b.rows[0].incarnation.state, State::Established);
}

/// RFC 9293 sections 3.10.7.4 and 3.8.6.3: text that reaches a kept FIN on
/// FIN-WAIT-2, or on FIN-WAIT-1 with an ACK that covers our FIN, takes the
/// FIN and enters TIME-WAIT; with an ACK delay the text taken then arms the
/// delayed-ACK timer in TIME-WAIT, and the unacknowledged count is above 0.
#[test]
fn text_joining_a_kept_fin_in_fin_wait_arms_the_ack_timer_in_time_wait() {
    for acked_first in [true, false] {
        let (mut a, mut b) = pair(made(4096, 4096, 8, 1), made(4096, 4096, 8, 2), false);
        let segs = small_segments(&mut a, &mut b, 2);
        let mut out = vec![0u8; 1600];
        let first = word(&segs[0], 4);
        a.rows[0].close().unwrap();
        let (n, _) = crate::common::pull(&mut a, &mut out, 2).unwrap();
        let a_fin = out[..n].to_vec();
        b.rows[0].close().unwrap();
        let (n, _) = crate::common::pull(&mut b, &mut out, 2).unwrap();
        let b_fin = out[..n].to_vec();
        let _ = a.take(&down(), &b_fin, Syns::Taken, 2);
        let (n, _) = crate::common::pull(&mut a, &mut out, 2).unwrap();
        let a_ack = out[..n].to_vec();
        if acked_first {
            let _ = b.take(&up(), &a_ack, Syns::Taken, 3);
            assert_eq!(b.rows[0].incarnation.state, State::FinWait2);
        }
        let _ = b.take(&up(), &segs[1], Syns::Taken, 3);
        let _ = b.take(&up(), &a_fin, Syns::Taken, 3);
        let next = b.rows[0].incarnation.recv.next;
        assert_eq!(
            b.rows[0].incarnation.recv_cold.early_fin,
            next + 40,
            "the FIN at 40 is kept"
        );
        while crate::common::pull(&mut b, &mut out, 3).is_some() {}
        if !acked_first {
            assert_eq!(b.rows[0].incarnation.state, State::FinWait1);
        }
        assert_eq!(b.rows[0].incarnation.timers.ack, fictionet_layer_tcp::FAR);
        b.rows[0].settings.ack_delay_ms = 40;
        // [0, 20) joins the held [20, 40) and the FIN; on FIN-WAIT-1 its ACK covers our FIN.
        let _ = b.take(&up(), &text_at(&a_ack, first, 20), Syns::Taken, 4);
        assert_eq!(b.rows[0].incarnation.state, State::TimeWait);
        assert_eq!(b.rows[0].incarnation.recv.next, next + 41);
        assert_ne!(b.rows[0].incarnation.timers.ack, fictionet_layer_tcp::FAR);
        assert!(b.rows[0].incarnation.recv.unacknowledged > 0);
    }
}

/// RFC 9293 section 3.10.7.4: a FIN exactly at the right window edge is
/// outside the window, so it is not acceptable and not kept with the held
/// text that ends there; once the window opens, text past that point is
/// taken.
#[test]
fn a_fin_at_the_right_window_edge_is_not_kept() {
    let (mut a, mut b) = pair(made(4096, 4096, 8, 1), made(4096, 4096, 8, 2), false);
    let segs = small_segments(&mut a, &mut b, 1);
    let first = word(&segs[0], 4);
    let room = (b.rows[0].incarnation.recv.edge - b.rows[0].incarnation.recv.next) as u32;
    assert!(room > 20);
    // Held text [20, room) with a FIN at room, the right window edge.
    let mut held = text_at(&segs[0], first.wrapping_add(20), (room - 20) as usize);
    held[13] |= 1;
    let sum = checksum_up(&held);
    held[16..18].copy_from_slice(&sum.to_be_bytes());
    let _ = b.take(&up(), &held, Syns::Taken, 3);
    assert_eq!(
        b.rows[0].incarnation.recv_cold.early_fin,
        fictionet_layer_tcp::FAR,
        "a FIN at the window edge is not kept"
    );
    // [0, 20) fills the gap; the window is now closed.
    let _ = b.take(&up(), &text_at(&segs[0], first, 20), Syns::Taken, 3);
    assert_eq!(b.rows[0].recv_buffer.len, room as usize);
    assert_eq!(b.rows[0].incarnation.state, State::Established);
    // The application reads it all and the window opens.
    b.rows[0].consume(room as usize);
    let mut out = vec![0u8; 1600];
    while crate::common::pull(&mut b, &mut out, 4).is_some() {}
    let _ = b.take(
        &up(),
        &text_at(&segs[0], first.wrapping_add(room), 10),
        Syns::Taken,
        5,
    );
    assert_eq!(b.rows[0].recv_buffer.len, 10, "text past the edge is taken");
    assert_eq!(b.rows[0].incarnation.state, State::Established);
}

/// `a` closes first and ends in TIME-WAIT; both sides agreed ECN.
fn time_wait_pair(seed: u32) -> (Host, Host) {
    let (mut a, mut b) = pair(
        made(4096, 4096, 8, seed),
        made(4096, 4096, 8, seed + 1),
        true,
    );
    a.rows[0].close().unwrap();
    settle(&mut a, &mut b, 2);
    b.rows[0].close().unwrap();
    settle(&mut a, &mut b, 2);
    assert_eq!(a.rows[0].incarnation.state, State::TimeWait);
    assert!(matches!(a.rows[0].incarnation.agreed.ecn, Ecn::On));
    assert!(!a.rows[0].incarnation.ecn.ece_owed);
    assert!(!a.rows[0].incarnation.ack_owed);
    (a, b)
}

/// A segment from `b` to the TIME-WAIT row of `a`.
fn to_time_wait(a: &Host, sequence: u32, flags: u8) -> Vec<u8> {
    let outgoing = segment::Outgoing {
        source_port: 80,
        destination_port: 20000,
        sequence,
        acknowledgment: a.rows[0].incarnation.send.una as u32,
        flags,
        window: 1024,
        urgent: 0,
        options: segment::Summary::absent(),
    };
    let header = segment::header_len(&down(), &outgoing, 0, 0).unwrap();
    let mut bytes = vec![0; header];
    assert!(segment::write(&down(), &outgoing, &[], header, &mut bytes));
    bytes
}

/// RFC 3168 section 6.1.3 echoes CE only on a packet the receiver accepts:
/// in TIME-WAIT, CE on the zero-length ACK the zero-window allowance passes
/// outside the window, or on a segment without ACK, sets no ECN-Echo.
#[test]
fn ce_on_a_time_wait_segment_that_is_not_accepted_is_ignored() {
    let (mut a, _) = time_wait_pair(71);
    let next = a.rows[0].incarnation.recv.next as u32;
    a.rows[0].incarnation.recv.edge = a.rows[0].incarnation.recv.next;
    let allowed = to_time_wait(&a, next.wrapping_add(1), fictionet_layer_tcp::ACK);
    a.take_with_ce(&down(), &allowed, Syns::Taken, true, 3);
    assert_eq!(a.rows[0].incarnation.state, State::TimeWait);
    assert!(
        !a.rows[0].incarnation.ecn.ece_owed,
        "CE on an out-of-window segment in TIME-WAIT must not turn ECE on"
    );
    let bare = to_time_wait(&a, next, 0);
    a.take_with_ce(&down(), &bare, Syns::Taken, true, 3);
    assert_eq!(a.rows[0].incarnation.state, State::TimeWait);
    assert!(
        !a.rows[0].incarnation.ecn.ece_owed,
        "CE on a TIME-WAIT segment without ACK must not turn ECE on"
    );
    let acceptable = to_time_wait(&a, next, fictionet_layer_tcp::ACK);
    a.take_with_ce(&down(), &acceptable, Syns::Taken, true, 3);
    assert!(
        a.rows[0].incarnation.ecn.ece_owed,
        "CE on the acceptable ACK must be echoed"
    );
}

/// RFC 9293 section 3.10.7.4: an unacceptable segment is acknowledged. In
/// TIME-WAIT with a zero receive window, the zero-length ACK the allowance
/// passes at RCV.NXT + 1 is outside the window and owes an ACK.
#[test]
fn zero_length_ack_outside_a_zero_time_wait_window_owes_ack() {
    let (mut a, _) = time_wait_pair(73);
    let next = a.rows[0].incarnation.recv.next;
    a.rows[0].incarnation.recv.edge = next;
    let mut out = vec![0u8; 1600];
    let at_next = to_time_wait(&a, next as u32, fictionet_layer_tcp::ACK);
    a.take(&down(), &at_next, Syns::Taken, 3);
    assert!(!a.rows[0].incarnation.ack_owed);
    assert!(crate::common::pull(&mut a, &mut out, 3).is_none());

    let past = to_time_wait(&a, (next as u32).wrapping_add(1), fictionet_layer_tcp::ACK);
    a.take(&down(), &past, Syns::Taken, 4);
    assert_eq!(a.rows[0].incarnation.state, State::TimeWait);
    let (len, _) =
        crate::common::pull(&mut a, &mut out, 4).expect("ACK for the outside-window segment");
    let decoded = segment::decode(&up(), &out[..len]).expect("valid ACK");
    assert_eq!(
        decoded.fields.flags & fictionet_layer_tcp::ACK,
        fictionet_layer_tcp::ACK
    );
    assert_eq!(decoded.fields.acknowledgment, next as u32);
}
