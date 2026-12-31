//! Reachability of the retained-FIN quiet arm's new case (`hbq` widened):
//! ESTABLISHED with a retained FIN (`KeptFin`), accept, SEG.ACK = SND.UNA,
//! no text (`TailGeometry` is `KeptFinEmpty`),
//! not the third duplicate ACK, recovery kept, the round count
//! `ep_seg_sent` changed): in fast recovery a duplicate ACK runs
//! `ep_round_check(false)` (`duplicate`), which ends the round once a
//! smoothed RTT has passed under SACK repair; an ACK with SACK blocks ends it
//! in `ingest_sack_blocks` when a block covers the round's last segment.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use crate::common;

use common::*;
use fictionet_layer_tcp::{Recovery, Stamps, State, Syns, wire};
use fictionet_proto_tcp::segment::{self, Outgoing, Permitted, SackBlock, Summary, Timestamps};

fn from_b(a: &Host, seq: u64, ack: u64, sack: &[(u64, u64)], text: &[u8]) -> Vec<u8> {
    let r = &a.rows[0].incarnation;
    let mut options = Summary::absent();
    if matches!(r.agreed.stamps, Stamps::On) {
        options.timestamps = Some(Timestamps {
            value: r.ts_recent,
            echo: a.rows[0].tx_tsval(),
        });
    }
    options.sack_permitted = Permitted::No;
    for (i, &(l, rr)) in sack.iter().enumerate() {
        options.sack[i] = SackBlock {
            left: wire(l),
            right: wire(rr),
        };
    }
    options.sack_len = sack.len() as u8;
    let out = Outgoing {
        source_port: r.ends.remote_port,
        destination_port: r.ends.local_port,
        sequence: wire(seq),
        acknowledgment: wire(ack),
        flags: F_ACK,
        window: r.last_rx_ack_window,
        urgent: 0,
        options,
    };
    let header = segment::encode(&B_TO_A, &out, &[]).expect("fits");
    let h = header.bytes[..header.len as usize].to_vec();
    if text.is_empty() {
        h
    } else {
        text_at(&B_TO_A, &h, wire(seq), text)
    }
}

fn give(a: &mut Host, seg: &[u8], t: u64) {
    let _ = a.take(&B_TO_A, seg, Syns::Taken, 0, t, 0);
}

/// One option set and one arrival: `Some` when the case is reached.
/// `blocks`: the same ACK carries a SACK block over the rest of the flight.
fn run(o: Opts, blocks: bool, delay: u64) -> Option<String> {
    if !o.sack {
        return None;
    }
    let (mut a, mut b) = pair(o, 3000);
    let data = vec![1u8; 30000];
    let mut at = 0;
    let mut t = 2;
    while at < data.len() {
        at += row_send(&mut a, 0, &data[at..]).unwrap();
        settle(&mut a, &mut b, t);
        let n = b.rows[0].recv_buffer.len;
        b.rows[0].consume(n);
        settle(&mut a, &mut b, t);
        t += 1;
    }
    // A FIN from B beyond a gap: the row keeps it (`KeptFin`).
    {
        let r = a.rows[0].incarnation;
        let gap = 100u64;
        let mut seg = from_b(&a, r.recv.next + gap, r.send.una, &[], &[7u8; 50]);
        seg = with_flags(&B_TO_A, &seg, F_FIN, 0);
        give(&mut a, &seg, t);
        let _ = drain(&mut a, t);
    }
    let mss = a.rows[0].incarnation.congestion.mss;
    let segs = 8u64;
    let more = vec![5u8; (segs * mss) as usize];
    assert_eq!(row_send(&mut a, 0, &more).unwrap(), more.len());
    let _ = drain(&mut a, t);
    // Fast recovery by SACKed duplicates: the first segment lost.
    let una0 = a.rows[0].incarnation.send.una;
    for k in 1..=3u64 {
        let r = a.rows[0].incarnation;
        let seg = from_b(
            &a,
            r.recv.next,
            una0,
            &[(una0 + mss, una0 + (k + 1) * mss)],
            &[],
        );
        give(&mut a, &seg, t);
    }
    if a.rows[0].incarnation.congestion.recovery != Recovery::Fast {
        return None;
    }
    let _ = drain(&mut a, t);
    let before = a.rows[0].incarnation;
    if before.congestion.recovery != Recovery::Fast || before.send_cold.ep_seg_sent == 0 {
        return None;
    }
    let fin = before.recv_cold.early_fin;
    if before.recv.fin || !(before.recv.next <= fin && fin < before.recv.edge) {
        return None;
    }
    // The same ACK (SEG.ACK = SND.UNA), no text, the last window heard.
    let sack: Vec<(u64, u64)> = if blocks {
        vec![(before.send.una + mss, before.send.max)]
    } else {
        vec![]
    };
    let seg = from_b(&a, before.recv.next, before.send.una, &sack, &[]);
    give(&mut a, &seg, t + delay);
    let after = a.rows[0].incarnation;
    let l = format!("{o:?} blocks {blocks} delay {delay}");
    assert_eq!(after.state, State::Established, "{l}: state");
    assert_eq!(after.recv.next, before.recv.next, "{l}: no text");
    assert_eq!(after.send.una, before.send.una, "{l}: SND.UNA kept");
    assert_eq!(
        after.congestion.recovery, before.congestion.recovery,
        "{l}: recovery kept"
    );
    if after.send_cold.ep_seg_sent == before.send_cold.ep_seg_sent {
        return None;
    }
    // The round ends only to zero, with SACK agreed.
    assert_eq!(after.send_cold.ep_seg_sent, 0, "{l}: round ended");
    assert_eq!(after.recv_cold.early_fin, fin, "{l}: FIN still kept");
    Some(l)
}

fn reached(blocks: bool) -> usize {
    let mut n = 0;
    for o in Opts::all() {
        for delay in [3u64, 20, 200] {
            if let Some(l) = run(o, blocks, delay) {
                eprintln!("reached: {l}");
                n += 1;
                break;
            }
        }
    }
    n
}

#[test]
fn kept_fin_same_moved_round_by_time_is_reached() {
    assert!(
        reached(false) > 0,
        "no duplicate ACK ends the round by time"
    );
}

#[test]
fn kept_fin_same_moved_round_by_block_is_reached() {
    assert!(reached(true) > 0, "no SACK block ends the round");
}
