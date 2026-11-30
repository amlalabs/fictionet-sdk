//! Reachability of the scaffold case `est_old_moved` (ESTABLISHED, no
//! retained FIN, accept, SEG.ACK < SND.UNA, the ACK check changes recovery
//! or the episode's round count `ep_seg_sent`). In fast recovery with SACK,
//! `ingest_sack_blocks` runs on every ACK with SACK blocks, old ones
//! included, and ends the round (`ep_round_check`: `ep_seg_sent := 0`) when
//! a block covers the round's last segment or a smoothed RTT has passed.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

mod witness_common;

use fictionet_layer_tcp::{Recovery, Stamps, State, Syns, wire};
use fictionet_proto_tcp::segment::{self, Outgoing, Permitted, SackBlock, Summary, Timestamps};
use witness_common::*;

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
    let _ = a.take(&B_TO_A, seg, Syns::Taken, t);
}

/// One option set: `Some` when the case is reached.
fn run(o: Opts) -> Option<String> {
    if !o.sack {
        return None;
    }
    let (mut a, mut b) = pair(o, 3000);
    let data = vec![1u8; 30000];
    let mut at = 0;
    let mut t = 2;
    while at < data.len() {
        at += a.rows[0].send(&data[at..]).unwrap();
        settle(&mut a, &mut b, t);
        let n = b.rows[0].receive_queue();
        b.rows[0].consume(n);
        settle(&mut a, &mut b, t);
        t += 1;
    }
    let mss = a.rows[0].incarnation.congestion.mss;
    let segs = 8u64;
    let more = vec![5u8; (segs * mss) as usize];
    assert_eq!(a.rows[0].send(&more).unwrap(), more.len());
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
        eprintln!("{o:?}: not fast");
        return None;
    }
    let _ = drain(&mut a, t);
    let before = a.rows[0].incarnation;
    if before.congestion.recovery != Recovery::Fast || before.send_cold.ep_seg_sent == 0 {
        eprintln!(
            "{o:?}: before {:?} sent {}",
            before.congestion.recovery, before.send_cold.ep_seg_sent
        );
        return None;
    }
    // The old ACK (SEG.ACK < SND.UNA), with text at RCV.NXT, a SACK block
    // over the rest, a smoothed RTT later.
    let later = t + 3;
    let old = before.send.una - 1;
    let seg = from_b(
        &a,
        before.recv.next,
        old,
        &[(before.send.una + mss, before.send.max)],
        &[7u8; 10],
    );
    give(&mut a, &seg, later);
    let after = a.rows[0].incarnation;
    let l = format!("{o:?}");
    assert_eq!(after.state, State::Established, "{l}: state");
    assert_eq!(
        after.recv.next,
        before.recv.next + 10,
        "{l}: text taken (accept)"
    );
    assert_eq!(after.send.una, before.send.una, "{l}: SND.UNA kept");
    assert_eq!(
        after.congestion.recovery, before.congestion.recovery,
        "{l}: recovery kept"
    );
    if after.send_cold.ep_seg_sent == before.send_cold.ep_seg_sent {
        eprintln!("{o:?}: kept {}", after.send_cold.ep_seg_sent);
        return None;
    }
    Some(l)
}

#[test]
fn est_old_moved_is_reached() {
    let mut n = 0;
    for o in Opts::all() {
        if let Some(l) = run(o) {
            eprintln!("reached: {l}");
            n += 1;
        }
    }
    assert!(n > 0, "no run reaches est_old_moved");
}
