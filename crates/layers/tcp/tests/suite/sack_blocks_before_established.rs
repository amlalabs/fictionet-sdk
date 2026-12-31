//! SACK blocks sent before our SYN is acknowledged. `SendRules` first
//! allowed SACK blocks only when `established` held (the peer's SYN processed
//! and our SYN acknowledged); the clause now reads `synced` (the peer's SYN
//! processed). `SackFullOk` reads `synced` the same way, which asks a SACK
//! option of every ACK sent in SYN-RECEIVED with octets held above it;
//! `syn_received_holds_no_run` checks that no such ACK exists.
//!
//! * `fin_wait_1_ooo_text`: a passive row, SACK permitted at the handshake,
//!   closed in SYN-RECEIVED (FIN-WAIT-1, SND.UNA = ISS), refuses out-of-order
//!   text with SEG.ACK = ISS, and takes it with SEG.ACK = ISS + 1; then the
//!   RTO.
//! * `syn_received_ooo_text`: the same row in SYN-RECEIVED, no CLOSE.
//! * `closing_ooo_text`: the FIN-WAIT-1 row above with a run held
//!   takes the peer's FIN at RCV.NXT.
//! * `syn_received_holds_no_run`: a passive row in SYN-RECEIVED, SACK
//!   permitted, takes a SYN carrying text, text above RCV.NXT without ACK and
//!   a segment outside the window; it holds no run and sends no SACK block.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use crate::common;
use crate::common::Opens;

use common::*;
use fictionet_layer_tcp::{Bound, Ends, Sack, State, Syns};
use fictionet_proto_tcp::segment::{self, Outgoing, Permitted, Summary};

const A_ENDS: Ends = Ends {
    network: A_TO_B,
    local_port: 10000,
    remote_port: 80,
};

/// Each segment sent: its flags and its SACK blocks.
type Shown = Vec<(u8, Vec<(u32, u32)>)>;

/// Prints every segment and returns, for each, its flags and SACK blocks.
fn show(tag: &str, out: &[Vec<u8>]) -> Shown {
    out.iter()
        .map(|s| {
            let d = segment::decode(&B_TO_A, s).expect("B's own segment decodes");
            let blocks: Vec<(u32, u32)> = d.options.sack[..d.options.sack_len as usize]
                .iter()
                .map(|b| (b.left, b.right))
                .collect();
            println!(
                "{tag}: flags={:#04x} seq={} ack={} text={} sack={:?}",
                flags_of(s),
                seq_of(s),
                ack_of(s),
                text_len(s),
                blocks
            );
            (flags_of(s), blocks)
        })
        .collect()
}

fn row(h: &Host, tag: &str) {
    let r = h.rows[0].incarnation;
    println!(
        "{tag}: state={:?} snd.una={} snd.nxt={} snd.max={} iss={} rcv.next={} early.len={} sack={:?}",
        r.state,
        r.send.una,
        r.send.next,
        r.send.max,
        r.send.iss,
        r.recv.next,
        h.rows[0].early.len,
        r.agreed.sack
    );
}

fn text_from_a(seq: u32, ack: u32, flags: u8, text: &[u8]) -> Vec<u8> {
    let out = Outgoing {
        source_port: 10000,
        destination_port: 80,
        sequence: seq,
        acknowledgment: ack,
        flags,
        window: 65535,
        urgent: 0,
        options: Summary::absent(),
    };
    let header = segment::encode(&A_TO_B, &out, text).expect("fits");
    let mut seg = header.bytes[..header.len as usize].to_vec();
    seg.extend_from_slice(text);
    seg
}

/// B in SYN-RECEIVED with SACK agreed; returns B, ISS (wire) and RCV.NXT (wire).
fn syn_received(seed: u32) -> (Host, u32, u32) {
    let mut a = made(65536, seed);
    let mut b = made(65536, seed + 1);
    b.listen(0, 80, Bound::Any).unwrap();
    a.connect(0, A_ENDS, 1).unwrap();
    let syn_a = drain(&mut a, 1);
    assert_eq!(syn_a.len(), 1);
    let _ = b.take(&A_TO_B, &syn_a[0], Syns::Taken, 0, 1, 0);
    assert_eq!(b.rows[0].incarnation.state, State::SynReceived);
    assert_eq!(
        b.rows[0].incarnation.agreed.sack,
        Sack::On,
        "SACK permitted"
    );
    let first = drain(&mut b, 1);
    show("syn-ack", &first);
    assert_eq!(first.len(), 1);
    (b, seq_of(&first[0]), ack_of(&first[0]))
}

/// B closed in SYN-RECEIVED (FIN-WAIT-1), then out-of-order text at
/// RCV.NXT+10: held only when its ACK covers our SYN.
fn fw1_after_text(seed: u32, covers_syn: bool) -> (Host, u32, u32, Shown) {
    let (mut b, iss, rcv_nxt) = syn_received(seed);
    b.rows[0].close().unwrap();
    let fin = drain(&mut b, 1);
    show("fin", &fin);
    row(&b, "after close");
    assert_eq!(b.rows[0].incarnation.state, State::FinWait1);
    let ack = iss.wrapping_add(u32::from(covers_syn));
    let seg = text_from_a(rcv_nxt.wrapping_add(10), ack, F_ACK, &[7u8; 5]);
    let _ = b.take(&A_TO_B, &seg, Syns::Taken, 0, 1, 0);
    row(&b, "after ooo text");
    let r = b.rows[0].incarnation;
    assert_eq!(r.state, State::FinWait1);
    assert_eq!(r.send.una, r.send.iss + u64::from(covers_syn));
    assert_eq!(b.rows[0].early.len > 0, covers_syn, "a run is held");
    let out = drain(&mut b, 1);
    let shown = show("answer", &out);
    (b, iss, rcv_nxt, shown)
}

#[test]
fn fin_wait_1_ooo_text() {
    // Text whose ACK does not cover our SYN is refused: no block to send.
    let (mut b, _, _, answer) = fw1_after_text(61, false);
    let rto_at = b.rows[0].incarnation.timers.retransmit;
    let rto = show("rto", &drain(&mut b, rto_at));
    assert!(answer.iter().chain(&rto).all(|(_, bl)| bl.is_empty()));

    let (mut b, _iss, rcv_nxt, answer) = fw1_after_text(61, true);
    let mut sacked = answer.iter().any(|(_, bl)| !bl.is_empty());
    // The retransmission timer.
    let rto_at = b.rows[0].incarnation.timers.retransmit;
    let out = drain(&mut b, rto_at);
    row(&b, "after rto");
    let shown = show("rto", &out);
    sacked |= shown.iter().any(|(_, bl)| !bl.is_empty());
    for (flags, blocks) in answer.iter().chain(shown.iter()) {
        if !blocks.is_empty() {
            assert_eq!(flags & F_SYN, 0);
            assert_eq!(
                blocks[0],
                (rcv_nxt.wrapping_add(10), rcv_nxt.wrapping_add(15))
            );
        }
    }
    assert!(sacked, "SACK blocks go out in FIN-WAIT-1");
}

#[test]
fn syn_received_ooo_text() {
    let (mut b, iss, rcv_nxt) = syn_received(63);
    let seg = text_from_a(rcv_nxt.wrapping_add(10), iss, F_ACK, &[7u8; 5]);
    let _ = b.take(&A_TO_B, &seg, Syns::Taken, 0, 1, 0);
    row(&b, "after ooo text");
    let out = drain(&mut b, 1);
    let shown = show("answer", &out);
    let sacked = shown.iter().any(|(_, bl)| !bl.is_empty());
    println!("SACK blocks sent from SYN-RECEIVED: {sacked}");
    assert!(!sacked);
    assert_eq!(
        b.rows[0].early.len, 0,
        "SEG.ACK = ISS draws a reset; no run held"
    );
}

#[test]
fn closing_ooo_text() {
    let (mut b, iss, rcv_nxt, _) = fw1_after_text(65, true);
    let fin = text_from_a(rcv_nxt, iss.wrapping_add(1), F_ACK | F_FIN, &[]);
    let _ = b.take(&A_TO_B, &fin, Syns::Taken, 0, 1, 0);
    row(&b, "after peer fin");
    assert_eq!(b.rows[0].incarnation.state, State::Closing);
    assert_eq!(b.rows[0].early.len, 0, "the run past the FIN is dropped");
    let out = drain(&mut b, 1);
    let mut shown = show("answer", &out);
    let rto_at = b.rows[0].incarnation.timers.retransmit;
    let out = drain(&mut b, rto_at);
    row(&b, "after rto");
    shown.extend(show("rto", &out));
    let sacked = shown.iter().any(|(_, bl)| !bl.is_empty());
    println!(
        "SACK blocks sent after the peer's FIN ({:?}): {sacked}",
        b.rows[0].incarnation.state
    );
    assert!(!sacked);
}

#[test]
fn syn_received_holds_no_run() {
    let mut b = made(65536, 67);
    b.listen(0, 80, Bound::Any).unwrap();
    let mut options = Summary::absent();
    options.sack_permitted = Permitted::Yes;
    let syn = Outgoing {
        source_port: 10000,
        destination_port: 80,
        sequence: 1000,
        acknowledgment: 0,
        flags: F_SYN,
        window: 65535,
        urgent: 0,
        options,
    };
    let header = segment::encode(&A_TO_B, &syn, &[7u8; 5]).expect("fits");
    let mut seg = header.bytes[..header.len as usize].to_vec();
    seg.extend_from_slice(&[7u8; 5]);
    let _ = b.take(&A_TO_B, &seg, Syns::Taken, 0, 1, 0);
    row(&b, "after syn with text");
    assert_eq!(b.rows[0].incarnation.state, State::SynReceived);
    assert_eq!(
        b.rows[0].incarnation.agreed.sack,
        Sack::On,
        "SACK permitted"
    );
    assert_eq!(b.rows[0].early.len, 0, "text on the SYN is not held");
    let first = drain(&mut b, 1);
    let mut shown = show("syn-ack", &first);
    assert_eq!(first.len(), 1);
    let iss = seq_of(&first[0]);
    // Text above RCV.NXT without ACK, then a segment outside the window.
    let rcv_nxt = 1001u32;
    for seg in [
        text_from_a(rcv_nxt.wrapping_add(10), 0, 0, &[7u8; 5]),
        text_from_a(
            rcv_nxt.wrapping_add(1 << 30),
            iss.wrapping_add(1),
            F_ACK,
            &[7u8; 5],
        ),
    ] {
        let _ = b.take(&A_TO_B, &seg, Syns::Taken, 0, 1, 0);
        row(&b, "after arrival");
        assert_eq!(b.rows[0].incarnation.state, State::SynReceived);
        assert_eq!(b.rows[0].early.len, 0, "SYN-RECEIVED holds no run");
        shown.extend(show("answer", &drain(&mut b, 1)));
    }
    for (flags, blocks) in &shown {
        assert!(
            blocks.is_empty(),
            "no SACK block from SYN-RECEIVED ({flags:#04x})"
        );
    }
}
