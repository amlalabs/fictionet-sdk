//! Witnesses for `peerFin_fw1_iss_ack`, `synRecv_go_cong_sync` (FIN-WAIT-1 at SND.UNA = ISS)
//! and `arrive_ack_with_karn_kept_syn`: a passive row closed in SYN-RECEIVED sends our FIN
//! (FIN-WAIT-1, SND.UNA = ISS, SND.MAX = ISS + 2), and the peer's
//! <SEQ=IRS+1><ACK=ISS+1 or ISS+2><CTL=FIN,ACK> acknowledges our SYN (RFC 9293 3.10.7.4).
//! The ACK check takes no SACK entry: SMSS kept, no duplicate ACK counted, no fast recovery,
//! no previous loss window, `recover` kept (also after an RTO in FIN-WAIT-1, where
//! `recover` = ISS + 1 and SND.UNA = ISS + 1 stays below the RecoveryPoint ISS + 2), the ACK
//! window recorded; a Karn marker over our FIN alone (SEQ = ISS + 2) stays active when the
//! ACK covers only our SYN (RFC 6298 section 3).
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_interface_streams::tcp::{TcpBound, TcpHostAnswer, TcpHostCall, TcpName};
use fictionet_layer_tcp::{
    Arenas, Config, Conn, Memory, NO_RESET, Owed, RESETS, Recovery, Run, State, Syns, Tcp, layout,
    runs_for,
};
use fictionet_proto_tcp::segment::{self, Decoded, Network, Outgoing, Summary};

struct Heap;

impl Memory for Heap {
    type Buffer = Vec<u8>;
    type Runs = Vec<Run>;
    type Listeners = [fictionet_layer_tcp::Listener; fictionet_layer_tcp::LISTENERS];
    type Rows = Vec<Conn<Vec<u8>, Vec<Run>>>;
    type Owed = Vec<Owed>;
}

type Host = Tcp<Heap>;

const A: u32 = 0x0a00_0001;
const A_TO_B: Network = Network::V4 {
    source: A,
    destination: 0x0a00_0002,
};

const F_FIN: u8 = 0x01;
const F_SYN: u8 = 0x02;
const F_ACK: u8 = 0x10;

const IRS: u32 = 7000;

fn made() -> Host {
    let config = Config {
        connections: 1,
        receive_bytes: 2048,
        send_bytes: 2048,
        runs: runs_for(2048),
        resets: RESETS,
        early_runs: fictionet_layer_tcp::EARLY_RUNS,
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
    key[..4].copy_from_slice(&9u32.to_le_bytes());
    Tcp::new(&config, arenas, key).expect("the arenas fit the layout")
}

fn from_a(seq: u32, ack: u32, flags: u8) -> Vec<u8> {
    from_a_window(seq, ack, flags, 65535)
}

fn from_a_window(seq: u32, ack: u32, flags: u8, window: u16) -> Vec<u8> {
    from_a_options(seq, ack, flags, window, Summary::absent())
}

fn from_a_options(seq: u32, ack: u32, flags: u8, window: u16, options: Summary) -> Vec<u8> {
    let out = Outgoing {
        source_port: 10000,
        destination_port: 80,
        sequence: seq,
        acknowledgment: ack,
        flags,
        window,
        urgent: 0,
        options,
    };
    let header = segment::encode(&A_TO_B, &out, &[]).expect("fits");
    header.bytes[..header.len as usize].to_vec()
}

/// Every segment the host sends at `now`, pulled with the corpus' buffer.
fn drain(h: &mut Host, now: u64) -> Vec<Decoded> {
    let mut out = vec![0u8; 1600];
    let mut got = Vec::new();
    while let Some((n, net)) = h.pull(&mut out, now) {
        got.push(segment::decode(&net, &out[..n]).expect("own segment decodes"));
        assert!(got.len() < 16, "the host keeps sending");
    }
    got
}

fn flags(d: &Decoded) -> u8 {
    d.fields.flags & (F_FIN | F_SYN | F_ACK)
}

/// Passive OPEN, the peer's SYN, our SYN,ACK; `resend_syn_ack` lets the SYN,ACK time out once
/// (so the Karn marker is off when our FIN goes); then CLOSE sends our FIN (FIN-WAIT-1).
/// Returns the host, ISS and the time of CLOSE.
fn fin_wait_1_at_iss(resend_syn_ack: bool) -> (Host, u32, u64) {
    let mut b = made();
    let mut out = [0u8; 0];
    let name = match b.host_call(
        0,
        TcpHostCall::OpenPassive {
            row: 0,
            local_port: 80,
            bound: TcpBound::Any,
        },
        &[],
        &mut out,
    ) {
        TcpHostAnswer::Named(n) => n,
        other => panic!("passive OPEN answered {other:?}"),
    };
    let _ = b.take(&A_TO_B, &from_a(IRS, 0, F_SYN), Syns::Taken, 0);
    let got = drain(&mut b, 0);
    assert_eq!(flags(&got[0]), F_SYN | F_ACK);
    let iss = got[0].fields.sequence;
    let mut now = 10;
    if resend_syn_ack {
        let rto_at = b.rows[0].incarnation.timers.retransmit;
        let got = drain(&mut b, rto_at);
        assert!(got.iter().any(|d| flags(d) & F_SYN != 0), "SYN,ACK again");
        now = rto_at + 10;
    }
    assert_eq!(b.rows[0].incarnation.state, State::SynReceived);
    let answer = b.host_call(
        now,
        TcpHostCall::Close {
            name: TcpName {
                row: name.row,
                generation: name.generation,
            },
        },
        &[],
        &mut out,
    );
    assert!(matches!(answer, TcpHostAnswer::Taken), "{answer:?}");
    let got = drain(&mut b, now);
    assert!(got.iter().any(|d| flags(d) == F_FIN | F_ACK));
    let row = &b.rows[0].incarnation;
    assert_eq!(row.state, State::FinWait1);
    assert_eq!(row.send.una, row.send.iss);
    assert_eq!(row.send.max, row.send.iss + 2);
    (b, iss, now)
}

/// The ACK of our SYN in FIN-WAIT-1 at `at` with SEG.ACK = `ack`, the peer's FIN on it:
/// checks the congestion state `peerFin_fw1_iss_ack` and `synRecv_go_cong_sync` read.
fn ack_of_syn_keeps_congestion(b: &mut Host, iss: u32, ack: u32, at: u64) {
    let before = b.rows[0].incarnation.congestion;
    let before_prev = b.rows[0].incarnation.send_cold.prev_loss_end;
    assert_ne!(before.recovery, Recovery::Fast);
    assert_eq!(before_prev, 0);
    let _ = b.take(
        &A_TO_B,
        &from_a_window(IRS + 1, ack, F_FIN | F_ACK, 4000),
        Syns::Taken,
        at,
    );
    let row = &b.rows[0].incarnation;
    assert_eq!(
        row.send.una,
        row.send.iss + u64::from(ack.wrapping_sub(iss))
    );
    assert_ne!(row.congestion.recovery, Recovery::Fast, "no SACK entry");
    assert_eq!(row.congestion.duplicate_acks, 0);
    assert_eq!(row.congestion.mss, before.mss);
    assert_eq!(row.congestion.recover, before.recover, "recover kept");
    assert_eq!(row.send_cold.prev_loss_end, 0);
    assert!(row.has_rx_ack_window);
    assert_eq!(row.last_rx_ack_window, 4000);
}

#[test]
fn ack_of_syn_alone_in_fin_wait_1_keeps_congestion() {
    let (mut b, iss, now) = fin_wait_1_at_iss(false);
    ack_of_syn_keeps_congestion(&mut b, iss, iss.wrapping_add(1), now + 10);
    assert_eq!(b.rows[0].incarnation.state, State::Closing);
    assert!(b.rows[0].incarnation.send.una < b.rows[0].incarnation.send.max);
}

#[test]
fn ack_of_syn_and_fin_in_fin_wait_1_keeps_congestion() {
    let (mut b, iss, now) = fin_wait_1_at_iss(false);
    ack_of_syn_keeps_congestion(&mut b, iss, iss.wrapping_add(2), now + 10);
    assert_eq!(b.rows[0].incarnation.state, State::TimeWait);
}

/// An RTO in FIN-WAIT-1 sets `recover` to SND.MAX - 1 = ISS + 1 (RecoveryPoint ISS + 2); the
/// ACK of our SYN alone leaves SND.UNA = ISS + 1 below it, and `recover` stays.
#[test]
fn ack_of_syn_after_rto_in_fin_wait_1_keeps_recover() {
    let (mut b, iss, _) = fin_wait_1_at_iss(false);
    let rto_at = b.rows[0].incarnation.timers.retransmit;
    let _ = drain(&mut b, rto_at);
    let row = &b.rows[0].incarnation;
    assert_eq!(row.state, State::FinWait1);
    assert_eq!(row.send.una, row.send.iss);
    assert_eq!(
        row.congestion.recover,
        row.send.iss + 1,
        "recover = SND.MAX - 1"
    );
    let _ = drain(&mut b, rto_at + 5);
    ack_of_syn_keeps_congestion(&mut b, iss, iss.wrapping_add(1), rto_at + 10);
    let row = &b.rows[0].incarnation;
    assert_eq!(row.congestion.recover, row.send.iss + 1);
    assert!(
        row.send.una < row.congestion.recover + 1,
        "RecoveryPoint not reached"
    );
}

/// The SYN,ACK went twice, so our FIN starts the Karn timing (SEQ = ISS + 2, Timestamps off);
/// the ACK of our SYN alone does not cover it and the marker stays.
#[test]
fn karn_marker_over_our_fin_stays_on_the_ack_of_our_syn() {
    let (mut b, iss, now) = fin_wait_1_at_iss(true);
    let row = &b.rows[0].incarnation;
    assert!(row.karn.active, "our FIN is timed");
    assert_eq!(row.karn.seq, row.send.iss + 2);
    let _ = b.take(
        &A_TO_B,
        &from_a(IRS + 1, iss.wrapping_add(1), F_FIN | F_ACK),
        Syns::Taken,
        now + 10,
    );
    let row = &b.rows[0].incarnation;
    assert_eq!(row.send.una, row.send.iss + 1);
    assert!(row.karn.active, "the marker stays");
    assert_eq!(row.karn.seq, row.send.iss + 2);
}
