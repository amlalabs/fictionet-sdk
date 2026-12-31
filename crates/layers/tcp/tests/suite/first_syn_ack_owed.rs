//! The row read `TcpLayerTopRowReads.FirstSynAckOwed` on native runs: with
//! our SYN gone and unacknowledged in SYN-RECEIVED, FIN-WAIT-1 or CLOSING and
//! the SYN,ACK for a crossing SYN still owed (no segment sent since the
//! crossing SYN), `send_cold.first_syn_ack` is `Owed`; while it is `Owed` the
//! row is past SYN-SENT and has sent no SYN,ACK.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use crate::common;
use crate::common::Opens;

use common::*;
use fictionet_layer_tcp::{Ends, FirstSynAck, State, Syns};

const A_ENDS: Ends = Ends {
    network: A_TO_B,
    local_port: 10000,
    remote_port: 80,
};

const B_ENDS: Ends = Ends {
    network: B_TO_A,
    local_port: 80,
    remote_port: 10000,
};

/// What the log of row 0 of `a` says, followed by hand: whether the
/// SYN,ACK for a crossing SYN is owed, and whether a SYN,ACK has gone.
struct Log {
    owed: bool,
    sent_syn_ack: bool,
}

impl Log {
    fn check(&self, a: &Host, at: &str) {
        let r = &a.rows[0].incarnation;
        let unacked = matches!(
            r.state,
            State::SynReceived | State::FinWait1 | State::Closing
        ) && r.send.una == r.send.iss
            && r.send.iss < r.send.max;
        if unacked && self.owed {
            assert_eq!(r.send_cold.first_syn_ack, FirstSynAck::Owed, "{at}: owed");
        }
        if r.send_cold.first_syn_ack == FirstSynAck::Owed {
            assert_ne!(r.state, State::SynSent, "{at}: past SYN-SENT");
            assert!(!self.sent_syn_ack, "{at}: no SYN,ACK has gone");
        }
    }

    /// Records the segments `a` sent.
    fn sent(&mut self, out: &[Vec<u8>]) {
        if !out.is_empty() {
            self.owed = false;
        }
        if out
            .iter()
            .any(|s| flags_of(s) & (F_SYN | F_ACK) == F_SYN | F_ACK)
        {
            self.sent_syn_ack = true;
        }
    }
}

/// Both ends send their SYN; `a` takes `b`'s SYN in SYN-SENT.
fn crossed(seed: u32) -> (Host, Host, Log) {
    let mut a = made(65536, seed);
    let mut b = made(65536, seed + 1);
    a.connect(0, A_ENDS, 1).unwrap();
    b.connect(0, B_ENDS, 1).unwrap();
    let syn_a = drain(&mut a, 1);
    assert_eq!(syn_a.len(), 1);
    let syn_b = drain(&mut b, 1);
    assert_eq!(syn_b.len(), 1);
    let mut log = Log {
        owed: false,
        sent_syn_ack: false,
    };
    log.check(&a, "SYN-SENT");
    let _ = a.take(&B_TO_A, &syn_b[0], Syns::Taken, 0, 2, 0);
    assert_eq!(a.rows[0].incarnation.state, State::SynReceived);
    log.owed = true;
    log.check(&a, "crossing SYN taken");
    let _ = b.take(&A_TO_B, &syn_a[0], Syns::Taken, 0, 2, 0);
    (a, b, log)
}

#[test]
fn the_first_syn_ack_clears_it() {
    let (mut a, _, mut log) = crossed(51);
    assert_eq!(
        a.rows[0].incarnation.send_cold.first_syn_ack,
        FirstSynAck::Owed
    );
    let out = drain(&mut a, 3);
    assert_eq!(flags_of(&out[0]) & (F_SYN | F_ACK), F_SYN | F_ACK);
    log.sent(&out);
    assert_eq!(
        a.rows[0].incarnation.send_cold.first_syn_ack,
        FirstSynAck::Gone
    );
    log.check(&a, "SYN,ACK sent");
}

#[test]
fn a_crossed_syn_ack_first_leaves_it_owed_past_syn_received() {
    let (mut a, mut b, mut log) = crossed(53);
    let syn_ack_b = drain(&mut b, 3);
    assert!(
        syn_ack_b
            .iter()
            .any(|s| flags_of(s) & (F_SYN | F_ACK) == F_SYN | F_ACK)
    );
    for s in &syn_ack_b {
        let _ = a.take(&B_TO_A, s, Syns::Taken, 0, 4, 0);
        log.check(&a, "crossed SYN,ACK taken");
    }
    let out = drain(&mut a, 4);
    log.sent(&out);
    log.check(&a, "after the crossed SYN,ACK");
    assert!(
        !log.sent_syn_ack || a.rows[0].incarnation.send_cold.first_syn_ack == FirstSynAck::Gone
    );
}

#[test]
fn close_before_the_syn_ack_keeps_it_owed() {
    let (mut a, _, mut log) = crossed(55);
    a.rows[0].close().unwrap();
    log.check(&a, "CLOSE in SYN-RECEIVED");
    let out = drain(&mut a, 3);
    assert_eq!(flags_of(&out[0]) & (F_SYN | F_ACK), F_SYN | F_ACK);
    log.sent(&out);
    log.check(&a, "SYN,ACK and FIN sent");
    assert_eq!(
        a.rows[0].incarnation.send_cold.first_syn_ack,
        FirstSynAck::Gone
    );
}

#[test]
fn past_r2_the_first_syn_ack_goes_and_clears_it() {
    let mut a = made(65536, 57);
    let mut b = made(65536, 58);
    a.connect(0, A_ENDS, 1).unwrap();
    b.connect(0, B_ENDS, 1).unwrap();
    let _ = drain(&mut a, 1);
    let syn_b = drain(&mut b, 1);
    let since = a.rows[0].incarnation.retrans.retry_since;
    let r2 = a.rows[0].incarnation.retrans.r2_syn_ms;
    loop {
        let t = a.rows[0].incarnation.timers.retransmit;
        if t >= since + r2 {
            break;
        }
        let _ = drain(&mut a, t);
    }
    let at = since + r2;
    let mut log = Log {
        owed: false,
        sent_syn_ack: false,
    };
    let _ = a.take(&B_TO_A, &syn_b[0], Syns::Taken, 0, at, 0);
    log.owed = true;
    log.check(&a, "crossing SYN past R2");
    let out = drain(&mut a, at);
    log.sent(&out);
    log.check(&a, "SYN,ACK past R2");
    assert!(log.sent_syn_ack);
    assert_eq!(
        a.rows[0].incarnation.send_cold.first_syn_ack,
        FirstSynAck::Gone
    );
}
