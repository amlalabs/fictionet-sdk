//! A passive row closed in SYN-RECEIVED (RFC 9293 3.10.4, 3.10.7.4): CLOSE
//! sends our FIN (FIN-WAIT-1) before our SYN is acknowledged. The peer's end
//! of this connection has had our SYN, so <SEQ=IRS+1><ACK=ISS><CTL=FIN,ACK>
//! is of another connection: it is answered with an ACK and not taken. The
//! retransmission timer expires, and the peer then acknowledges everything
//! with its own FIN (TIME-WAIT).
//!
//! The crossed-SYN tests take an active OPEN through the same row: our SYN is
//! still unacknowledged and the crossed handshake's options are not settled
//! (RFC 7323 2.2, 3.2).
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_core::Address;
use fictionet_interface_datagrams::IcmpMessage;
use fictionet_interface_streams::tcp::{TcpBound, TcpHostAnswer, TcpHostCall, TcpName};
use fictionet_layer_tcp::{
    Arenas, COLD_TX, Config, Conn, Fin, Memory, NO_RESET, Owed, RESETS, Recovery, Run, State, Syns,
    Tcp, runs_for,
};
use fictionet_proto_tcp::segment::{self, Decoded, Network, Outgoing, Summary};

struct Heap;

impl Memory for Heap {
    type Buffer = Vec<u8>;
    type Runs = Vec<Run>;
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
        resets: RESETS,
    };
    let rows = (0..config.connections)
        .map(|_| {
            Conn::closed(
                vec![0; 2048],
                vec![0; 2048],
                vec![Run::EMPTY; runs_for(2048)],
                vec![Run::EMPTY; runs_for(2048)],
            )
        })
        .collect();
    let arenas = Arenas {
        rows,
        owed: vec![NO_RESET; config.resets],
    };
    let mut key = [0; 32];
    key[..4].copy_from_slice(&9u32.to_le_bytes());
    Tcp::new(&config, arenas, key).expect("the arenas fit")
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
    while let Some((n, net)) = crate::common::pull(h, &mut out, now) {
        got.push(segment::decode(&net, &out[..n]).expect("own segment decodes"));
        assert!(got.len() < 16, "the host keeps sending");
    }
    got
}

fn flags(d: &Decoded) -> u8 {
    d.fields.flags & (F_FIN | F_SYN | F_ACK)
}

#[test]
fn a_fin_without_the_ack_of_our_syn_is_refused_then_rto_then_all_acked() {
    let mut b = made();
    let name = match b.host_call(
        0,
        TcpHostCall::OpenPassive {
            row: 0,
            local_port: 80,
            bound: TcpBound::Any,
        },
    ) {
        TcpHostAnswer::Named(n) => n,
        other => panic!("passive OPEN answered {other:?}"),
    };

    // LISTEN takes <SEQ=IRS><CTL=SYN>; the SYN,ACK goes.
    let _ = b.take(&A_TO_B, &from_a(IRS, 0, F_SYN), Syns::Taken, 0, 0, 0);
    let got = drain(&mut b, 0);
    assert_eq!(got.len(), 1);
    assert_eq!(flags(&got[0]), F_SYN | F_ACK);
    assert_eq!(got[0].fields.acknowledgment, IRS + 1);
    let iss = got[0].fields.sequence;
    assert_eq!(b.rows[0].incarnation.state, State::SynReceived);

    // CLOSE in SYN-RECEIVED: our FIN goes (FIN-WAIT-1).
    let answer = b.host_call(
        10,
        TcpHostCall::Close {
            name: TcpName {
                row: name.row,
                generation: name.generation,
            },
        },
    );
    assert!(matches!(answer, TcpHostAnswer::Taken), "{answer:?}");
    let got = drain(&mut b, 10);
    assert_eq!(got.len(), 1);
    assert_eq!(flags(&got[0]), F_FIN | F_ACK);
    assert_eq!(got[0].fields.sequence, iss.wrapping_add(1));
    assert_eq!(b.rows[0].incarnation.state, State::FinWait1);

    // A FIN that acknowledges only ISS is refused.
    let _ = b.take(
        &A_TO_B,
        &from_a(IRS + 1, iss, F_FIN | F_ACK),
        Syns::Taken,
        0,
        20,
        0,
    );
    assert_eq!(b.rows[0].incarnation.state, State::FinWait1);
    assert_eq!(
        b.rows[0].incarnation.send.una,
        b.rows[0].incarnation.send.iss
    );
    let got = drain(&mut b, 20);
    assert!(
        got.iter()
            .any(|d| d.fields.acknowledgment == IRS + 1 && flags(d) == F_ACK),
        "the FIN is answered with an ACK and not taken"
    );

    // The retransmission timer expires: the SYN,ACK goes again.
    let rto_at = b.rows[0].incarnation.timers.retransmit;
    assert!(rto_at > 20 && rto_at < u64::MAX, "the timer is armed");
    let got = drain(&mut b, rto_at);
    assert!(
        got.iter()
            .any(|d| flags(d) & F_SYN != 0 && d.fields.sequence == iss),
        "the SYN,ACK goes again: {:?}",
        got.iter().map(flags).collect::<Vec<_>>()
    );
    assert_eq!(b.rows[0].incarnation.state, State::FinWait1);
    assert_eq!(
        b.rows[0].incarnation.send.una,
        b.rows[0].incarnation.send.iss
    );
    let _ = drain(&mut b, rto_at + 5);

    // The peer's FIN acknowledges our SYN and our FIN: TIME-WAIT.
    let _ = b.take(
        &A_TO_B,
        &from_a(IRS + 1, iss.wrapping_add(2), F_FIN | F_ACK),
        Syns::Taken,
        0,
        rto_at + 10,
        0,
    );
    assert_eq!(b.rows[0].incarnation.state, State::TimeWait);
    assert_eq!(
        b.rows[0].incarnation.send.una,
        b.rows[0].incarnation.send.iss + 2
    );
    let _ = drain(&mut b, rto_at + 10);
}

/// CLOSE in SYN-RECEIVED sends our FIN on the window of the peer's SYN. The
/// peer's ACK of our SYN alone then closes the window: the FIN is at SND.UNA
/// and at the right edge the peer offers, and the retransmission timer sends
/// it again (RFC 6298 5.4).
#[test]
fn fin_sent_before_our_syn_was_acknowledged_goes_again_into_a_closed_window() {
    let mut b = made();
    let name = match b.host_call(
        0,
        TcpHostCall::OpenPassive {
            row: 0,
            local_port: 80,
            bound: TcpBound::Any,
        },
    ) {
        TcpHostAnswer::Named(n) => n,
        other => panic!("passive OPEN answered {other:?}"),
    };
    let _ = b.take(&A_TO_B, &from_a(IRS, 0, F_SYN), Syns::Taken, 0, 0, 0);
    let iss = drain(&mut b, 0)[0].fields.sequence;
    let answer = b.host_call(
        10,
        TcpHostCall::Close {
            name: TcpName {
                row: name.row,
                generation: name.generation,
            },
        },
    );
    assert!(matches!(answer, TcpHostAnswer::Taken), "{answer:?}");
    assert_eq!(flags(&drain(&mut b, 10)[0]), F_FIN | F_ACK);

    let fin = iss.wrapping_add(1);
    let _ = b.take(
        &A_TO_B,
        &from_a_window(IRS + 1, fin, F_ACK, 0),
        Syns::Taken,
        0,
        20,
        0,
    );
    assert!(drain(&mut b, 20).is_empty());
    let send = &b.rows[0].incarnation.send;
    assert_eq!((send.window, send.una), (0, send.edge));

    let again = b.rows[0].incarnation.timers.retransmit;
    let got = drain(&mut b, again);
    assert_eq!(got.len(), 1);
    assert_eq!(flags(&got[0]), F_FIN | F_ACK);
    assert_eq!(got[0].fields.sequence, fin);
}

/// RFC 6298 5.7 on the same path: the SYN,ACK timed out twice (RTO 1 s, so
/// the RTO is 3 s once data begins), CLOSE sends our FIN at 3500 with the RTO
/// at 4 s, a FIN at ACK = ISS is refused, and the peer's FIN with the ACK of
/// our SYN alone (SEG.ACK = ISS+1) moves the row to CLOSING, re-initialises
/// the RTO to 3 s and restarts the timer at 3700 + 3000 with our FIN
/// outstanding.
#[test]
fn closing_ack_of_our_syn_after_short_syn_timeouts() {
    let mut b = made();
    let name = match b.host_call(
        0,
        TcpHostCall::OpenPassive {
            row: 0,
            local_port: 80,
            bound: TcpBound::Any,
        },
    ) {
        TcpHostAnswer::Named(n) => n,
        other => panic!("passive OPEN answered {other:?}"),
    };
    let _ = b.take(&A_TO_B, &from_a(IRS, 0, F_SYN), Syns::Taken, 0, 0, 0);
    let got = drain(&mut b, 0);
    assert_eq!(flags(&got[0]), F_SYN | F_ACK);
    let iss = got[0].fields.sequence;
    // The SYN,ACK goes again at 1 s and at 3 s.
    for t in [1_000u64, 3_000] {
        let got = drain(&mut b, t);
        assert!(
            got.iter().any(|d| flags(d) & F_SYN != 0),
            "SYN,ACK again at {t}"
        );
    }
    assert_eq!(b.rows[0].incarnation.state, State::SynReceived);
    let answer = b.host_call(
        3_500,
        TcpHostCall::Close {
            name: TcpName {
                row: name.row,
                generation: name.generation,
            },
        },
    );
    assert!(matches!(answer, TcpHostAnswer::Taken), "{answer:?}");
    let got = drain(&mut b, 3_500);
    assert!(got.iter().any(|d| flags(d) == F_FIN | F_ACK));
    assert_eq!(b.rows[0].incarnation.state, State::FinWait1);
    let _ = b.take(
        &A_TO_B,
        &from_a(IRS + 1, iss, F_FIN | F_ACK),
        Syns::Taken,
        0,
        3_600,
        0,
    );
    assert_eq!(b.rows[0].incarnation.state, State::FinWait1);
    let _ = drain(&mut b, 3_600);
    let _ = b.take(
        &A_TO_B,
        &from_a(IRS + 1, iss.wrapping_add(1), F_FIN | F_ACK),
        Syns::Taken,
        0,
        3_700,
        0,
    );
    assert_eq!(b.rows[0].incarnation.state, State::Closing);
    assert_eq!(
        b.rows[0].incarnation.send.una,
        b.rows[0].incarnation.send.iss + 1
    );
    assert_eq!(b.rows[0].incarnation.timers.retransmit, 3_700 + 3_000);
    let _ = drain(&mut b, 3_700);
}

/// Crossed SYNs on an active OPEN (RFC 9293 3.5 figure 7): our <SYN> goes,
/// the peer's bare <SYN> crosses it (SYN-RECEIVED, our SYN,ACK goes), CLOSE
/// sends our FIN (FIN-WAIT-1), and a <FIN,ACK> at ACK = ISS is refused. No
/// peer SYN,ACK and no ACK of our SYN has arrived, so the crossed handshake's
/// options are not settled (RFC 7323 2.2, 3.2). Returns the host and ISS.
fn crossed_closed() -> (Host, u32) {
    let mut b = made();
    let name = match b.host_call(
        0,
        TcpHostCall::OpenActive {
            row: 0,
            local_address: Address::v4(0x0a00_0002),
            local_port: 80,
            remote_address: Address::v4(A),
            remote_port: 10000,
        },
    ) {
        TcpHostAnswer::Named(n) => n,
        other => panic!("active OPEN answered {other:?}"),
    };
    let got = drain(&mut b, 0);
    assert_eq!(flags(&got[0]), F_SYN, "our SYN goes first");
    let iss = got[0].fields.sequence;
    assert_eq!(b.rows[0].incarnation.state, State::SynSent);

    // The peer's bare SYN crosses ours.
    let _ = b.take(&A_TO_B, &from_a(IRS, 0, F_SYN), Syns::Taken, 0, 10, 0);
    assert_eq!(b.rows[0].incarnation.state, State::SynReceived);
    let got = drain(&mut b, 10);
    assert!(
        got.iter()
            .any(|d| flags(d) == F_SYN | F_ACK && d.fields.sequence == iss),
        "our SYN,ACK goes"
    );

    // CLOSE in SYN-RECEIVED sends our FIN.
    let answer = b.host_call(
        20,
        TcpHostCall::Close {
            name: TcpName {
                row: name.row,
                generation: name.generation,
            },
        },
    );
    assert!(matches!(answer, TcpHostAnswer::Taken), "{answer:?}");
    let got = drain(&mut b, 20);
    assert!(got.iter().any(|d| flags(d) == F_FIN | F_ACK));
    assert_eq!(b.rows[0].incarnation.state, State::FinWait1);

    // A FIN at ACK = ISS is refused.
    let _ = b.take(
        &A_TO_B,
        &from_a(IRS + 1, iss, F_FIN | F_ACK),
        Syns::Taken,
        0,
        30,
        0,
    );
    assert_eq!(b.rows[0].incarnation.state, State::FinWait1);
    assert_eq!(
        b.rows[0].incarnation.send.una,
        b.rows[0].incarnation.send.iss
    );
    let _ = drain(&mut b, 30);
    (b, iss)
}

/// On the crossed FIN-WAIT-1 row, an ACK of ISS changes nothing, and the
/// peer's FIN with the ACK of our SYN alone (ACK = ISS+1) moves it to CLOSING.
#[test]
fn closing_after_crossed_syns_with_the_ack_of_our_syn() {
    let (mut b, iss) = crossed_closed();
    let _ = b.take(&A_TO_B, &from_a(IRS + 1, iss, F_ACK), Syns::Taken, 0, 40, 0);
    assert_eq!(b.rows[0].incarnation.state, State::FinWait1);
    assert_eq!(
        b.rows[0].incarnation.send.una,
        b.rows[0].incarnation.send.iss
    );
    let _ = drain(&mut b, 40);
    let _ = b.take(
        &A_TO_B,
        &from_a(IRS + 1, iss.wrapping_add(1), F_FIN | F_ACK),
        Syns::Taken,
        0,
        50,
        0,
    );
    assert_eq!(b.rows[0].incarnation.state, State::Closing);
    assert_eq!(
        b.rows[0].incarnation.send.una,
        b.rows[0].incarnation.send.iss + 1
    );
}

/// On the crossed FIN-WAIT-1 row, one FIN with the ACK of our SYN and our FIN
/// (ACK = ISS+2) moves the row to TIME-WAIT: the handshake completes without any peer
/// SYN,ACK and without an ACK of the SYN alone.
#[test]
fn time_wait_after_crossed_syns_with_the_ack_of_syn_and_fin() {
    let (mut b, iss) = crossed_closed();
    let _ = b.take(
        &A_TO_B,
        &from_a(IRS + 1, iss.wrapping_add(2), F_FIN | F_ACK),
        Syns::Taken,
        0,
        40,
        0,
    );
    assert_eq!(b.rows[0].incarnation.state, State::TimeWait);
    assert_eq!(
        b.rows[0].incarnation.send.una,
        b.rows[0].incarnation.send.iss + 2
    );
}

/// Our SYN unacknowledged and a zero send window: the peer's SYN offered
/// window 0, CLOSE queues our FIN (FIN-WAIT-1), and a FIN and then an ACK
/// arrive at ACK = ISS with window 0. Both are refused, their window is not
/// taken and neither restarts the stall clock: a host re-sending the same ACK
/// must not hold the row past R2.
#[test]
fn same_ack_at_iss_with_zero_window_keeps_the_stall_clock() {
    // Two places: our SYN and the FIN.
    check_same_ack_at_iss_with_zero_window(2);
    check_same_ack_at_iss_with_zero_window(65535);
}

fn check_same_ack_at_iss_with_zero_window(initial_window: u16) {
    let mut b = made();
    let name = match b.host_call(
        0,
        TcpHostCall::OpenPassive {
            row: 0,
            local_port: 80,
            bound: TcpBound::Any,
        },
    ) {
        TcpHostAnswer::Named(n) => n,
        other => panic!("passive OPEN answered {other:?}"),
    };
    let _ = b.take(
        &A_TO_B,
        &from_a_window(IRS, 0, F_SYN, initial_window),
        Syns::Taken,
        0,
        0,
        0,
    );
    let got = drain(&mut b, 0);
    assert_eq!(flags(&got[0]), F_SYN | F_ACK);
    let iss = got[0].fields.sequence;
    assert_eq!(b.rows[0].incarnation.state, State::SynReceived);
    assert_eq!(b.rows[0].incarnation.send.window, u64::from(initial_window));
    assert_eq!(b.rows[0].incarnation.cold_mask & COLD_TX, 0);
    let answer = b.host_call(
        10,
        TcpHostCall::Close {
            name: TcpName {
                row: name.row,
                generation: name.generation,
            },
        },
    );
    assert!(matches!(answer, TcpHostAnswer::Taken), "{answer:?}");
    let _ = drain(&mut b, 10);
    assert_eq!(b.rows[0].incarnation.state, State::FinWait1);
    let stall = b.rows[0].incarnation.retrans.una_since;
    // Give the inactive probe clock a value to see that a refused ACK leaves it alone.
    b.rows[0].incarnation.retrans.probe_since = 7;

    // A FIN at ACK = ISS, window 0: refused.
    let _ = b.take(
        &A_TO_B,
        &from_a_window(IRS + 1, iss, F_FIN | F_ACK, 0),
        Syns::Taken,
        0,
        20,
        0,
    );
    assert_eq!(b.rows[0].incarnation.state, State::FinWait1);
    assert_eq!(
        b.rows[0].incarnation.send.una,
        b.rows[0].incarnation.send.iss
    );
    assert_eq!(b.rows[0].incarnation.send.window, u64::from(initial_window));
    assert_eq!(b.rows[0].incarnation.retrans.una_since, stall);
    assert_eq!(b.rows[0].incarnation.retrans.probe_since, 7);
    let _ = drain(&mut b, 20);

    // The same ACK again, window 0: the stall clock does not move.
    let _ = b.take(
        &A_TO_B,
        &from_a_window(IRS + 1, iss, F_ACK, 0),
        Syns::Taken,
        0,
        30,
        0,
    );
    assert_eq!(b.rows[0].incarnation.state, State::FinWait1);
    assert_eq!(
        b.rows[0].incarnation.send.una,
        b.rows[0].incarnation.send.iss
    );
    assert_eq!(b.rows[0].incarnation.retrans.una_since, stall);
    assert_eq!(b.rows[0].incarnation.retrans.probe_since, 7);
}

/// Duplicate ACKs need outstanding data (RFC 5681 section 2): our SYN and
/// FIN are not data. A passive row closed in SYN-RECEIVED (FIN-WAIT-1,
/// SND.UNA = ISS, SND.MAX = ISS+2) takes four identical pure ACKs at
/// SEG.ACK = ISS. None counts as a duplicate: no fast recovery and no
/// fast retransmit of the SYN,ACK.
#[test]
fn same_ack_at_iss_is_not_a_duplicate() {
    let mut b = made();
    let name = match b.host_call(
        0,
        TcpHostCall::OpenPassive {
            row: 0,
            local_port: 80,
            bound: TcpBound::Any,
        },
    ) {
        TcpHostAnswer::Named(n) => n,
        other => panic!("passive OPEN answered {other:?}"),
    };
    let _ = b.take(&A_TO_B, &from_a(IRS, 0, F_SYN), Syns::Taken, 0, 0, 0);
    let got = drain(&mut b, 0);
    assert_eq!(flags(&got[0]), F_SYN | F_ACK);
    let iss = got[0].fields.sequence;
    let answer = b.host_call(
        10,
        TcpHostCall::Close {
            name: TcpName {
                row: name.row,
                generation: name.generation,
            },
        },
    );
    assert!(matches!(answer, TcpHostAnswer::Taken), "{answer:?}");
    let _ = drain(&mut b, 10);
    assert_eq!(b.rows[0].incarnation.state, State::FinWait1);
    let cwnd = b.rows[0].incarnation.congestion.cwnd;
    for t in [20u64, 21, 22, 23] {
        let _ = b.take(&A_TO_B, &from_a(IRS + 1, iss, F_ACK), Syns::Taken, 0, t, 0);
        assert_eq!(b.rows[0].incarnation.state, State::FinWait1);
        assert_eq!(
            b.rows[0].incarnation.send.una,
            b.rows[0].incarnation.send.iss
        );
        let got = drain(&mut b, t);
        assert!(
            !got.iter().any(|d| flags(d) & F_SYN != 0),
            "no SYN,ACK resent at {t}"
        );
    }
    let congestion = b.rows[0].incarnation.congestion;
    assert_eq!(congestion.duplicate_acks, 0);
    assert!(!matches!(congestion.recovery, Recovery::Fast));
    assert_eq!(congestion.cwnd, cwnd);
}

/// RFC 5681 section 3.1, IW from SMSS (`initial_window` in congestion.rs).
fn initial_window(mss: u64) -> u64 {
    if mss > 2190 {
        2 * mss
    } else if mss > 1095 {
        3 * mss
    } else {
        4 * mss
    }
}

/// RFC 5681 section 3.1: no data goes out before our SYN is acknowledged,
/// so a Packet Too Big on a row closed in SYN-RECEIVED (FIN-WAIT-1,
/// SND.UNA = ISS) re-derives the initial window from the lowered SMSS, as
/// in SYN-RECEIVED. The peer's SYN offers MSS 1460 (IW 4380); a Too Big at
/// MTU 576 lowers SMSS to 536; the ACK of our SYN then opens the window
/// at most IW(536).
#[test]
fn packet_too_big_at_iss_lowers_the_initial_window() {
    let mut b = made();
    let name = match b.host_call(
        0,
        TcpHostCall::OpenPassive {
            row: 0,
            local_port: 80,
            bound: TcpBound::Any,
        },
    ) {
        TcpHostAnswer::Named(n) => n,
        other => panic!("passive OPEN answered {other:?}"),
    };
    let mut options = Summary::absent();
    options.mss = Some(1460);
    let _ = b.take(
        &A_TO_B,
        &from_a_options(IRS, 0, F_SYN, 65535, options),
        Syns::Taken,
        0,
        0,
        0,
    );
    let got = drain(&mut b, 0);
    assert_eq!(flags(&got[0]), F_SYN | F_ACK);
    let iss = got[0].fields.sequence;
    assert_eq!(b.rows[0].incarnation.congestion.cwnd, initial_window(1460));
    let answer = b.host_call(
        10,
        TcpHostCall::Close {
            name: TcpName {
                row: name.row,
                generation: name.generation,
            },
        },
    );
    assert!(matches!(answer, TcpHostAnswer::Taken), "{answer:?}");
    let _ = drain(&mut b, 10);
    assert_eq!(b.rows[0].incarnation.state, State::FinWait1);
    let m = 576u16.to_be_bytes();
    let too_big = IcmpMessage {
        kind: 3,
        code: 4,
        rest: [0, 0, m[0], m[1]],
    };
    let _ = crate::common::icmp_error(&mut b, 0, too_big, iss);
    let c = b.rows[0].incarnation.congestion;
    assert_eq!(c.mss, 536);
    assert!(c.cwnd <= initial_window(536), "cwnd {}", c.cwnd);
    let _ = b.take(
        &A_TO_B,
        &from_a(IRS + 1, iss.wrapping_add(1), F_ACK),
        Syns::Taken,
        0,
        20,
        0,
    );
    assert_eq!(
        b.rows[0].incarnation.send.una,
        b.rows[0].incarnation.send.iss + 1
    );
    let c = b.rows[0].incarnation.congestion;
    assert!(
        c.cwnd <= initial_window(c.mss),
        "cwnd {} mss {}",
        c.cwnd,
        c.mss
    );
}

/// Witness against the premise `hsyn_no_fin` of `state_sync_after_emit`
/// (`TcpLayerTopTimersRowEmitActive`): a segment with SYN goes while our FIN
/// is already sent. CLOSE in SYN-RECEIVED sends our FIN (FIN-WAIT-1, SND.UNA
/// = ISS); the retransmission timer expires and the SYN,ACK goes again
/// (RFC 9293 3.10.8: the segment at the front of the queue) with
/// `send.fin = Fin::Sent`. The resent SYN,ACK itself carries no FIN.
#[test]
fn syn_ack_resent_after_our_fin_in_fin_wait_1() {
    let mut b = made();
    let name = match b.host_call(
        0,
        TcpHostCall::OpenPassive {
            row: 0,
            local_port: 80,
            bound: TcpBound::Any,
        },
    ) {
        TcpHostAnswer::Named(n) => n,
        other => panic!("passive OPEN answered {other:?}"),
    };
    let _ = b.take(&A_TO_B, &from_a(IRS, 0, F_SYN), Syns::Taken, 0, 0, 0);
    let got = drain(&mut b, 0);
    assert_eq!(got.len(), 1);
    assert_eq!(flags(&got[0]), F_SYN | F_ACK);
    let iss = got[0].fields.sequence;

    let answer = b.host_call(
        10,
        TcpHostCall::Close {
            name: TcpName {
                row: name.row,
                generation: name.generation,
            },
        },
    );
    assert!(matches!(answer, TcpHostAnswer::Taken), "{answer:?}");
    let got = drain(&mut b, 10);
    assert_eq!(got.len(), 1);
    assert_eq!(flags(&got[0]), F_FIN | F_ACK);
    assert_eq!(b.rows[0].incarnation.state, State::FinWait1);
    assert_eq!(
        b.rows[0].incarnation.send.una,
        b.rows[0].incarnation.send.iss
    );
    assert!(matches!(b.rows[0].incarnation.send.fin, Fin::Sent(_)));

    // The retransmission timer expires: the SYN,ACK goes with our FIN sent.
    let rto_at = b.rows[0].incarnation.timers.retransmit;
    assert!(rto_at > 10 && rto_at < u64::MAX, "the timer is armed");
    let mut seen = Vec::new();
    let mut buf = vec![0u8; 1600];
    while let Some((n, net)) = crate::common::pull(&mut b, &mut buf, rto_at) {
        let fin = b.rows[0].incarnation.send.fin;
        let d = segment::decode(&net, &buf[..n]).expect("own segment decodes");
        seen.push((flags(&d), d.fields.sequence, fin));
        assert!(seen.len() < 16, "the host keeps sending");
    }
    let syn = seen
        .iter()
        .find(|(f, _, _)| f & F_SYN != 0)
        .expect("the SYN,ACK goes again");
    assert_eq!(syn.0, F_SYN | F_ACK, "SYN,ACK without FIN");
    assert_eq!(syn.1, iss);
    assert!(
        matches!(syn.2, Fin::Sent(_)),
        "our FIN was sent when the SYN went: {:?}",
        syn.2
    );
    assert_eq!(b.rows[0].incarnation.state, State::FinWait1);
}

/// `RowRecovery.resent_sync` witness. The peer's SYN offers a window of two, the places of our SYN
/// and our FIN. CLOSE in SYN-RECEIVED sends our FIN (FIN-WAIT-1, SND.UNA = ISS, SND.MAX = ISS + 2).
/// The retransmission timer expires: timeout recovery, SND.NXT back to ISS. The SYN,ACK goes again
/// (`timer_resent.end` = ISS + 1), then the FIN at ISS + 1 goes again. The FIN is a timer
/// retransmission in the spec (`timerResentPosition`), so `timer_resent.end` moves to SND.MAX. An
/// ACK of ISS with window 0 in between is refused and changes none of it.
#[test]
fn a_fin_resent_after_a_timeout_with_our_syn_unacked_moves_timer_resent_end() {
    check_fin_at_timeout_with_our_syn_unacked(false);
    check_fin_at_timeout_with_our_syn_unacked(true);
}

fn check_fin_at_timeout_with_our_syn_unacked(refused_ack: bool) {
    let mut b = made();
    let name = match b.host_call(
        0,
        TcpHostCall::OpenPassive {
            row: 0,
            local_port: 80,
            bound: TcpBound::Any,
        },
    ) {
        TcpHostAnswer::Named(n) => n,
        other => panic!("passive OPEN answered {other:?}"),
    };
    let _ = b.take(
        &A_TO_B,
        &from_a_window(IRS, 0, F_SYN, 2),
        Syns::Taken,
        0,
        0,
        0,
    );
    let got = drain(&mut b, 0);
    assert_eq!(got.len(), 1);
    assert_eq!(flags(&got[0]), F_SYN | F_ACK);
    assert_eq!(b.rows[0].incarnation.state, State::SynReceived);
    assert_eq!(b.rows[0].incarnation.send.window, 2);

    let answer = b.host_call(
        10,
        TcpHostCall::Close {
            name: TcpName {
                row: name.row,
                generation: name.generation,
            },
        },
    );
    assert!(matches!(answer, TcpHostAnswer::Taken), "{answer:?}");
    let got = drain(&mut b, 10);
    assert_eq!(got.len(), 1);
    assert_eq!(flags(&got[0]), F_FIN | F_ACK);
    assert_eq!(b.rows[0].incarnation.state, State::FinWait1);
    let iss = b.rows[0].incarnation.send.iss;
    assert_eq!(b.rows[0].incarnation.send.una, iss);
    assert_eq!(b.rows[0].incarnation.send.max, iss + 2);

    if refused_ack {
        let _ = b.take(
            &A_TO_B,
            &from_a_window(IRS + 1, iss as u32, F_ACK, 0),
            Syns::Taken,
            0,
            20,
            0,
        );
        assert_eq!(b.rows[0].incarnation.send.window, 2);
        let _ = drain(&mut b, 20);
    }
    let rto_at = b.rows[0].incarnation.timers.retransmit;
    assert!(rto_at > 10 && rto_at < u64::MAX, "the timer is armed");
    let got = drain(&mut b, rto_at);
    let resent: Vec<(u8, u32)> = got.iter().map(|d| (flags(d), d.fields.sequence)).collect();
    println!("resent at the timeout: {resent:?}");
    assert!(
        got.iter().any(|d| flags(d) & F_SYN != 0),
        "the SYN,ACK goes again: {resent:?}"
    );
    assert!(
        got.iter()
            .any(|d| flags(d) & F_FIN != 0
                && u64::from(d.fields.sequence) == (iss + 1) & 0xffff_ffff),
        "the FIN goes again at ISS + 1: {resent:?}"
    );
    let row = &b.rows[0].incarnation;
    assert_eq!(row.state, State::FinWait1);
    assert_eq!(row.congestion.recovery, Recovery::Timeout);
    assert_eq!(row.send.una, iss);
    assert_eq!(row.send.max, iss + 2);
    println!(
        "iss {iss} timer_resent.end {} next {} max {}",
        row.send_cold.timer_resent.end, row.send.next, row.send.max
    );
    // With ISS + 1 resent by the timer the frontier covers the FIN: SND.MAX.
    assert_eq!(row.send_cold.timer_resent.end, iss + 2);
}
