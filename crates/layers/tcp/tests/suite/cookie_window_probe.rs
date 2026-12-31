//! A client's window probe confirms a cookie. The cookie SYN,ACK announces
//! window 0, and Linux probes a closed window with no octet at SND.UNA - 1
//! (`tcp_xmit_probe_skb`): SEG.SEQ is the client's ISN, the IRS, one below
//! the IRS + 1 of its ACK. Linux's `cookie_v4_check` reads the cookie from
//! SEG.ACK - 1; a segment at the IRS or the IRS + 1 confirms it.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use crate::common::{Host, Opens, made_rows as made};
use fictionet_core::layer::{Pulled, Takes};
use fictionet_interface_streams::Notice;
use fictionet_interface_streams::tcp::TcpReport;
use fictionet_layer_tcp::{Arrived, Bound, FAR, State, Syns};
use fictionet_proto_tcp::segment::{self, Network, Outgoing, Summary};

const A_TO_B: Network = Network::V4 {
    source: 0x0a00_0001,
    destination: 0x0a00_0002,
};
const F_SYN: u8 = 0x02;
const F_RST: u8 = 0x04;
const F_ACK: u8 = 0x10;

fn to_port(port: u16, seq: u32, ack: u32, flags: u8) -> Vec<u8> {
    let out = Outgoing {
        source_port: port,
        destination_port: 80,
        sequence: seq,
        acknowledgment: ack,
        flags,
        window: 4096,
        urgent: 0,
        options: Summary::absent(),
    };
    let header = segment::encode(&A_TO_B, &out, &[]).expect("fits");
    header.bytes[..header.len as usize].to_vec()
}

/// What the host sends at `now`: each segment's sequence and flags.
fn drain(h: &mut Host, now: u64) -> Vec<(u32, u8)> {
    let mut out = vec![0u8; 70000];
    let mut got = Vec::new();
    while let Some((n, net)) = crate::common::pull(h, &mut out, now) {
        let d = segment::decode(&net, &out[..n]).expect("own segment decodes");
        got.push((d.fields.sequence, d.fields.flags));
    }
    got
}

/// Port 80 full, a cookie SYN,ACK out for the client 10001 whose ISN is
/// 200, and row 1 listening again: the host and the cookie's ISS.
fn cookie_out() -> (Host, u32) {
    let mut host = made(2, 2048, 9);
    host.set_cookie_key(fictionet_core::CookieKey::new([11; 32]));
    host.listen(0, 80, Bound::Any).unwrap();
    let _ = host.take(
        &A_TO_B,
        &to_port(10000, 100, 0, F_SYN),
        Syns::Taken,
        0,
        0,
        0,
    );
    drain(&mut host, 0);
    let got = host.take(
        &A_TO_B,
        &to_port(10001, 200, 0, F_SYN),
        Syns::Taken,
        0,
        1,
        0,
    );
    assert_eq!(got, Arrived::Cookie);
    let [(iss, _)] = drain(&mut host, 1)[..] else {
        panic!("one cookie SYN,ACK");
    };
    host.listen(1, 80, Bound::Any).unwrap();
    (host, iss)
}

#[test]
fn a_probe_at_the_irs_confirms_the_cookie() {
    let (mut host, iss) = cookie_out();
    let probe = to_port(10001, 200, iss.wrapping_add(1), F_ACK);
    assert_eq!(
        host.take(&A_TO_B, &probe, Syns::Taken, 0, 2, 0),
        Arrived::Row(1)
    );
    assert_ne!(host.rows[1].incarnation.state, State::Listen);
    let sent = drain(&mut host, 2);
    assert!(sent.iter().all(|s| s.1 & F_RST == 0), "{sent:?}");
}

#[test]
fn an_ack_at_the_irs_plus_one_confirms_the_cookie() {
    let (mut host, iss) = cookie_out();
    let ack = to_port(10001, 201, iss.wrapping_add(1), F_ACK);
    assert_eq!(
        host.take(&A_TO_B, &ack, Syns::Taken, 0, 2, 0),
        Arrived::Row(1)
    );
    assert_eq!(host.rows[1].incarnation.state, State::Established);
}

#[test]
fn an_ack_two_past_the_irs_does_not() {
    let (mut host, iss) = cookie_out();
    let ack = to_port(10001, 202, iss.wrapping_add(1), F_ACK);
    let _ = host.take(&A_TO_B, &ack, Syns::Taken, 0, 2, 0);
    assert_eq!(host.rows[1].incarnation.state, State::Listen);
}

#[test]
fn a_seated_probe_resends_syn_ack_at_rto_and_returns_to_listen_at_r2() {
    let (mut host, iss) = cookie_out();
    let probe = to_port(10001, 200, iss.wrapping_add(1), F_ACK);
    assert_eq!(
        host.take(&A_TO_B, &probe, Syns::Taken, 0, 2, 0),
        Arrived::Row(1)
    );
    assert_eq!(host.rows[1].incarnation.state, State::SynReceived);
    let initial = drain(&mut host, 2);
    assert!(!initial.is_empty(), "expected owed ACK after probe");
    assert!(
        initial.iter().all(|s| s.1 & (F_SYN | F_RST) == 0),
        "{initial:?}"
    );

    // Initial RTO is 1000 ms (RFC 6298 section 5.1): at t = 1002 the seated
    // SYN-RECEIVED row must resend <SYN,ACK> at ISS.
    let resent = drain(&mut host, 1002);
    assert!(
        resent
            .iter()
            .any(|&(seq, flags)| seq == iss && (flags & (F_SYN | F_ACK) == F_SYN | F_ACK)),
        "expected SYN,ACK resend at RTO t=1002, got {resent:?}"
    );

    // Stepping past R2 without a peer ACK returns the passive row to LISTEN.
    let mut t = 1002u64;
    for step in [
        2_000u64, 4_000, 8_000, 16_000, 32_000, 60_000, 60_000, 60_000,
    ] {
        t += step;
        let _ = drain(&mut host, t);
        if host.rows[1].incarnation.state == State::Listen {
            break;
        }
    }
    assert_eq!(
        host.rows[1].incarnation.state,
        State::Listen,
        "seated cookie row must return to LISTEN at R2"
    );
}

#[test]
fn a_seated_probe_honors_user_timeout() {
    let (mut host, iss) = cookie_out();
    host.rows[1].set_user_timeout(500);
    let probe = to_port(10001, 200, iss.wrapping_add(1), F_ACK);
    assert_eq!(
        host.take(&A_TO_B, &probe, Syns::Taken, 0, 2, 0),
        Arrived::Row(1)
    );
    assert_eq!(host.rows[1].incarnation.state, State::SynReceived);
    assert!(host.rows[1].half_open_passive());
    // Half-open passive row waits for one <SYN,ACK> retransmission timeout
    // before arming user_timeout_at (retransmissions == 0 -> FAR).
    assert_eq!(host.rows[1].incarnation.timers.retransmit, 1002);
    assert_eq!(host.rows[1].incarnation.user_timeout_at, FAR);
    assert_eq!(host.rows[1].incarnation.timers.wake, 1002);
    let _ = drain(&mut host, 2);

    // At t = 1002 (first RTO), <SYN,ACK> is resent, and the user timeout, over
    // since 2 + 500, then closes the row with TcpReport::UserTimeout.
    let resent = drain(&mut host, 1002);
    assert!(
        resent
            .iter()
            .any(|&(seq, flags)| seq == iss && (flags & (F_SYN | F_ACK) == F_SYN | F_ACK)),
        "expected SYN,ACK resend at RTO t=1002, got {resent:?}"
    );
    assert_eq!(host.rows[1].incarnation.state, State::Closed);
    let mut saw_ut = false;
    while let Pulled::Up(Notice::Report(rr)) = Takes::pull(&mut host, 1002) {
        if rr.report == TcpReport::UserTimeout {
            saw_ut = true;
        }
    }
    assert!(saw_ut, "expected TcpReport::UserTimeout at t=1002");
}

#[test]
fn a_reused_listener_slot_with_stale_resend_answers_probe_with_ack() {
    let mut host = made(2, 8192, 9);
    host.set_cookie_key(fictionet_core::CookieKey::new([11; 32]));
    // 1. Row 1 reaches Established on port 80.
    host.listen(1, 80, Bound::Any).unwrap();
    assert_eq!(
        host.take(
            &A_TO_B,
            &to_port(10002, 500, 0, F_SYN),
            Syns::Taken,
            0,
            0,
            0
        ),
        Arrived::Row(1)
    );
    let [(iss1, flags1)] = drain(&mut host, 0)[..] else {
        panic!("expected SYN,ACK on row 1");
    };
    assert_eq!(flags1 & (F_SYN | F_ACK), F_SYN | F_ACK);
    assert_eq!(
        host.take(
            &A_TO_B,
            &to_port(10002, 501, iss1.wrapping_add(1), F_ACK),
            Syns::Taken,
            0,
            1,
            0
        ),
        Arrived::Row(1)
    );
    assert_eq!(host.rows[1].incarnation.state, State::Established);

    // 2. Send 4 segments and trigger fast retransmit via 3 duplicate ACKs
    // without pulling output yet, leaving resend = Resend::First.
    let payload = vec![0x41u8; 4000];
    assert_eq!(
        crate::common::row_send(&mut host, 1, &payload).unwrap(),
        4000
    );
    let data_sent = drain(&mut host, 2);
    assert!(
        data_sent.len() >= 4,
        "expected >= 4 segments, got {data_sent:?}"
    );
    // Acknowledge the first data segment so has_rx_ack_window is set, then
    // send 3 duplicate ACKs at that cumulative ACK to trigger Resend::First.
    let ack_first = data_sent[1].0;
    for t in 3..=6u64 {
        assert_eq!(
            host.take(
                &A_TO_B,
                &to_port(10002, 501, ack_first, F_ACK),
                Syns::Taken,
                0,
                t,
                0
            ),
            Arrived::Row(1)
        );
    }
    assert!(
        matches!(
            host.rows[1].incarnation.resend,
            crate::congestion::Resend::First
        ),
        "expected Resend::First after 3 dup ACKs, got {:?}",
        host.rows[1].incarnation.resend
    );

    // 3. Peer resets the connection (close_row leaves resend stale), drain the
    // Reset report, emit a cookie on port 80, and re-listen on slot 1.
    assert_eq!(
        host.take(
            &A_TO_B,
            &to_port(10002, 501, 0, F_RST),
            Syns::Taken,
            0,
            6,
            0
        ),
        Arrived::Row(1)
    );
    assert_eq!(host.rows[1].incarnation.state, State::Closed);
    while let Pulled::Up(_) = Takes::pull(&mut host, 6) {}

    host.listen(0, 80, Bound::Any).unwrap();
    let _ = host.take(
        &A_TO_B,
        &to_port(10000, 100, 0, F_SYN),
        Syns::Taken,
        0,
        7,
        0,
    );
    drain(&mut host, 7);
    let got = host.take(
        &A_TO_B,
        &to_port(10001, 200, 0, F_SYN),
        Syns::Taken,
        0,
        8,
        0,
    );
    assert_eq!(got, Arrived::Cookie);
    let [(iss, _)] = drain(&mut host, 8)[..] else {
        panic!("one cookie SYN,ACK");
    };

    host.listen(1, 80, Bound::Any).unwrap();
    assert_eq!(host.rows[1].incarnation.state, State::Listen);

    // 4. Client 10001 sends a window probe at the IRS. The seated row must
    // have resend = Resend::No and answer with a pure <ACK> at SND.NXT (no
    // SYN, no RST, no spurious fast-retransmit before RTO).
    let probe = to_port(10001, 200, iss.wrapping_add(1), F_ACK);
    assert_eq!(
        host.take(&A_TO_B, &probe, Syns::Taken, 0, 9, 0),
        Arrived::Row(1)
    );
    assert_eq!(host.rows[1].incarnation.state, State::SynReceived);
    assert!(
        matches!(
            host.rows[1].incarnation.resend,
            crate::congestion::Resend::No
        ),
        "reused listener slot leaked stale resend into seated SYN-RECEIVED row: {:?}",
        host.rows[1].incarnation.resend
    );
    let initial = drain(&mut host, 9);
    assert_eq!(initial, vec![(iss.wrapping_add(1), F_ACK)]);
}
