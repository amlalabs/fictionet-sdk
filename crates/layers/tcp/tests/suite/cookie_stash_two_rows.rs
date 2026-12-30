//! `take` reads `cookie_ack_mtu` where a cookie confirmation is seated on a
//! LISTEN row. The header-predicted path looks the segment's row up in the
//! flow table (`find_filed`), not by the scan (`find_for`). On a host where
//! two rows hold the segment's connection, the table may name a passive
//! SYN-RECEIVED row whose tick returns it to LISTEN (R2), while the scan
//! names an ESTABLISHED row with no timer due. The confirmation is then
//! seated on the row the table named, at the MTU in the stash: `take` with
//! the stash differs from `take` without it although the row the scan names
//! reads no MTU. With one connection per segment (`RowsInv.unique_tcb`) the
//! table names the row the scan names.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use crate::common::{Host, Opens, made_rows as made};
use crate::{Arrived, Bound, State, Syns, flow_of};
use fictionet_proto_tcp::segment::{self, Network, Outgoing, Summary};

const A: u32 = 0x0a00_0001;
const B: u32 = 0x0a00_0002;
const A_TO_B: Network = Network::V4 {
    source: A,
    destination: B,
};

const F_SYN: u8 = 0x02;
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

fn drain(h: &mut Host, now: u64) -> Vec<u32> {
    let mut out = vec![0u8; 70000];
    let mut got = Vec::new();
    while let Some((n, net)) = crate::common::pull(h, &mut out, now) {
        let d = segment::decode(&net, &out[..n]).expect("own segment decodes");
        got.push(d.fields.sequence);
        if got.len() > 64 {
            break;
        }
    }
    got
}

/// An ESTABLISHED row with the peer's port `port` at row `row`.
fn established(h: &mut Host, row: usize, port: u16) {
    h.listen(row, 80, Bound::Any).unwrap();
    assert_eq!(
        h.take(&A_TO_B, &to_port(port, 100, 0, F_SYN), Syns::Taken, 0, 0),
        Arrived::Row(row)
    );
    let iss = drain(h, 0)[0];
    assert_eq!(
        h.take(
            &A_TO_B,
            &to_port(port, 101, iss.wrapping_add(1), F_ACK),
            Syns::Taken,
            0,
            0
        ),
        Arrived::Row(row)
    );
    drain(h, 0);
    assert_eq!(h.rows[row].incarnation.state, State::Established);
}

/// The host after `k` of the SYN-RECEIVED row's timer steps, the cookie
/// SYN,ACK to port 10001 sent just before the next one, and both rows 1 and
/// 2 holding port 10001's connection, row 2 filed. Answers the cookie's ISS
/// and the time of row 2's next timer, or `None` when row 2 has left
/// SYN-RECEIVED.
fn setup(k: usize) -> Option<(Host, u32, u64)> {
    let mut h = made(3, 2048, 9);
    h.set_cookie_key(fictionet_core::CookieKey::new([11; 32]));
    established(&mut h, 0, 10009);
    established(&mut h, 1, 10003);
    h.listen(2, 80, Bound::Any).unwrap();
    assert_eq!(
        h.take(&A_TO_B, &to_port(10002, 900, 0, F_SYN), Syns::Taken, 0, 0),
        Arrived::Row(2)
    );
    drain(&mut h, 0);
    let mut now = 0u64;
    for _ in 0..k {
        now = now.max(h.rows[2].incarnation.timers.wake);
        drain(&mut h, now);
        if h.rows[2].incarnation.state != State::SynReceived {
            return None;
        }
    }
    let wake = h.rows[2].incarnation.timers.wake;
    let before = wake.checked_sub(1)?.max(now);
    if before >= wake {
        return None;
    }
    assert_eq!(
        h.take(
            &A_TO_B,
            &to_port(10001, 200, 0, F_SYN),
            Syns::Taken,
            0,
            before
        ),
        Arrived::Cookie
    );
    let cookie_iss = *drain(&mut h, before).first()?;
    h.rows[1].incarnation.ends.remote_port = 10001;
    h.rows[2].incarnation.ends.remote_port = 10001;
    let bucket = flow_of(80, 10001);
    h.flows[bucket] = [crate::FLOW_NONE; crate::FLOW_WAYS];
    h.flows[bucket][0] = 2;
    Some((h, cookie_iss, wake))
}

#[test]
fn a_filed_row_that_returns_to_listen_reads_the_stash() {
    let mut differed = None;
    for k in 0..40 {
        let Some((mut plain, cookie_iss, wake)) = setup(k) else {
            continue;
        };
        let (mut stashed, _, _) = setup(k).unwrap();
        // The row the scan names reads no MTU: ESTABLISHED, no timer due.
        assert_eq!(plain.rows[1].incarnation.state, State::Established);
        assert!(plain.rows[1].incarnation.timers.wake > wake);
        let confirm = to_port(10001, 201, cookie_iss.wrapping_add(1), F_ACK);
        let a = plain.take(&A_TO_B, &confirm, Syns::Taken, 0, wake);
        stashed.cookie_ack_mtu = 576;
        let b = stashed.take(&A_TO_B, &confirm, Syns::Taken, 0, wake);
        let (ma, mb) = (
            plain.rows[2].incarnation.agreed.receive_mss,
            stashed.rows[2].incarnation.agreed.receive_mss,
        );
        println!(
            "k {k} wake {wake} answers {a:?} {b:?} row 2 {:?} receive_mss {ma} {mb}",
            plain.rows[2].incarnation.state
        );
        if a != b || ma != mb {
            differed = Some(k);
            break;
        }
    }
    assert!(
        differed.is_some(),
        "no step where the stash changed the take"
    );
}
