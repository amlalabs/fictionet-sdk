//! `take` reads `cookie_ack_mtu` only where a cookie confirmation is seated on
//! a LISTEN row. A segment whose found row is not LISTEN and stays open
//! through its tick (here: the ESTABLISHED row and its pure ACKs, data and
//! duplicates, through the predicted path and the general one) is taken alike
//! with any MTU in `cookie_ack_mtu`, which it leaves as it found. So on a host
//! that sent a cookie SYN,ACK, `take_with_mtu` at a device MTU answers what
//! `take_with_ce` answers for such a segment.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use crate::common::{Host, Opens, made_rows as made};
use fictionet_layer_tcp::{Arrived, Bound, Syns};
use fictionet_proto_tcp::segment::{self, Network, Outgoing, Summary};

const A: u32 = 0x0a00_0001;
const B: u32 = 0x0a00_0002;
const A_TO_B: Network = Network::V4 {
    source: A,
    destination: B,
};

const F_FIN: u8 = 0x01;
const F_SYN: u8 = 0x02;
const F_RST: u8 = 0x04;
const F_PSH: u8 = 0x08;
const F_ACK: u8 = 0x10;

fn to_port(port: u16, seq: u32, ack: u32, flags: u8, text: &[u8]) -> Vec<u8> {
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
    let header = segment::encode(&A_TO_B, &out, text).expect("fits");
    let mut v = header.bytes[..header.len as usize].to_vec();
    v.extend_from_slice(text);
    v
}

/// What the host sends: each segment's sequence, acknowledgment, flags and length.
fn drain(h: &mut Host, now: u64) -> Vec<(u32, u32, u8, usize)> {
    let mut out = vec![0u8; 70000];
    let mut got = Vec::new();
    while let Some((n, net)) = crate::common::pull(h, &mut out, now) {
        let d = segment::decode(&net, &out[..n]).expect("own segment decodes");
        got.push((
            d.fields.sequence,
            d.fields.acknowledgment,
            d.fields.flags,
            n,
        ));
        if got.len() > 64 {
            break;
        }
    }
    got
}

/// Row fields a difference in the take would show in.
fn probe(h: &Host) -> Vec<String> {
    h.rows
        .iter()
        .map(|r| {
            format!(
                "{:?} {} {} {} {} {} {:?} {}",
                r.incarnation.state,
                r.incarnation.send.una,
                r.incarnation.send.next,
                r.incarnation.recv.next,
                r.incarnation.agreed.receive_mss,
                r.incarnation.agreed.send_mss,
                r.incarnation.idle,
                r.incarnation.timers.wake,
            )
        })
        .collect()
}

/// A host on port 80: row 0 ESTABLISHED with port 10000 (answers the peer's
/// next sequence and our next sequence), a cookie SYN,ACK sent to port 10001
/// (its ISS), and row 1 listening.
fn host(mtu: u32) -> (Host, u32, u32, u32) {
    let mut host = made(2, 2048, 9);
    host.set_cookie_key(fictionet_core::CookieKey::new([11; 32]));
    host.listen(0, 80, Bound::Any).unwrap();
    assert_eq!(
        host.take(
            &A_TO_B,
            &to_port(10000, 100, 0, F_SYN, &[]),
            Syns::Taken,
            0,
            0
        ),
        Arrived::Row(0)
    );
    let iss0 = drain(&mut host, 0)[0].0;
    assert_eq!(
        host.take(
            &A_TO_B,
            &to_port(10000, 101, iss0.wrapping_add(1), F_ACK, &[]),
            Syns::Taken,
            0,
            0
        ),
        Arrived::Row(0)
    );
    drain(&mut host, 0);
    assert_eq!(
        host.take_with_mtu(
            &A_TO_B,
            &to_port(10001, 200, 0, F_SYN, &[]),
            Syns::Taken,
            0,
            1,
            mtu
        ),
        Arrived::Cookie
    );
    let cookie_iss = drain(&mut host, 1)[0].0;
    host.listen(1, 80, Bound::Any).unwrap();
    (host, 101, iss0.wrapping_add(1), cookie_iss)
}

#[test]
fn a_segment_to_an_open_row_reads_no_stash() {
    let flag_sets = [F_ACK, F_ACK | F_PSH, F_ACK | F_FIN, F_ACK, F_ACK];
    let mut state = 0x2545_f491_4f6c_dd1du64;
    let mut next = move || {
        state = state
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        state >> 33
    };
    let mut checked = 0usize;
    for mtu in [576u32, 1280, 1500, 9000] {
        for _ in 0..20 {
            let (mut plain, mut rcv, snd, _) = host(mtu);
            let (mut stashed, _, _, _) = host(mtu);
            let (mut routed, _, _, _) = host(mtu);
            let mut now = 2u64;
            for _ in 0..60u64 {
                now += next() % 400;
                let flags = flag_sets[(next() as usize) % flag_sets.len()];
                let seq = if next() % 4 == 0 {
                    rcv.wrapping_sub(next() as u32 % 50)
                } else {
                    rcv
                };
                let ack = if next() % 5 == 0 {
                    snd.wrapping_sub(1)
                } else {
                    snd
                };
                let text: &[u8] = if next() % 2 == 0 { b"text" } else { &[] };
                let bytes = to_port(10000, seq, ack, flags, text);
                if plain.rows[0].incarnation.state != fictionet_layer_tcp::State::Established {
                    break;
                }
                // `take` with the stash at 0, and with `mtu` in it.
                let a = plain.take(&A_TO_B, &bytes, Syns::Taken, 0, now);
                stashed.cookie_ack_mtu = mtu;
                let b = stashed.take(&A_TO_B, &bytes, Syns::Taken, 0, now);
                assert_eq!(a, b, "the same answer with {mtu} in the stash");
                assert_eq!(stashed.cookie_ack_mtu, mtu, "the stash left as it was");
                stashed.cookie_ack_mtu = 0;
                // The arrival at the device MTU answers as `take_with_ce`.
                let c = routed.take_with_mtu(&A_TO_B, &bytes, Syns::Taken, 0, now, mtu);
                assert_eq!(a, c, "take_with_mtu at {mtu} answers as take_with_ce");
                assert_eq!(probe(&plain), probe(&stashed), "the same rows");
                assert_eq!(
                    probe(&plain),
                    probe(&routed),
                    "the same rows at the device MTU"
                );
                let (da, db, dc) = (
                    drain(&mut plain, now),
                    drain(&mut stashed, now),
                    drain(&mut routed, now),
                );
                assert_eq!(da, db, "the same segments sent");
                assert_eq!(da, dc, "the same segments sent at the device MTU");
                if seq == rcv && flags & (F_FIN | F_SYN | F_RST) == 0 {
                    rcv = rcv.wrapping_add(text.len() as u32);
                }
                checked += 1;
            }
        }
    }
    assert!(checked > 1000, "checked {checked} segments");
}

/// The frame is about the hook: a confirmation the found LISTEN row seats
/// reads the stash, so there the two takes differ.
#[test]
fn a_confirmation_on_the_listener_reads_the_stash() {
    let (mut plain, _, _, cookie_iss) = host(576);
    let (mut stashed, _, _, _) = host(576);
    let confirm = to_port(10001, 201, cookie_iss.wrapping_add(1), F_ACK, &[]);
    assert_eq!(
        plain.take(&A_TO_B, &confirm, Syns::Taken, 0, 2),
        Arrived::Row(1)
    );
    stashed.cookie_ack_mtu = 576;
    assert_eq!(
        stashed.take(&A_TO_B, &confirm, Syns::Taken, 0, 2),
        Arrived::Row(1)
    );
    assert_ne!(
        plain.rows[1].incarnation.agreed.receive_mss,
        stashed.rows[1].incarnation.agreed.receive_mss,
        "seated at the stash's MTU"
    );
    let _ = F_RST;
}
