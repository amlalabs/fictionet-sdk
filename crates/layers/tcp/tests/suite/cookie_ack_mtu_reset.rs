//! `cookie_ack_mtu` holds a device MTU only inside `take_cookie_ack`'s call
//! to `take`: `Tcp::new` sets it to 0, and every call leaves it at 0, with
//! or without a cookie key, at every device MTU, on every route a segment
//! takes (SYN, cookie confirmation, RST, FIN, data, CE, short and corrupt
//! segments) and after the host's own sends.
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
const F_ACK: u8 = 0x10;

fn to_listener(port: u16, seq: u32, ack: u32, flags: u8, text: &[u8]) -> Vec<u8> {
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

/// Sends what the host owes; answers each segment's sequence and flags.
fn drain(h: &mut Host, now: u64) -> Vec<(u32, u8)> {
    let mut out = vec![0u8; 70000];
    let mut got = Vec::new();
    while let Some((n, net)) = crate::common::pull(h, &mut out, now) {
        let d = segment::decode(&net, &out[..n]).expect("own segment decodes");
        got.push((d.fields.sequence, d.fields.flags));
        assert_eq!(h.cookie_ack_mtu, 0, "after a pull");
        if got.len() > 64 {
            break;
        }
    }
    got
}

/// A host on port 80 whose one row holds a connection, so a new SYN gets a
/// cookie; row 1 listens once the cookie is out.
fn full_port(keyed: bool) -> Host {
    let mut host = made(2, 2048, 9);
    assert_eq!(host.cookie_ack_mtu, 0, "after Tcp::new");
    if keyed {
        host.set_cookie_key(fictionet_core::CookieKey::new([11; 32]));
    }
    assert_eq!(host.cookie_ack_mtu, 0, "after set_cookie_key");
    host.listen(0, 80, Bound::Any).unwrap();
    assert_eq!(
        host.take(
            &A_TO_B,
            &to_listener(10000, 100, 0, F_SYN, &[]),
            Syns::Taken,
            0,
            0
        ),
        Arrived::Row(0)
    );
    drain(&mut host, 0);
    host
}

/// One take at `mtu`, then the check.
fn take(host: &mut Host, bytes: &[u8], ce: bool, now: u64, mtu: u32) -> Arrived {
    let arrived = host.take_with_mtu(
        &A_TO_B,
        bytes,
        Syns::Taken,
        if ce { 3 } else { 0 },
        now,
        mtu,
    );
    assert_eq!(
        host.cookie_ack_mtu,
        0,
        "after take_with_mtu at mtu {mtu}, ce {ce}, {} octets",
        bytes.len()
    );
    arrived
}

#[test]
fn a_confirmed_cookie_is_seated_at_the_device_mtu_and_the_stash_is_cleared() {
    for mtu in [576u32, 1280, 1500] {
        let mut host = full_port(true);
        assert_eq!(
            take(
                &mut host,
                &to_listener(10001, 200, 0, F_SYN, &[]),
                false,
                1,
                mtu
            ),
            Arrived::Cookie
        );
        let [(iss, _)] = drain(&mut host, 1)[..] else {
            panic!("one cookie SYN,ACK");
        };
        host.listen(1, 80, Bound::Any).unwrap();
        let confirm = to_listener(10001, 201, iss.wrapping_add(1), F_ACK, &[]);
        assert_eq!(take(&mut host, &confirm, false, 2, mtu), Arrived::Row(1));
        let row = &host.rows[1];
        assert_eq!(
            row.incarnation.agreed.receive_mss,
            u64::from(mtu) - 40,
            "the confirmation read the device MTU through the stash"
        );
        drain(&mut host, 2);
    }
}

#[test]
fn every_route_leaves_the_stash_at_zero() {
    let flag_sets = [
        F_SYN,
        F_ACK,
        F_SYN | F_ACK,
        F_RST,
        F_RST | F_ACK,
        F_FIN | F_ACK,
        F_FIN,
        0,
        F_SYN | F_RST,
        F_SYN | F_FIN,
    ];
    let mut state = 0x9e37_79b9_7f4a_7c15u64;
    let mut next = move || {
        state = state
            .wrapping_mul(6_364_136_223_846_793_005)
            .wrapping_add(1_442_695_040_888_963_407);
        state >> 33
    };
    for keyed in [false, true] {
        for mtu in [0u32, 1, 576, 1280, 1500, 9000, u32::MAX] {
            let mut host = full_port(keyed);
            let mut now = 1u64;
            // A cookie (or, without a key, nothing), then the listener.
            take(
                &mut host,
                &to_listener(10001, 200, 0, F_SYN, &[]),
                false,
                now,
                mtu,
            );
            let iss = drain(&mut host, now).first().map_or(0, |s| s.0);
            host.listen(1, 80, Bound::Any).unwrap();
            for round in 0..400u64 {
                now += next() % 3_000;
                let port = 10001 + (next() % 4) as u16;
                let flags = flag_sets[(next() as usize) % flag_sets.len()];
                let seq = if next() % 2 == 0 { 201 } else { next() as u32 };
                let ack = if next() % 2 == 0 {
                    iss.wrapping_add(1)
                } else {
                    next() as u32
                };
                let text: &[u8] = if next() % 3 == 0 { b"text" } else { &[] };
                let mut bytes = to_listener(port, seq, ack, flags, text);
                match next() % 6 {
                    // A segment cut short, below and above the fixed header.
                    0 => bytes.truncate((next() as usize) % 24),
                    // A corrupt checksum.
                    1 => bytes[16] ^= 0x5a,
                    _ => {}
                }
                let ce = next() % 4 == 0;
                take(&mut host, &bytes, ce, now, mtu);
                if round % 7 == 0 {
                    drain(&mut host, now);
                }
                if round % 50 == 0 {
                    host.too_large_chosen(now, crate::icmp::Limit::PathMtu(576));
                    assert_eq!(host.cookie_ack_mtu, 0, "after too_large_chosen");
                    drain(&mut host, now);
                }
            }
        }
    }
}
