//! An ACK that confirms a cookie opens a connection with the receive MSS of the
//! device MTU (RFC 9293 section 3.7.1, MUST-67).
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

const F_SYN: u8 = 0x02;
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
        if got.len() > 64 {
            break;
        }
    }
    got
}

/// A host on port 80 whose one row holds a connection, so a new SYN gets a
/// cookie; row 1 listens once the cookie is out.
fn full_port() -> Host {
    let mut host = made(2, 2048, 9);
    host.set_cookie_key(fictionet_core::CookieKey::new([11; 32]));
    host.listen(0, 80, Bound::Any).unwrap();
    assert_eq!(
        host.take(
            &A_TO_B,
            &to_listener(10000, 100, 0, F_SYN, &[]),
            Syns::Taken,
            0,
            0,
            0
        ),
        Arrived::Row(0)
    );
    drain(&mut host, 0);
    host
}

#[test]
fn a_confirmed_cookie_is_seated_at_the_device_mtu() {
    for mtu in [576u32, 1280, 1500] {
        let mut host = full_port();
        assert_eq!(
            host.take(
                &A_TO_B,
                &to_listener(10001, 200, 0, F_SYN, &[]),
                Syns::Taken,
                0,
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
        assert_eq!(
            host.take(&A_TO_B, &confirm, Syns::Taken, 0, 2, mtu),
            Arrived::Row(1)
        );
        let row = &host.rows[1];
        assert_eq!(
            row.incarnation.agreed.receive_mss,
            u64::from(mtu) - 40,
            "the MSS of the device MTU {mtu}"
        );
        drain(&mut host, 2);
    }
}
