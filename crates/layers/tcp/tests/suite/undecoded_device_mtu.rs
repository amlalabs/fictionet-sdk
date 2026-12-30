//! A segment that does not decode (too short, Data Offset below 5 or past the
//! segment, bad checksum) is dropped at the decode on every route of
//! `take_with_mtu`, before any row reads the MTU: at every device MTU it
//! answers what `take_with_ce` answers and leaves the host as `take_with_ce`
//! does, with or without a cookie SYN,ACK sent before (the cookie stash route
//! for an ACK without SYN and RST), with and without CE, whatever its flags.
//! `TcpLayerArriveSynMtu.take_with_mtu_of_take_with_ce_undecoded`.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use crate::common::{Host, Opens, fix, made_rows as made};
use fictionet_layer_tcp::{Arrived, Bound, State, Syns};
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

fn to_port(port: u16, seq: u32, ack: u32, flags: u8, text: &[u8]) -> Vec<u8> {
    let mut options = Summary::absent();
    if flags & F_SYN != 0 {
        options.mss = Some(1460);
    }
    let out = Outgoing {
        source_port: port,
        destination_port: 80,
        sequence: seq,
        acknowledgment: ack,
        flags,
        window: 4096,
        urgent: 0,
        options,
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
                "{:?} {} {} {} {} {} {:?} {} {}",
                r.incarnation.state,
                r.incarnation.send.una,
                r.incarnation.send.next,
                r.incarnation.recv.next,
                r.incarnation.agreed.receive_mss,
                r.incarnation.agreed.send_mss,
                r.incarnation.idle,
                r.incarnation.timers.wake,
                r.now,
            )
        })
        .collect()
}

/// Row 0 listens on port 80 and takes a SYN from port 10000 into
/// SYN-RECEIVED; row 1 listens on port 80. With `cookie`, a cookie key is set
/// and a cookie SYN,ACK goes to port 10001 (`cookie_sent_at` is set).
/// Answers the host and the ISS of row 0's SYN,ACK.
fn host(mtu: u32, cookie: bool) -> (Host, u32) {
    let mut h = made(2, 2048, 9);
    h.set_device_mtu(mtu);
    if cookie {
        h.set_cookie_key(fictionet_core::CookieKey::new([11; 32]));
    }
    h.listen(0, 80, Bound::Any).unwrap();
    assert_eq!(
        h.take_with_mtu(
            &A_TO_B,
            &to_port(10000, 100, 0, F_SYN, &[]),
            Syns::Taken,
            0,
            0,
            mtu
        ),
        Arrived::Row(0)
    );
    let iss = drain(&mut h, 0)[0].0;
    if cookie {
        // Row 1 is free but not listening: the SYN is answered with a cookie.
        assert_eq!(
            h.take_with_mtu(
                &A_TO_B,
                &to_port(10001, 200, 0, F_SYN, &[]),
                Syns::Taken,
                0,
                1,
                mtu
            ),
            Arrived::Cookie
        );
        drain(&mut h, 1);
    }
    h.listen(1, 80, Bound::Any).unwrap();
    (h, iss)
}

/// Segments that do not decode, built from a decodable one with `flags`.
fn undecoded(port: u16, seq: u32, ack: u32, flags: u8) -> Vec<Vec<u8>> {
    let good = to_port(port, seq, ack, flags, b"text");
    let mut out = Vec::new();
    // Too short: the first octets only, the flags octet kept when present.
    out.push(good[..10].to_vec());
    out.push(good[..19].to_vec());
    // Bad checksum.
    let mut bad = good.clone();
    bad[16] ^= 0x5a;
    out.push(bad);
    // Data Offset below 5, checksum fixed.
    let mut small = good.clone();
    small[12] = (4 << 4) | (small[12] & 0x0f);
    fix(&A_TO_B, &mut small);
    out.push(small);
    // Data Offset past the segment, checksum fixed.
    let mut beyond = good[..20].to_vec();
    beyond[12] = (15 << 4) | (beyond[12] & 0x0f);
    fix(&A_TO_B, &mut beyond);
    out.push(beyond);
    out
}

#[test]
fn an_undecoded_segment_arrives_at_the_device_mtu_as_take_with_ce_answers() {
    let flag_sets = [
        0,
        F_SYN,
        F_SYN | F_ACK,
        F_ACK,
        F_ACK | F_RST,
        F_RST,
        F_ACK | F_FIN,
        F_FIN,
    ];
    let mut checked = 0usize;
    for mtu in [576u32, 1280, 1500, 9000] {
        for cookie in [false, true] {
            for ce in [false, true] {
                for &flags in &flag_sets {
                    for port in [10000u16, 10001, 10002] {
                        let (probe_host, iss) = host(mtu, cookie);
                        assert_eq!(probe_host.rows[0].incarnation.state, State::SynReceived);
                        for bytes in undecoded(port, 101, iss.wrapping_add(1), flags) {
                            assert!(
                                segment::decode_received(&A_TO_B, &bytes).is_err(),
                                "the segment does not decode"
                            );
                            let (mut plain, _) = host(mtu, cookie);
                            let (mut routed, _) = host(mtu, cookie);
                            let now = 5;
                            let a = plain.take_with_ce(
                                &A_TO_B,
                                &bytes,
                                Syns::Taken,
                                if ce { 3 } else { 0 },
                                now,
                            );
                            let b = routed.take_with_mtu(
                                &A_TO_B,
                                &bytes,
                                Syns::Taken,
                                if ce { 3 } else { 0 },
                                now,
                                mtu,
                            );
                            assert_eq!(a, Arrived::Dropped, "dropped at the decode");
                            assert_eq!(a, b, "the same answer at MTU {mtu}");
                            assert_eq!(probe(&plain), probe(&routed), "the same rows at MTU {mtu}");
                            assert_eq!(routed.cookie_ack_mtu, 0, "the stash left at 0");
                            assert_eq!(plain.cookie_sent_at, routed.cookie_sent_at);
                            assert_eq!(
                                drain(&mut plain, now),
                                drain(&mut routed, now),
                                "the same segments sent at MTU {mtu}"
                            );
                            checked += 1;
                        }
                    }
                }
            }
        }
    }
    assert!(checked > 900, "checked {checked} segments");
}
