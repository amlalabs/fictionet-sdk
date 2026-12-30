//! A segment to a SYN-RECEIVED row whose SYN,ACK timer is due and has reached
//! R2 (RFC 9293 3.8.3), on a device of IP MTU `mtu`. The arrival's tick gives
//! the passive open up and returns the row to LISTEN; the segment is then
//! taken by that listener:
//!
//! * a SYN: the listener seats it at the device MSS (RFC 9293 3.7.1,
//!   MUST-67), so the arrival at a nonzero MTU is `take_general_with_mtu` at
//!   that MTU, not the general path at MTU 0;
//! * an ACK without SYN: the listener answers it with a reset, the same at
//!   every MTU, with or without a cookie SYN,ACK sent before (`take_with_ce`
//!   or the cookie stash, whose general path reads no MTU here).
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use crate::common::{Host, Opens, made_rows as made};
use fictionet_layer_tcp::{Arrived, Bound, State, Syns};
use fictionet_proto_tcp::segment::{self, Network, Outgoing, Summary};

const A: u32 = 0x0a00_0001;
const B: u32 = 0x0a00_0002;
const A_TO_B: Network = Network::V4 {
    source: A,
    destination: B,
};

const F_SYN: u8 = 0x02;
const F_RST: u8 = 0x04;
const F_ACK: u8 = 0x10;

fn to_listener(port: u16, seq: u32, ack: u32, flags: u8) -> Vec<u8> {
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
        window: 65535,
        urgent: 0,
        options,
    };
    let header = segment::encode(&A_TO_B, &out, &[]).expect("fits");
    header.bytes[..header.len as usize].to_vec()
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

/// Row 0 listens on port 80 and takes a SYN from port 10000 into
/// SYN-RECEIVED; its SYN,ACK goes unanswered until the timer that has
/// reached R2. With `cookie`, a cookie key is set and a cookie SYN,ACK is
/// sent to port 10001 first. Answers the host, the time the R2 timer is due
/// (nothing has run at it), and the SYN,ACK's ISS.
fn due_r2(mtu: u32, cookie: bool) -> (Host, u64, u32) {
    let mut b = made(1, 65536, 9);
    b.set_device_mtu(mtu);
    if cookie {
        b.set_cookie_key(fictionet_core::CookieKey::new([11; 32]));
    }
    b.listen(0, 80, Bound::Any).unwrap();
    assert_eq!(
        b.take_with_mtu(
            &A_TO_B,
            &to_listener(10000, 100, 0, F_SYN),
            Syns::Taken,
            0,
            1,
            mtu
        ),
        Arrived::Row(0)
    );
    assert_eq!(b.rows[0].incarnation.state, State::SynReceived);
    let iss = drain(&mut b, 1)[0].0;
    if cookie {
        assert_eq!(
            b.take_with_mtu(
                &A_TO_B,
                &to_listener(10001, 200, 0, F_SYN),
                Syns::Taken,
                0,
                2,
                mtu
            ),
            Arrived::Cookie
        );
        drain(&mut b, 2);
    }
    let mut fired = 0;
    loop {
        let r = b.rows[0].incarnation;
        assert_eq!(
            r.state,
            State::SynReceived,
            "still SYN-RECEIVED after {fired} timeouts"
        );
        let at = r.timers.retransmit;
        if r.retrans.retransmissions >= 3 && r.retrans.retry_since + 180_000 <= at {
            assert!(r.timers.wake <= at, "the row's timer is due at the R2 time");
            return (b, at, iss);
        }
        drain(&mut b, at);
        fired += 1;
        assert!(fired < 100, "R2 comes");
    }
}

#[test]
fn a_syn_to_a_due_r2_syn_received_row_is_seated_at_the_device_mss() {
    for cookie in [false, true] {
        let zero = fictionet_layer_tcp::device_mss(&A_TO_B, 0);
        let (mut z, at0, _) = due_r2(0, cookie);
        assert_eq!(
            z.take_with_mtu(
                &A_TO_B,
                &to_listener(10000, 5000, 0, F_SYN),
                Syns::Taken,
                0,
                at0,
                0
            ),
            Arrived::Row(0)
        );
        assert_eq!(z.rows[0].incarnation.state, State::SynReceived);
        assert_eq!(z.rows[0].incarnation.agreed.receive_mss, zero);
        for mtu in [576u32, 1280, 9000] {
            let (mut b, at, _) = due_r2(mtu, cookie);
            assert_eq!(
                b.take_with_mtu(
                    &A_TO_B,
                    &to_listener(10000, 5000, 0, F_SYN),
                    Syns::Taken,
                    0,
                    at,
                    mtu
                ),
                Arrived::Row(0),
                "the SYN reaches the row back in LISTEN at MTU {mtu}"
            );
            let r = b.rows[0].incarnation;
            assert_eq!(r.state, State::SynReceived, "a new passive open");
            assert_eq!(
                fictionet_layer_tcp::wire(r.recv.next),
                5001,
                "the new SYN's sequence"
            );
            let device = fictionet_layer_tcp::device_mss(&A_TO_B, mtu);
            assert_eq!(r.agreed.receive_mss, device, "receive MSS at MTU {mtu}");
            assert_ne!(device, zero, "MTU {mtu} differs from MTU 0");
        }
    }
}

#[test]
fn an_ack_to_a_due_r2_syn_received_row_is_reset_alike_at_every_mtu() {
    for cookie in [false, true] {
        for ce in [false, true] {
            let (mut z, at0, iss0) = due_r2(0, cookie);
            let ack0 = to_listener(10000, 101, iss0.wrapping_add(1), F_ACK);
            let a0 = z.take_with_mtu(&A_TO_B, &ack0, Syns::Taken, if ce { 3 } else { 0 }, at0, 0);
            assert_eq!(
                z.rows[0].incarnation.state,
                State::Listen,
                "R2 gave the open up"
            );
            let sent0 = drain(&mut z, at0);
            assert_eq!(sent0.len(), 1, "one answer");
            assert_eq!(sent0[0].2 & F_RST, F_RST, "the listener resets the ACK");
            for mtu in [576u32, 1280, 9000] {
                // The same host taken at MTU 0 and at its device MTU.
                let (mut w, at, iss) = due_r2(mtu, cookie);
                let (mut b, _, _) = due_r2(mtu, cookie);
                let ack = to_listener(10000, 101, iss.wrapping_add(1), F_ACK);
                let aw = w.take_with_mtu(&A_TO_B, &ack, Syns::Taken, if ce { 3 } else { 0 }, at, 0);
                let a =
                    b.take_with_mtu(&A_TO_B, &ack, Syns::Taken, if ce { 3 } else { 0 }, at, mtu);
                assert_eq!(
                    a, aw,
                    "the same answer at MTU {mtu} (cookie {cookie}, CE {ce})"
                );
                assert_eq!(a, a0, "the answer of a host of MTU 0");
                assert_eq!(probe(&b), probe(&w), "the same rows at MTU {mtu}");
                assert_eq!(b.cookie_ack_mtu, 0, "the stash left at 0");
                let sent = drain(&mut w, at);
                assert_eq!(sent.len(), 1, "one answer");
                assert_eq!(sent[0].2 & F_RST, F_RST, "the listener resets the ACK");
                assert_eq!(drain(&mut b, at), sent, "the same reset at MTU {mtu}");
            }
        }
    }
}
