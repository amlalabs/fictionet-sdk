//! A SYN to a LAST-ACK row whose timer is due on a device of IP MTU `mtu`:
//! the clock step's tick closes the row (RFC 9293 3.8.3, the user timeout),
//! the SYN then finds the listener on the port, and the listener seats the new
//! connection at the device MSS (RFC 9293 3.7.1, MUST-67). So the arrival at
//! a nonzero MTU is `take_general_with_mtu` at that MTU, not the general path
//! at MTU 0, for a closing row with its timer due.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use crate::common::{Host, Opens, made_rows as made};
use fictionet_layer_tcp::{Arrived, Bound, Ends, State, Syns};
use fictionet_proto_tcp::segment::{self, Network, Outgoing, Summary};

const A: u32 = 0x0a00_0001;
const B: u32 = 0x0a00_0002;
const A_TO_B: Network = Network::V4 {
    source: A,
    destination: B,
};
const B_TO_A: Network = Network::V4 {
    source: B,
    destination: A,
};

const F_SYN: u8 = 0x02;

fn settle(a: &mut Host, b: &mut Host, now: u64) {
    let mut out = vec![0u8; 70000];
    for _ in 0..1000 {
        let mut moved = false;
        while let Some(w) = crate::common::pull(a, &mut out, now) {
            let _ = b.take(&A_TO_B, &out[..w.0], Syns::Taken, now);
            moved = true;
        }
        while let Some(w) = crate::common::pull(b, &mut out, now) {
            let _ = a.take(&B_TO_A, &out[..w.0], Syns::Taken, now);
            moved = true;
        }
        if !moved {
            return;
        }
    }
}

/// Drops everything `h` has to send at `now`.
fn drain(h: &mut Host, now: u64) {
    let mut out = vec![0u8; 70000];
    while crate::common::pull(h, &mut out, now).is_some() {}
}

/// B took A's FIN and closed: row 0 is LAST-ACK with its FIN unacknowledged
/// (A never hears it) and a user timeout of 1 s; row 1 listens on port 80.
/// Answers B and a fresh ISN for the old peer socket.
fn last_ack_with_listener() -> (Host, u32) {
    let mut a = made(1, 65536, 7);
    let mut b = made(2, 65536, 9);
    b.listen(0, 80, Bound::Any).unwrap();
    a.connect(
        0,
        Ends {
            network: A_TO_B,
            local_port: 10000,
            remote_port: 80,
        },
        0,
    )
    .unwrap();
    settle(&mut a, &mut b, 0);
    a.rows[0].close().unwrap();
    settle(&mut a, &mut b, 10);
    assert_eq!(b.rows[0].incarnation.state, State::CloseWait);
    b.rows[0].set_user_timeout(1_000);
    b.rows[0].close().unwrap();
    drain(&mut b, 20);
    assert_eq!(b.rows[0].incarnation.state, State::LastAck);
    while b.rows[0].take_report().is_some() {}
    b.listen(1, 80, Bound::Any).unwrap();
    let next = fictionet_layer_tcp::wire(b.rows[0].incarnation.recv.next);
    (b, next.wrapping_add(100_000))
}

fn syn(isn: u32) -> Vec<u8> {
    let mut options = Summary::absent();
    options.mss = Some(1460);
    let syn = Outgoing {
        source_port: 10000,
        destination_port: 80,
        sequence: isn,
        acknowledgment: 0,
        flags: F_SYN,
        window: 65535,
        urgent: 0,
        options,
    };
    let header = segment::encode(&A_TO_B, &syn, &[]).expect("fits");
    header.bytes[..header.len as usize].to_vec()
}

#[test]
fn a_syn_to_a_due_last_ack_row_is_seated_at_the_device_mss() {
    // Past the user timeout: the row's timer is due when the SYN arrives.
    let at = 100_000;
    for mtu in [576u32, 1280, 9000] {
        let (mut b, isn) = last_ack_with_listener();
        assert!(
            b.rows[0].incarnation.timers.wake <= at,
            "the row's timer is due"
        );
        assert_eq!(
            b.take_with_mtu(&A_TO_B, &syn(isn), Syns::Taken, false, at, mtu),
            Arrived::Row(1),
            "the SYN reaches the listener at MTU {mtu}"
        );
        assert_eq!(b.rows[0].incarnation.state, State::Closed);
        assert_eq!(b.rows[1].incarnation.state, State::SynReceived);
        let device = fictionet_layer_tcp::device_mss(&A_TO_B, mtu);
        assert_eq!(
            b.rows[1].incarnation.agreed.receive_mss, device,
            "receive MSS at MTU {mtu}"
        );

        // The same arrival at MTU 0 seats it at the MSS of MTU 0.
        let (mut z, isn0) = last_ack_with_listener();
        assert_eq!(
            z.take_with_mtu(&A_TO_B, &syn(isn0), Syns::Taken, false, at, 0),
            Arrived::Row(1)
        );
        let zero = fictionet_layer_tcp::device_mss(&A_TO_B, 0);
        assert_eq!(z.rows[1].incarnation.agreed.receive_mss, zero);
        assert_ne!(device, zero, "MTU {mtu} differs from MTU 0");
    }
}
