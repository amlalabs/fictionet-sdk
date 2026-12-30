//! A SYN at a TIME-WAIT row on a device of IP MTU `mtu` (RFC 9293 3.6.1
//! MAY-2, RFC 6191) is handed to the listener on the port, which seats the
//! new connection at the device MSS: `Takes::arrive` takes a SYN at a nonzero
//! MTU through `take_general_with_mtu`, and the listener's receive MSS and
//! the MSS option of its SYN,ACK are `device_mss(network, mtu)` (RFC 9293
//! 3.7.1, MUST-67), not the MSS of MTU 0.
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
const F_ACK: u8 = 0x10;

fn settle(a: &mut Host, b: &mut Host, now: u64) {
    let mut out = vec![0u8; 70000];
    for _ in 0..1000 {
        let mut moved = false;
        while let Some(w) = crate::common::pull(a, &mut out, now) {
            let _ = b.take(&A_TO_B, &out[..w.0], Syns::Taken, 0, now);
            moved = true;
        }
        while let Some(w) = crate::common::pull(b, &mut out, now) {
            let _ = a.take(&B_TO_A, &out[..w.0], Syns::Taken, 0, now);
            moved = true;
        }
        if !moved {
            return;
        }
    }
}

/// B closed first and is in TIME-WAIT on row 0; row 1 listens on port 80.
/// Answers B and a fresh ISN for the old peer socket.
fn time_wait_with_listener() -> (Host, u32) {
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
    b.rows[0].close().unwrap();
    settle(&mut a, &mut b, 10);
    a.rows[0].close().unwrap();
    settle(&mut a, &mut b, 20);
    assert_eq!(b.rows[0].incarnation.state, State::TimeWait);
    while b.rows[0].take_report().is_some() {}
    b.listen(1, 80, Bound::Any).unwrap();
    let next = fictionet_layer_tcp::wire(b.rows[0].incarnation.recv.next);
    (b, next.wrapping_add(100_000))
}

#[test]
fn a_time_wait_syn_is_seated_at_the_device_mss() {
    for mtu in [576u32, 1280, 9000] {
        let (mut b, isn) = time_wait_with_listener();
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
        let bytes = header.bytes[..header.len as usize].to_vec();
        assert_eq!(
            b.take_with_mtu(&A_TO_B, &bytes, Syns::Taken, 0, 1_000, mtu),
            Arrived::Row(1),
            "handed to the listener at MTU {mtu}"
        );
        assert_eq!(b.rows[0].incarnation.state, State::Closed);
        assert_eq!(b.rows[1].incarnation.state, State::SynReceived);
        let device = fictionet_layer_tcp::device_mss(&A_TO_B, mtu);
        assert_ne!(
            device,
            fictionet_layer_tcp::device_mss(&A_TO_B, 0),
            "MTU {mtu} differs from MTU 0"
        );
        assert_eq!(
            b.rows[1].incarnation.agreed.receive_mss, device,
            "receive MSS at MTU {mtu}"
        );
        let mut out = vec![0u8; 70000];
        let mut offered = None;
        while let Some((n, net)) = crate::common::pull(&mut b, &mut out, 1_000) {
            let d = segment::decode(&net, &out[..n]).expect("own segment decodes");
            if d.fields.flags & (F_SYN | F_ACK) == (F_SYN | F_ACK) {
                offered = d.options.mss;
            }
        }
        assert_eq!(
            offered.map(u64::from),
            Some(device),
            "SYN,ACK MSS at MTU {mtu}"
        );
    }
}
