//! A segment at a TIME-WAIT row that no listener takes (RFC 9293 3.6.1
//! MAY-2, RFC 6191) is handled by the TIME-WAIT row itself. On a device of
//! IP MTU `mtu` that run reads no MTU: the host answers, writes the row and
//! queues output exactly as at MTU 0.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use crate::common::{Host, Opens, made_rows as made};
use fictionet_layer_tcp::{Bound, Ends, State, Syns};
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
const F_FIN: u8 = 0x01;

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

/// B closed first and is in TIME-WAIT on row 0, with or without a listener
/// on port 80 in row 1. Answers B and B's RCV.NXT.
fn time_wait(listener: bool) -> (Host, u32) {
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
    if listener {
        b.listen(1, 80, Bound::Any).unwrap();
    }
    let next = fictionet_layer_tcp::wire(b.rows[0].incarnation.recv.next);
    (b, next)
}

fn segment_bytes(sequence: u32, acknowledgment: u32, flags: u8) -> Vec<u8> {
    let mut options = Summary::absent();
    if flags & F_SYN != 0 {
        options.mss = Some(1460);
    }
    let seg = Outgoing {
        source_port: 10000,
        destination_port: 80,
        sequence,
        acknowledgment,
        flags,
        window: 65535,
        urgent: 0,
        options,
    };
    let header = segment::encode(&A_TO_B, &seg, &[]).expect("fits");
    header.bytes[..header.len as usize].to_vec()
}

fn drain(b: &mut Host, now: u64) -> Vec<Vec<u8>> {
    let mut out = vec![0u8; 70000];
    let mut sent = Vec::new();
    while let Some((n, _)) = crate::common::pull(b, &mut out, now) {
        sent.push(out[..n].to_vec());
    }
    sent
}

#[test]
fn a_retained_time_wait_arrival_reads_no_mtu() {
    // (listener present, sequence offset from RCV.NXT, ack, flags)
    let cases: [(bool, u32, u32, u8); 5] = [
        (false, 100_000, 0, F_SYN),
        (true, 0, 0, F_SYN),
        (true, 0u32.wrapping_sub(1), 0, F_SYN),
        (false, 0u32.wrapping_sub(1), 1, F_ACK | F_FIN),
        (true, 50_000, 1, F_ACK),
    ];
    let mut retained = 0;
    for (listener, offset, ack, flags) in cases {
        for mtu in [576u32, 1280, 9000] {
            let (mut zero, next) = time_wait(listener);
            let (mut device, _) = time_wait(listener);
            let bytes = segment_bytes(next.wrapping_add(offset), ack, flags);
            let at_zero = zero.take_with_mtu(&A_TO_B, &bytes, Syns::Taken, false, 1_000, 0);
            let at_mtu = device.take_with_mtu(&A_TO_B, &bytes, Syns::Taken, false, 1_000, mtu);
            assert_eq!(
                at_zero, at_mtu,
                "answer, case {flags:#x}+{offset} at MTU {mtu}"
            );
            assert_eq!(
                zero.rows[0].incarnation.state, device.rows[0].incarnation.state,
                "row state, case {flags:#x}+{offset} at MTU {mtu}"
            );
            if listener {
                assert_eq!(
                    zero.rows[1].incarnation.state, device.rows[1].incarnation.state,
                    "listener state, case {flags:#x}+{offset} at MTU {mtu}"
                );
            }
            // A SYN handed to the listener is seated at the device MSS
            // (time_wait_handoff_device_mtu); only the retained runs are compared.
            if zero.rows[0].incarnation.state != State::TimeWait {
                continue;
            }
            retained += 1;
            assert_eq!(
                zero.rows[0].incarnation.recv.next, device.rows[0].incarnation.recv.next,
                "RCV.NXT, case {flags:#x}+{offset} at MTU {mtu}"
            );
            assert_eq!(
                drain(&mut zero, 1_000),
                drain(&mut device, 1_000),
                "output, case {flags:#x}+{offset} at MTU {mtu}"
            );
        }
    }
    assert!(retained >= 9, "retained runs: {retained}");
}
