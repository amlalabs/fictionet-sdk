//! SEND and RECEIVE in place through the one host call: the sender writes
//! into `send_room`, `SendWritten` says how many; the receiver reads
//! `readable`, `ReceiveRead` says how many; STATUS answers what a caller
//! needs.

use fictionet_core::Address;
use fictionet_interface_streams::tcp::{
    TcpError, TcpHostAnswer, TcpHostCall, TcpName, TcpState, TcpStatus,
};

use crate::common::{A, B, Host, Opts, pair, settle};

fn name(h: &Host) -> TcpName {
    TcpName {
        row: 0,
        generation: h.rows[0].generation,
    }
}

fn ready(h: &Host, n: TcpName) -> Vec<u8> {
    let (first, second) = h.readable(n);
    [first, second].concat()
}

/// Writes `data` at the start of the send room and makes the SEND.
fn send(h: &mut Host, now: u64, n: TcpName, data: &[u8]) -> TcpHostAnswer {
    let (first, second) = h.send_room(n);
    let a = first.len().min(data.len());
    first[..a].copy_from_slice(&data[..a]);
    second[..data.len() - a].copy_from_slice(&data[a..]);
    h.host_call(
        now,
        TcpHostCall::SendWritten {
            name: n,
            count: data.len(),
            urgent: false,
        },
    )
}

#[test]
fn written_octets_arrive_and_are_read_in_place() {
    let (mut a, mut b) = pair(Opts::PLAIN, 1);
    let (an, bn) = (name(&a), name(&b));
    assert_eq!(send(&mut a, 2, an, b"hello, in place"), TcpHostAnswer::Taken);
    settle(&mut a, &mut b, 2);
    assert_eq!(ready(&b, bn), b"hello, in place");
    assert_eq!(
        b.host_call(3, TcpHostCall::ReceiveRead { name: bn, count: 6 }),
        TcpHostAnswer::Received(6)
    );
    assert_eq!(ready(&b, bn), b" in place");
    // Reading more than is ready takes what is ready.
    assert_eq!(
        b.host_call(3, TcpHostCall::ReceiveRead { name: bn, count: 100 }),
        TcpHostAnswer::Received(9)
    );
    assert!(ready(&b, bn).is_empty());
}

#[test]
fn a_send_of_more_than_the_room_is_refused_and_takes_nothing() {
    let (mut a, _b) = pair(Opts::PLAIN, 2);
    let an = name(&a);
    let room = a.status(an).expect("live").room;
    let answer = a.host_call(
        2,
        TcpHostCall::SendWritten {
            name: an,
            count: room + 1,
            urgent: false,
        },
    );
    assert_eq!(answer, TcpHostAnswer::Refused(TcpError::InsufficientResources));
    assert_eq!(a.status(an).expect("live").queued, 0);
}

#[test]
fn the_send_room_wraps_and_both_runs_are_sent() {
    let (mut a, mut b) = pair(Opts::PLAIN, 3);
    let (an, bn) = (name(&a), name(&b));
    let capacity = a.status(an).expect("live").room;
    // Move the ring's start forward: send and acknowledge most of it.
    let first: Vec<u8> = (0..capacity - 100).map(|i| (i % 251) as u8).collect();
    assert_eq!(send(&mut a, 2, an, &first), TcpHostAnswer::Taken);
    settle(&mut a, &mut b, 2);
    let got = ready(&b, bn).len();
    assert_eq!(
        b.host_call(3, TcpHostCall::ReceiveRead { name: bn, count: got }),
        TcpHostAnswer::Received(got)
    );
    settle(&mut a, &mut b, 3);
    let room = a.send_room(an);
    let wrapped = !room.1.is_empty() || room.0.len() < capacity;
    let data: Vec<u8> = (0..1000).map(|i| (i % 241) as u8).collect();
    assert_eq!(send(&mut a, 4, an, &data), TcpHostAnswer::Taken);
    settle(&mut a, &mut b, 4);
    assert_eq!(ready(&b, bn), data);
    assert!(wrapped || got < first.len());
}

#[test]
fn status_answers_the_state_queues_and_sockets() {
    let (mut a, mut b) = pair(Opts::PLAIN, 4);
    let (an, bn) = (name(&a), name(&b));
    let before = a.status(an).expect("live");
    assert_eq!(
        before,
        TcpStatus {
            state: TcpState::Established,
            ready: 0,
            queued: 0,
            room: before.room,
            closed_here: false,
            closed_there: false,
            local_address: Address::v4(A),
            local_port: 10000,
            remote_address: Address::v4(B),
            remote_port: 80,
        }
    );
    assert_eq!(send(&mut a, 2, an, b"abc"), TcpHostAnswer::Taken);
    assert_eq!(a.status(an).expect("live").queued, 3);
    assert_eq!(a.status(an).expect("live").room, before.room - 3);
    assert_eq!(
        a.host_call(2, TcpHostCall::Close { name: an }),
        TcpHostAnswer::Taken
    );
    settle(&mut a, &mut b, 2);
    let at_b = b.status(bn).expect("live");
    assert_eq!(at_b.ready, 3);
    assert!(at_b.closed_there);
    assert!(a.status(an).expect("live").closed_here);
    assert_eq!(
        b.host_call(3, TcpHostCall::Status { name: bn }),
        TcpHostAnswer::Status(at_b)
    );
}
