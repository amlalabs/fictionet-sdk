//! What the reads of a row say in every state of its connection (RFC 9293
//! section 3.3.2): whether it may send, whether its send buffer has room, and
//! how many octets are queued.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_interface_streams::tcp::{TcpHostAnswer, TcpHostCall, TcpName, TcpState};
use fictionet_layer_tcp::{Bound, Ends, Syns};

use crate::common::{A_TO_B, B_TO_A, Host, Opens, drain, made, settle};

const BUFFER: usize = 4096;

/// The reads of the row of `name` with `queued` octets given to SEND and not
/// acknowledged, and no CLOSE or ABORT by the user when `may_send`.
fn reads(h: &Host, name: TcpName, state: TcpState, may_send: bool, queued: usize) {
    assert_eq!(h.row_state(name.row), Some(state));
    assert_eq!(h.row_may_send(name.row), may_send, "{state:?}");
    assert_eq!(
        h.row_can_send(name.row),
        may_send && queued < BUFFER,
        "{state:?} with {queued} octets"
    );
    assert_eq!(h.status(name).map(|s| s.queued), Some(queued), "{state:?}");
}

fn call(h: &mut Host, call: TcpHostCall) {
    assert_eq!(h.host_call(5, call), TcpHostAnswer::Taken);
}

/// A with an active OPEN to B, which listens.
fn opening() -> (Host, TcpName, Host, TcpName) {
    let (mut a, mut b) = (made(BUFFER, 1), made(BUFFER, 2));
    let server = b.listen(0, 80, Bound::Any).unwrap();
    let ends = Ends {
        network: A_TO_B,
        local_port: 10000,
        remote_port: 80,
    };
    let client = a.connect(0, ends, 1).unwrap();
    (a, client, b, server)
}

fn open() -> (Host, TcpName, Host, TcpName) {
    let (mut a, an, mut b, bn) = opening();
    settle(&mut a, &mut b, 1);
    (a, an, b, bn)
}

#[test]
fn before_the_handshake_is_done() {
    let (mut a, an, mut b, bn) = opening();
    reads(&b, bn, TcpState::Listen, false, 0);
    // The OPEN was called and its SYN has not gone.
    reads(&a, an, TcpState::SynSent, false, 0);
    let syns = drain(&mut a, 1);
    reads(&a, an, TcpState::SynSent, false, 0);
    for syn in syns {
        let _ = b.take(&A_TO_B, &syn, Syns::Taken, 0, 1, 0);
    }
    reads(&b, bn, TcpState::SynReceived, false, 0);
    settle(&mut a, &mut b, 1);
    reads(&a, an, TcpState::Established, true, 0);
    reads(&b, bn, TcpState::Established, true, 0);
}

#[test]
fn the_room_is_what_is_not_acknowledged() {
    for peer_closed in [false, true] {
        let (mut a, an, mut b, bn) = open();
        let state = if peer_closed {
            call(&mut b, TcpHostCall::Close { name: bn });
            settle(&mut a, &mut b, 5);
            TcpState::CloseWait
        } else {
            TcpState::Established
        };
        reads(&a, an, state, true, 0);
        assert_eq!(a.write_send_at(5, 0, &[7; 100]), Ok(100));
        reads(&a, an, state, true, 100);
        assert_eq!(a.write_send_at(5, 0, &[7; BUFFER]), Ok(BUFFER - 100));
        reads(&a, an, state, true, BUFFER);
        settle(&mut a, &mut b, 6);
        reads(&a, an, state, true, 0);
    }
}

#[test]
fn after_the_users_close() {
    // A closes first: FIN-WAIT-1, FIN-WAIT-2, TIME-WAIT; B: CLOSE-WAIT, LAST-ACK.
    let (mut a, an, mut b, bn) = open();
    assert_eq!(a.write_send_at(5, 0, &[7; 9]), Ok(9));
    call(&mut a, TcpHostCall::Close { name: an });
    reads(&a, an, TcpState::FinWait1, false, 9);
    settle(&mut a, &mut b, 6);
    // The acknowledged FIN is no octet of the queue.
    reads(&a, an, TcpState::FinWait2, false, 0);
    reads(&b, bn, TcpState::CloseWait, true, 0);
    call(&mut b, TcpHostCall::Close { name: bn });
    // CLOSE-WAIT until the FIN goes, but no more SEND.
    reads(&b, bn, TcpState::CloseWait, false, 0);
    let fins = drain(&mut b, 7);
    reads(&b, bn, TcpState::LastAck, false, 0);
    for fin in fins {
        let _ = a.take(&B_TO_A, &fin, Syns::Taken, 0, 7, 0);
    }
    reads(&a, an, TcpState::TimeWait, false, 0);

    // Both close at once: CLOSING.
    let (mut a, an, mut b, bn) = open();
    call(&mut a, TcpHostCall::Close { name: an });
    call(&mut b, TcpHostCall::Close { name: bn });
    let (from_a, from_b) = (drain(&mut a, 6), drain(&mut b, 6));
    for fin in from_b {
        let _ = a.take(&B_TO_A, &fin, Syns::Taken, 0, 6, 0);
    }
    drop(from_a);
    reads(&a, an, TcpState::Closing, false, 0);
}

/// An ABORT ends the connection at once, while the reset it sends waits.
#[test]
fn closed_with_a_reset_owed() {
    let (mut a, an, _b, _) = open();
    assert_eq!(a.write_send_at(5, 0, &[7; 9]), Ok(9));
    call(&mut a, TcpHostCall::Abort { name: an });
    for sent in [false, true] {
        assert_eq!(a.row_state(0), None, "CLOSED, the reset sent: {sent}");
        assert_eq!(a.status(an), None);
        assert!(!a.row_may_send(0) & !a.row_can_send(0) & !a.row_may_recv(0) & !a.row_ready(0));
        assert_eq!(drain(&mut a, 6).len(), usize::from(!sent));
    }
}
