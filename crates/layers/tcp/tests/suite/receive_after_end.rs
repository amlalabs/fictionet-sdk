//! RECEIVE once the connection has ended (RFC 9293 section 3.6.1: "The
//! normal TCP close sequence delivers buffered data reliably in both
//! directions"): in CLOSED it gives the octets received in order, then why
//! the connection ended, for as long as the name stands. ABORT and a name
//! given up discard them.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_core::layer::{Pulled, Takes};
use fictionet_interface_streams::tcp::{TcpError, TcpHostAnswer, TcpHostCall, TcpName, TcpState};
use fictionet_layer_tcp::{Bound, Ends, State, Syns};

use crate::common::{
    A_TO_B, F_ACK, F_RST, F_SYN, Host, Opens, Opts, drain, icmp_error, made, made_rows, pair,
    seq_of, settle, text_at, with_flags,
};

const TEXT: &[u8] = b"unread";

fn name(h: &Host) -> TcpName {
    TcpName {
        row: 0,
        generation: h.rows[0].generation,
    }
}

fn close(h: &mut Host, now: u64) {
    let name = name(h);
    assert_eq!(
        h.host_call(now, TcpHostCall::Close { name }),
        TcpHostAnswer::Taken
    );
}

/// A pair with `TEXT` from A received, acknowledged and unread at B.
fn unread() -> (Host, Host) {
    let (mut a, mut b) = pair(Opts::PLAIN, 1);
    assert_eq!(a.write_send_at(2, 0, TEXT), Ok(TEXT.len()));
    settle(&mut a, &mut b, 2);
    assert_eq!(a.rows[0].send_buffer.len, 0, "acknowledged");
    (a, b)
}

/// The row of `h` is CLOSED; RECEIVE gives `TEXT` in two parts, then `end`
/// every time, by the host call and by the copying read.
fn gives_text_then(h: &mut Host, now: u64, end: TcpError) {
    let name = name(h);
    assert_eq!(h.rows[0].incarnation.state, State::Closed);
    assert_eq!(h.row_unread(0), TEXT.len());
    assert!(h.row_ready(0) & h.row_may_recv(0));
    assert!(!h.row_may_send(0) & !h.row_can_send(0));
    assert_eq!(h.status(name), None, "STATUS: no connection");
    assert_eq!(h.read_refusal(name), None);
    assert_eq!(h.readable(name).0, TEXT);
    let receive = |h: &mut Host, count| h.host_call(now, TcpHostCall::ReceiveRead { name, count });
    assert_eq!(receive(h, 0), TcpHostAnswer::Received(0));
    assert_eq!(receive(h, 2), TcpHostAnswer::Received(2));
    let mut out = [0; 2];
    assert_eq!(h.read_recv_at(now, 0, &mut out).map(|r| r.0), Ok(2));
    assert_eq!(out, TEXT[2..4]);
    assert_eq!(h.readable(name).0, &TEXT[4..]);
    assert_eq!(receive(h, 64), TcpHostAnswer::Received(TEXT.len() - 4));
    ends(h, now, end);
}

/// RECEIVE answers `end`, however it is made and however often.
fn ends(h: &mut Host, now: u64, end: TcpError) {
    let name = name(h);
    for _ in 0..2 {
        assert!(!h.row_ready(0) & !h.row_may_recv(0));
        assert_eq!(h.readable(name), (&[][..], &[][..]));
        assert_eq!(h.read_refusal(name), Some(end));
        assert_eq!(h.read_recv_at(now, 0, &mut [0; 4]), Err(end));
        for count in [0, 1] {
            assert_eq!(
                h.host_call(now, TcpHostCall::ReceiveRead { name, count }),
                TcpHostAnswer::Refused(end)
            );
        }
        // Taking the reports changes nothing.
        take_reports(h, now);
    }
}

fn take_reports(h: &mut Host, now: u64) {
    while !matches!(Takes::pull(h, now), Pulled::Nothing) {}
}

#[test]
fn last_ack_acknowledged() {
    let (mut a, mut b) = unread();
    close(&mut a, 3);
    settle(&mut a, &mut b, 3);
    close(&mut b, 4);
    settle(&mut a, &mut b, 4);
    gives_text_then(&mut b, 5, TcpError::ConnectionClosing);
}

#[test]
fn time_wait_over() {
    let (mut a, mut b) = unread();
    close(&mut b, 3);
    settle(&mut a, &mut b, 3);
    close(&mut a, 4);
    settle(&mut a, &mut b, 4);
    assert_eq!(b.rows[0].incarnation.state, State::TimeWait);
    let over = b.rows[0].incarnation.timers.time_wait;
    assert!(drain(&mut b, over).is_empty());
    gives_text_then(&mut b, over, TcpError::ConnectionClosing);
}

#[test]
fn reset_in_each_synchronized_state() {
    // B's CLOSE before the reset, and A's FIN before it.
    for (closed, fin) in [(false, false), (true, false), (false, true), (true, true)] {
        let (mut a, mut b) = unread();
        if closed {
            close(&mut b, 3);
            settle(&mut a, &mut b, 3);
        }
        if fin {
            close(&mut a, 4);
            settle(&mut a, &mut b, 4);
        }
        // An ACK of A's at RCV.NXT, made a reset.
        let reset = crate::common::pure_ack(&A_TO_B, &a, a.rows[0].incarnation.recv.next, 0, F_ACK);
        let reset = with_flags(&A_TO_B, &reset, F_RST, 0);
        let _ = b.take(&A_TO_B, &reset, Syns::Taken, 0, 5, 0);
        let end = if fin {
            TcpError::ConnectionClosing
        } else {
            TcpError::ConnectionReset
        };
        gives_text_then(&mut b, 5, end);
    }
}

#[test]
fn user_timeout_and_retransmission_limit() {
    for user_timeout in [true, false] {
        let (_a, mut b) = unread();
        if user_timeout {
            b.rows[0].set_user_timeout(5_000);
        }
        assert_eq!(b.write_send_at(2, 0, b"lost"), Ok(4));
        let mut now = 3;
        while b.rows[0].incarnation.state != State::Closed {
            assert!(now < 1_000_000, "the connection never gave up");
            drain(&mut b, now);
            now += 1_000;
        }
        assert_eq!(now < 10_000, user_timeout);
        gives_text_then(&mut b, now, TcpError::ConnectionTimedOut);
    }
}

#[test]
fn unanswered_keep_alives() {
    let (_a, mut b) = unread();
    b.rows[0].set_keep_alive(1_000);
    b.rows[0].set_keep_alive_intvl(1_000);
    let mut now = 3;
    while b.rows[0].incarnation.state != State::Closed {
        assert!(now < 1_000_000, "the connection never gave up");
        drain(&mut b, now);
        now += 1_000;
    }
    gives_text_then(&mut b, now, TcpError::ConnectionTimedOut);
}

#[test]
fn refused_before_the_handshake_finished() {
    let ends_at = Ends {
        network: A_TO_B,
        local_port: 10000,
        remote_port: 80,
    };
    // A reset from a closed port.
    let (mut a, mut b) = (made(4096, 1), made(4096, 2));
    a.connect(0, ends_at, 1).unwrap();
    settle(&mut a, &mut b, 1);
    assert_eq!(a.rows[0].incarnation.state, State::Closed);
    ends(&mut a, 2, TcpError::ConnectionRefused);

    // A hard ICMP error: port unreachable.
    let mut a = made(4096, 1);
    a.connect(0, ends_at, 1).unwrap();
    let syn = drain(&mut a, 1).remove(0);
    icmp_error(
        &mut a,
        0,
        fictionet_interface_datagrams::IcmpMessage {
            kind: 3,
            code: 3,
            rest: [0; 4],
        },
        seq_of(&syn),
    );
    assert_eq!(a.rows[0].incarnation.state, State::Closed);
    ends(&mut a, 2, TcpError::ConnectionRefused);
}

#[test]
fn abort_discards_at_once() {
    for fin in [false, true] {
        let (mut a, mut b) = unread();
        if fin {
            close(&mut a, 3);
            settle(&mut a, &mut b, 3);
        }
        let name = name(&b);
        assert_eq!(
            b.host_call(4, TcpHostCall::Abort { name }),
            TcpHostAnswer::Taken
        );
        assert_eq!(b.row_unread(0), 0);
        ends(&mut b, 4, TcpError::ConnectionDoesNotExist);
    }
}

#[test]
fn a_released_name_reads_nothing() {
    let (mut a, mut b) = unread();
    let name = name(&b);
    assert_eq!(
        b.host_call(3, TcpHostCall::Release { name }),
        TcpHostAnswer::Taken
    );
    close(&mut a, 3);
    settle(&mut a, &mut b, 3);
    assert_eq!(b.readable(name), (&[][..], &[][..]));
    assert_eq!(b.read_refusal(name), Some(TcpError::ConnectionDoesNotExist));
    assert_eq!(
        b.host_call(4, TcpHostCall::ReceiveRead { name, count: 9 }),
        TcpHostAnswer::Refused(TcpError::ConnectionDoesNotExist)
    );
}

#[test]
fn a_new_open_names_another_connection() {
    let (mut a, mut b) = unread();
    let old = name(&b);
    close(&mut a, 3);
    settle(&mut a, &mut b, 3);
    close(&mut b, 4);
    settle(&mut a, &mut b, 4);
    assert_eq!(b.row_unread(0), TEXT.len());
    take_reports(&mut b, 4);
    let new = b.listen(0, 81, Bound::Any).unwrap();
    assert_eq!(b.row_unread(0), 0);
    assert_eq!(b.read_refusal(old), Some(TcpError::ConnectionDoesNotExist));
    // RFC 9293 section 3.10.3, LISTEN: "Queue for processing after entering
    // ESTABLISHED state."
    assert_eq!(b.read_refusal(new), None);
    assert_eq!(
        b.host_call(5, TcpHostCall::Close { name: new }),
        TcpHostAnswer::Taken
    );
    ends(&mut b, 5, TcpError::ConnectionDoesNotExist);
}

/// A SYN that may reopen TIME-WAIT (RFC 9293 3.6.1 MAY-2) while octets are
/// unread: the connection stays, and its text is still there. Once they are
/// read the same SYN goes to the listener, and the name that ended keeps
/// saying so.
#[test]
fn time_wait_with_text_unread_is_not_handed_to_a_listener() {
    for listener in [false, true] {
        let (mut a, mut b) = (made(4096, 1), made_rows(2, 4096, 2));
        let _ = b.listen(0, 80, Bound::Any).unwrap();
        let ends_of_a = Ends {
            network: A_TO_B,
            local_port: 10000,
            remote_port: 80,
        };
        let _ = a.connect(0, ends_of_a, 1).unwrap();
        settle(&mut a, &mut b, 1);
        assert_eq!(a.write_send_at(2, 0, TEXT), Ok(TEXT.len()));
        settle(&mut a, &mut b, 2);
        close(&mut b, 3);
        settle(&mut a, &mut b, 3);
        close(&mut a, 4);
        settle(&mut a, &mut b, 4);
        assert_eq!(b.row_state(0), Some(TcpState::TimeWait));
        let ended = name(&b);
        let waiting = listener.then(|| b.listen(1, 80, Bound::Any).unwrap());
        let last = crate::common::pure_ack(&A_TO_B, &a, 0, 65535, 0);
        let syn = with_flags(&A_TO_B, &last, F_SYN, F_ACK);
        let syn = text_at(&A_TO_B, &syn, seq_of(&last).wrapping_add(100_000), &[]);

        let _ = b.take(&A_TO_B, &syn, Syns::Taken, 0, 5, 0);
        assert_eq!(b.row_state(0), Some(TcpState::TimeWait));
        assert_eq!(b.readable(ended).0, TEXT);
        if waiting.is_some() {
            assert_eq!(b.row_state(1), Some(TcpState::Listen));
        }
        let _ = drain(&mut b, 5);
        let all = TcpHostCall::ReceiveRead {
            name: ended,
            count: 64,
        };
        assert_eq!(
            b.host_call(6, all),
            TcpHostAnswer::Received(TEXT.len()),
            "listener: {listener}"
        );

        let _ = b.take(&A_TO_B, &syn, Syns::Taken, 0, 7, 0);
        let (old, new) = if listener {
            (None, Some(TcpState::SynReceived))
        } else {
            (Some(TcpState::TimeWait), None)
        };
        assert_eq!((b.row_state(0), b.row_state(1)), (old, new));
        ends(&mut b, 8, TcpError::ConnectionClosing);
    }
}
