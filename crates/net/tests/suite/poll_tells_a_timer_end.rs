//! `PollResult::None` says that no socket changed. A poll in which a timer ends a connection
//! changes that connection's socket, so it has to answer `SocketStateChanged`.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use super::accept_wire::{ACK, FIN, Host, ISS, peer};
use core::time::Duration;
use fictionet_core::Time;
use fictionet_net::PollResult;
use fictionet_net::TcpStream;
use fictionet_net::socket::tcp::State;

/// Polls each time `poll_at` asks, at least a millisecond on, until the socket reads `Closed`.
/// Gives every poll that answered `None` although the socket's state changed in it.
fn polls_that_hid_a_change(host: &mut Host, stream: &TcpStream, from: u64) -> Vec<String> {
    let mut at = Time::from_millis(from);
    let mut state = host.net.tcp(stream).status().unwrap().state;
    let mut faults = Vec::new();
    for _ in 0..10_000 {
        host.wire.tx.clear();
        let answer = host.net.poll(at, &mut host.wire);
        let now = host.net.tcp(stream).status().unwrap().state;
        if answer == PollResult::None && now != state {
            faults.push(format!(
                "the poll at {at:?} answers None and the socket went from {state:?} to {now:?}"
            ));
        }
        state = now;
        if state == State::Closed {
            return faults;
        }
        let next = host.net.poll_at(at).expect("a timer is pending");
        at = next.max(at + Duration::from_millis(1));
    }
    panic!("the connection did not end; it reads {state:?}");
}

/// A user timeout of 5 s, and three octets that are never acknowledged.
#[test]
fn a_poll_that_ends_a_connection_by_its_user_timeout_says_a_socket_changed() {
    let mut host = Host::new();
    let (stream, _, _) = host.open(0, 4096);
    let options = host
        .net
        .tcp(&stream)
        .options()
        .unwrap()
        .timeout(Some(Duration::from_secs(5)));
    host.net.tcp_mut(&stream).set_options(options).unwrap();
    host.net.tcp_mut(&stream).send(b"abc").unwrap();
    assert_eq!(polls_that_hid_a_change(&mut host, &stream, 1), [""; 0]);
}

/// No user timeout: three octets are sent again until TCP gives the connection up
/// (RFC 9293 section 3.8.3, R2).
#[test]
fn a_poll_that_gives_up_resending_says_a_socket_changed() {
    let mut host = Host::new();
    let (stream, _, _) = host.open(0, 4096);
    host.net.tcp_mut(&stream).send(b"abc").unwrap();
    assert_eq!(polls_that_hid_a_change(&mut host, &stream, 1), [""; 0]);
}

/// A SYN that is never answered is given up (RFC 9293 section 3.8.3).
#[test]
fn a_poll_that_gives_up_a_syn_says_a_socket_changed() {
    let mut host = Host::new();
    let stream = host.dial();
    assert_eq!(polls_that_hid_a_change(&mut host, &stream, 0), [""; 0]);
}

/// Keep-alives every second to a peer that has gone silent, with a user timeout of 5 s.
#[test]
fn a_poll_that_ends_an_idle_connection_whose_keep_alives_go_unanswered_says_a_socket_changed() {
    let mut host = Host::new();
    let (stream, _, _) = host.open(0, 4096);
    let options = host
        .net
        .tcp(&stream)
        .options()
        .unwrap()
        .keep_alive(Some(Duration::from_secs(1)))
        .timeout(Some(Duration::from_secs(5)));
    host.net.tcp_mut(&stream).set_options(options).unwrap();
    assert_eq!(polls_that_hid_a_change(&mut host, &stream, 1), [""; 0]);
}

/// Both sides close; the connection waits in TIME-WAIT and its timer ends it.
#[test]
fn a_poll_that_ends_time_wait_says_a_socket_changed() {
    let mut host = Host::new();
    let (stream, port, nxt) = host.open(0, 4096);
    host.net.tcp_mut(&stream).shutdown().unwrap();
    host.poll(1);
    host.wire
        .rx
        .push(peer(port, ISS + 1, nxt + 1, FIN | ACK, 4096, b""));
    host.poll(2);
    assert_eq!(
        host.net.tcp(&stream).status().unwrap().state,
        State::TimeWait
    );
    assert_eq!(polls_that_hid_a_change(&mut host, &stream, 3), [""; 0]);
}
