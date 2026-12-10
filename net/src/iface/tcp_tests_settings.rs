//! A socket's settings reach its connection: given at the OPEN, then
//! changed by each call, and the socket's getters report the values the
//! connection runs with, as the segments it sends show them.

use super::super::harness::{
    Control, LOCAL_END, LOCAL_SEQ, REMOTE_END, REMOTE_SEQ, Repr, SEND_TEMPL, TestSocket,
    recv_nothing, socket,
};
use crate::socket::tcp::State;
use crate::time::Duration;

const fn tsval() -> u32 {
    0
}

/// A socket with every setting changed from its default, then opened.
fn opened() -> TestSocket {
    let mut s = socket();
    s.set_timeout(Some(Duration::from_millis(250)));
    s.set_keep_alive(Some(Duration::from_millis(500)));
    s.set_ack_delay(Some(Duration::from_millis(12)));
    s.set_hop_limit(Some(40));
    s.set_tsval_generator(Some(tsval));
    s.connect(REMOTE_END, LOCAL_END).unwrap();
    s
}

/// The connection of `opened` ESTABLISHED at time 0, the peer offering
/// no Timestamps, nothing owed.
fn established() -> TestSocket {
    handshake(opened())
}

/// `s`, its OPEN called, ESTABLISHED at time 0, the peer offering no
/// Timestamps, nothing owed.
fn handshake(mut s: TestSocket) -> TestSocket {
    let _ = s.pull(0).expect("SYN");
    s.send(
        0,
        &Repr {
            control: Control::Syn,
            seq_number: REMOTE_SEQ,
            ack_number: Some(LOCAL_SEQ + 1),
            window_scale: Some(0),
            ..SEND_TEMPL
        },
    );
    assert_eq!(s.state(), State::Established);
    let _ = s.pull(0).expect("the ACK of the SYN,ACK");
    recv_nothing(&mut s, 0);
    s
}

#[test]
fn socket_settings_report_the_effective_row_values() {
    let mut s = opened();
    assert_eq!(s.timeout(), Some(Duration::from_millis(250)));
    assert_eq!(s.keep_alive(), Some(Duration::from_millis(500)));
    assert_eq!(s.ack_delay(), Some(Duration::from_millis(12)));
    assert_eq!(s.hop_limit(), Some(40));
    assert!(s.timestamp_enabled());

    // The SYN offers Timestamps and goes with the hop limit set.
    let syn = s.pull(0).expect("SYN");
    assert!(syn.timestamp.is_some(), "the SYN offers Timestamps");
    assert_eq!(s.last_hop_limit, Some(40));
}

/// The delayed ACK of 12 ms reaches the connection: text is acknowledged
/// 12 ms after it came, not before.
#[test]
fn ack_delay_setting_reaches_the_connection() {
    let mut s = established();
    s.send(
        100,
        &Repr {
            seq_number: REMOTE_SEQ + 1,
            ack_number: Some(LOCAL_SEQ + 1),
            payload: b"abc".to_vec(),
            ..SEND_TEMPL
        },
    );
    recv_nothing(&mut s, 111);
    let ack = s.pull(112).expect("the delayed ACK");
    assert_eq!(ack.ack_number, Some(REMOTE_SEQ + 1 + 3));
}

/// The keep-alive interval of 500 ms reaches the connection: after 500 ms
/// idle a keep-alive goes, SEG.SEQ = SND.NXT - 1 (RFC 9293 section 3.8.4).
#[test]
fn keep_alive_setting_reaches_the_connection() {
    let mut s = established();
    recv_nothing(&mut s, 499);
    let probe = s.pull(500).expect("a keep-alive");
    assert_eq!(probe.seq_number, LOCAL_SEQ);
    assert_eq!(probe.ack_number, Some(REMOTE_SEQ + 1));
}

/// The user timeout of 250 ms reaches the connection: text unacknowledged
/// 250 ms after it first went ends the connection.
#[test]
fn user_timeout_setting_reaches_the_connection() {
    let mut s = established();
    s.send_slice(b"x").unwrap();
    let text = s.pull(0).expect("the text");
    assert_eq!(text.payload, b"x");
    recv_nothing(&mut s, 249);
    assert_eq!(s.state(), State::Established);
    recv_nothing(&mut s, 250);
    assert_eq!(s.state(), State::Closed);
}

/// Timestamps are off by default (matching smoltcp) and toggled by
/// `set_tsval_generator`, on the connection too: the SYN offers them
/// exactly when the last setting before it turned them on.
#[test]
fn timestamps_setting_reaches_the_connection() {
    let mut s = socket();
    s.connect(REMOTE_END, LOCAL_END).unwrap();
    assert!(!s.timestamp_enabled());
    assert!(s.pull(0).expect("SYN").timestamp.is_none());

    let mut s = socket();
    s.connect(REMOTE_END, LOCAL_END).unwrap();
    s.set_tsval_generator(Some(tsval));
    assert!(s.timestamp_enabled());
    assert!(s.pull(0).expect("SYN").timestamp.is_some());

    let mut s = socket();
    s.connect(REMOTE_END, LOCAL_END).unwrap();
    s.set_tsval_generator(Some(tsval));
    s.set_tsval_generator(None);
    assert!(!s.timestamp_enabled());
    assert!(s.pull(0).expect("SYN").timestamp.is_none());
}

/// The difftest's keepalive-dead-peer, from ESTABLISHED at 0 with a
/// keep-alive interval of 1 s and a user timeout of 5 s, the peer heard
/// last at 0 and answering nothing: as smoltcp 0.14's socket, whose
/// keep-alive interval paces the first keep-alive and every one after it
/// (`Timer::rewind_keep_alive` after each send), a keep-alive goes at 1, 2,
/// 3 and 4 s, and the connection ends when the timeout has passed since
/// the peer was last heard, at 5 s (`timed_out`). Ours sends no reset
/// there: the user timeout deletes the connection (RFC 9293 section
/// 3.10.8), where smoltcp sends one.
fn dead_peer(mut s: TestSocket) {
    assert_eq!(s.keep_alive(), Some(Duration::from_millis(1000)));
    assert_eq!(s.timeout(), Some(Duration::from_millis(5000)));
    for at in [1000, 2000, 3000, 4000] {
        recv_nothing(&mut s, at - 1);
        let probe = s.pull(at).expect("a keep-alive");
        assert_eq!(probe.seq_number, LOCAL_SEQ, "SEG.SEQ = SND.NXT - 1");
        assert_eq!(probe.ack_number, Some(REMOTE_SEQ + 1));
        assert!(probe.payload.is_empty());
    }
    recv_nothing(&mut s, 4999);
    assert_eq!(s.state(), State::Established);
    recv_nothing(&mut s, 5000);
    assert_eq!(s.state(), State::Closed);
}

/// `dead_peer` with both settings given before the OPEN, as the difftest
/// gives them.
#[test]
fn keep_alive_set_before_open_paces_every_probe() {
    let mut s = socket();
    s.set_keep_alive(Some(Duration::from_millis(1000)));
    s.set_timeout(Some(Duration::from_millis(5000)));
    s.connect(REMOTE_END, LOCAL_END).unwrap();
    dead_peer(handshake(s));
}

/// `dead_peer` with both settings given once the connection is
/// ESTABLISHED.
#[test]
fn keep_alive_set_when_established_paces_every_probe() {
    let mut s = socket();
    s.connect(REMOTE_END, LOCAL_END).unwrap();
    let mut s = handshake(s);
    s.set_keep_alive(Some(Duration::from_millis(1000)));
    s.set_timeout(Some(Duration::from_millis(5000)));
    dead_peer(s);
}
