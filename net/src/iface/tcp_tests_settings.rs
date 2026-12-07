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
    let mut s = opened();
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
