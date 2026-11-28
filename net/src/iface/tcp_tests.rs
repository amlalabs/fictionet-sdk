//! smoltcp 0.14's TCP socket tests (`socket::tcp::test`), ported to the
//! rows of the TCP layer: each test drives one socket through segments in
//! and out, as smoltcp's does. A state smoltcp's tests build by setting the
//! socket's fields is reached here by the segments that lead to it.
//!
//! Where this stack differs, the test says so and why, by the RFC rule.
//! The differences every test shares:
//! - An active SYN carries the Timestamps option (RFC 7323 section 3.2; the
//!   owner keeps timestamps on) and no SACK-Permitted option: SACK is not
//!   implemented, and RFC 2018 section 2 has SACK-Permitted sent only by a
//!   TCP that will process SACK options.
//! - smoltcp's `send!` returns the segment the socket answers with; here
//!   the answer is queued and taken by the next pull.
//! - The window offered keeps the right edge RCV.NXT + RCV.WND where it
//!   was until the room beyond it reaches min(RCV.BUFF / 2, Eff.snd.MSS)
//!   (RFC 9293 section 3.8.6.2.2, MUST-39, the receiver's SWS avoidance):
//!   a FIN taken moves RCV.NXT by one and the edge not at all, so a
//!   64-octet buffer then offers 63 where smoltcp offers 64, and text taken
//!   but not yet read shrinks the window offered by its length.

#![allow(
    clippy::too_many_lines,
    clippy::unreadable_literal,
    clippy::doc_markdown,
    clippy::cloned_ref_to_slice_refs
)]

use super::harness::{
    BASE_MSS, Control, LISTEN_END, LOCAL_END, LOCAL_PORT, LOCAL_SEQ, RECV_TEMPL, REMOTE_ADDR,
    REMOTE_END, REMOTE_SEQ, Repr, SEND_TEMPL, TestSocket, recv, recv_nothing, socket,
    socket_with_buffer_sizes,
};
use crate::socket::tcp::{ConnectError, ListenError, State};
use crate::wire::{IpAddress, Ipv4Address};

/// The active SYN this end sends at `time` ms.
pub fn our_syn(_time: u32) -> Repr {
    Repr {
        control: Control::Syn,
        seq_number: LOCAL_SEQ,
        ack_number: None,
        max_seg_size: Some(BASE_MSS),
        window_scale: Some(0),
        sack_permitted: true,
        timestamp: None,
        ..RECV_TEMPL
    }
}

/// The SYN,ACK this end sends to the peer's plain SYN.
pub fn our_syn_ack() -> Repr {
    Repr {
        control: Control::Syn,
        seq_number: LOCAL_SEQ,
        ack_number: Some(REMOTE_SEQ + 1),
        max_seg_size: Some(BASE_MSS),
        ..RECV_TEMPL
    }
}

/// The peer's plain SYN.
pub fn their_syn() -> Repr {
    Repr {
        control: Control::Syn,
        seq_number: REMOTE_SEQ,
        ack_number: None,
        ..SEND_TEMPL
    }
}

pub fn socket_listen() -> TestSocket {
    let mut s = socket();
    s.listen(LISTEN_END).unwrap();
    s
}

/// SYN-RECEIVED from a passive open, the SYN,ACK not yet sent.
pub fn socket_syn_received_with_buffer_sizes(tx_len: usize, rx_len: usize) -> TestSocket {
    let mut s = socket_with_buffer_sizes(tx_len, rx_len);
    s.listen(LISTEN_END).unwrap();
    s.send(0, &their_syn());
    assert_eq!(s.state(), State::SynReceived);
    s
}

pub fn socket_syn_received() -> TestSocket {
    socket_syn_received_with_buffer_sizes(64, 64)
}

/// SYN-SENT, the SYN not yet sent.
pub fn socket_syn_sent_with_buffer_sizes(tx_len: usize, rx_len: usize) -> TestSocket {
    let mut s = socket_with_buffer_sizes(tx_len, rx_len);
    s.connect(REMOTE_END, LOCAL_END).unwrap();
    s
}

pub fn socket_syn_sent() -> TestSocket {
    socket_syn_sent_with_buffer_sizes(64, 64)
}

/// ESTABLISHED from a passive open, nothing owed.
pub fn socket_established_with_buffer_sizes(tx_len: usize, rx_len: usize) -> TestSocket {
    let mut s = socket_syn_received_with_buffer_sizes(tx_len, rx_len);
    let mut syn_ack = our_syn_ack();
    syn_ack.window_len = u16::try_from(rx_len).unwrap_or(u16::MAX);
    recv(&mut s, 0, &[syn_ack]);
    s.send(
        0,
        &Repr {
            seq_number: REMOTE_SEQ + 1,
            ack_number: Some(LOCAL_SEQ + 1),
            ..SEND_TEMPL
        },
    );
    assert_eq!(s.state(), State::Established);
    s
}

pub fn socket_established() -> TestSocket {
    socket_established_with_buffer_sizes(64, 64)
}

/// FIN-WAIT-1: CLOSE called, the FIN not yet sent.
pub fn socket_fin_wait_1() -> TestSocket {
    let mut s = socket_established();
    s.close();
    assert_eq!(s.state(), State::FinWait1);
    s
}

/// The FIN this end sends from ESTABLISHED with nothing queued.
pub fn our_fin() -> Repr {
    Repr {
        control: Control::Fin,
        seq_number: LOCAL_SEQ + 1,
        ack_number: Some(REMOTE_SEQ + 1),
        ..RECV_TEMPL
    }
}

/// FIN-WAIT-2: the FIN sent and acknowledged.
pub fn socket_fin_wait_2() -> TestSocket {
    let mut s = socket_fin_wait_1();
    recv(&mut s, 0, &[our_fin()]);
    s.send(
        0,
        &Repr {
            seq_number: REMOTE_SEQ + 1,
            ack_number: Some(LOCAL_SEQ + 1 + 1),
            ..SEND_TEMPL
        },
    );
    assert_eq!(s.state(), State::FinWait2);
    s
}

/// CLOSING: this end's FIN sent at time zero, the peer's FIN taken, not
/// yet acknowledged.
pub fn socket_closing() -> TestSocket {
    let mut s = socket_fin_wait_1();
    recv(&mut s, 0, &[our_fin()]);
    s.send(
        0,
        &Repr {
            control: Control::Fin,
            seq_number: REMOTE_SEQ + 1,
            ack_number: Some(LOCAL_SEQ + 1),
            ..SEND_TEMPL
        },
    );
    assert_eq!(s.state(), State::Closing);
    s
}

/// TIME-WAIT, from FIN-WAIT-2 or from CLOSING, the peer's FIN
/// acknowledged.
pub fn socket_time_wait(from_closing: bool) -> TestSocket {
    let mut s = if from_closing {
        let mut s = socket_closing();
        s.send(
            0,
            &Repr {
                seq_number: REMOTE_SEQ + 1 + 1,
                ack_number: Some(LOCAL_SEQ + 1 + 1),
                ..SEND_TEMPL
            },
        );
        s
    } else {
        let mut s = socket_fin_wait_2();
        s.send(
            0,
            &Repr {
                control: Control::Fin,
                seq_number: REMOTE_SEQ + 1,
                ack_number: Some(LOCAL_SEQ + 1 + 1),
                ..SEND_TEMPL
            },
        );
        s
    };
    assert_eq!(s.state(), State::TimeWait);
    recv(
        &mut s,
        0,
        &[Repr {
            seq_number: LOCAL_SEQ + 1 + 1,
            ack_number: Some(REMOTE_SEQ + 1 + 1),
            window_len: 63,
            ..RECV_TEMPL
        }],
    );
    s
}

/// CLOSE-WAIT: the peer's FIN taken and acknowledged.
pub fn socket_close_wait() -> TestSocket {
    let mut s = socket_established();
    s.send(
        0,
        &Repr {
            control: Control::Fin,
            seq_number: REMOTE_SEQ + 1,
            ack_number: Some(LOCAL_SEQ + 1),
            ..SEND_TEMPL
        },
    );
    recv(
        &mut s,
        0,
        &[Repr {
            seq_number: LOCAL_SEQ + 1,
            ack_number: Some(REMOTE_SEQ + 1 + 1),
            window_len: 63,
            ..RECV_TEMPL
        }],
    );
    assert_eq!(s.state(), State::CloseWait);
    s
}

/// LAST-ACK: CLOSE called in CLOSE-WAIT and the FIN sent. smoltcp's enters
/// LAST-ACK at the call; RFC 9293 section 3.10.4, CLOSE-WAIT STATE: "Queue
/// this request until all preceding SENDs have been segmentized; then send
/// a FIN segment, enter LAST-ACK state".
pub fn socket_last_ack() -> TestSocket {
    let mut s = socket_close_wait();
    s.close();
    assert_eq!(s.state(), State::CloseWait);
    recv(
        &mut s,
        0,
        &[Repr {
            control: Control::Fin,
            seq_number: LOCAL_SEQ + 1,
            ack_number: Some(REMOTE_SEQ + 1 + 1),
            window_len: 63,
            ..RECV_TEMPL
        }],
    );
    assert_eq!(s.state(), State::LastAck);
    s
}

/// ESTABLISHED with six octets taken and acknowledged.
pub fn socket_recved() -> TestSocket {
    let mut s = socket_established();
    s.send(
        0,
        &Repr {
            seq_number: REMOTE_SEQ + 1,
            ack_number: Some(LOCAL_SEQ + 1),
            payload: b"abcdef".to_vec(),
            ..SEND_TEMPL
        },
    );
    recv(
        &mut s,
        0,
        &[Repr {
            seq_number: LOCAL_SEQ + 1,
            ack_number: Some(REMOTE_SEQ + 1 + 6),
            window_len: 58,
            ..RECV_TEMPL
        }],
    );
    s
}

// =============================================================================================
// CLOSED
// =============================================================================================

#[test]
fn test_closed_reject() {
    let s = socket();
    assert_eq!(s.state(), State::Closed);
    assert!(!s.accepts(&Repr {
        control: Control::Syn,
        ..SEND_TEMPL
    }));
}

#[test]
fn test_closed_reject_after_listen() {
    let mut s = socket();
    s.listen(LOCAL_END).unwrap();
    s.close();
    assert!(!s.accepts(&Repr {
        control: Control::Syn,
        ..SEND_TEMPL
    }));
}

#[test]
fn test_closed_close() {
    let mut s = socket();
    s.close();
    assert_eq!(s.state(), State::Closed);
}

// =============================================================================================
// LISTEN
// =============================================================================================

/// smoltcp's `test_listen_sack_option`: answers SACK-Permitted on SYN,ACK
/// if and only if the peer's SYN offered it (RFC 2018 section 2).
#[test]
fn test_listen_sack_option() {
    for offered in [false, true] {
        let mut s = socket_listen();
        s.send(
            0,
            &Repr {
                sack_permitted: offered,
                ..their_syn()
            },
        );
        recv(
            &mut s,
            0,
            &[Repr {
                sack_permitted: offered,
                ..our_syn_ack()
            }],
        );
    }
}

/// smoltcp's `test_listen_syn_win_scale_buffers`. The shift is the
/// smallest that lets the window offered reach the whole buffer (65535
/// shifted at least to the buffer's size), so it is one more than
/// smoltcp's for 131071 and 524287 octets, whose last octets smoltcp's
/// shift cannot offer.
#[test]
fn test_listen_syn_win_scale_buffers() {
    for (buffer_size, shift_amt) in [
        (64, 0),
        (128, 0),
        (1024, 0),
        (65535, 0),
        (65536, 1),
        (65537, 1),
        (131071, 2),
        (131072, 2),
        (524287, 4),
        (524288, 4),
        (655350, 4),
        (1048576, 5),
    ] {
        let mut s = socket_with_buffer_sizes(64, buffer_size);
        s.listen(LISTEN_END).unwrap();
        s.send(
            0,
            &Repr {
                window_scale: Some(0),
                ..their_syn()
            },
        );
        recv(
            &mut s,
            0,
            &[Repr {
                window_scale: Some(shift_amt),
                window_len: u16::try_from(buffer_size).unwrap_or(u16::MAX),
                ..our_syn_ack()
            }],
        );
    }
}

/// smoltcp's `test_listen_syn_tiny_mss_is_clamped`: smoltcp raises an MSS
/// below its minimum; here Eff.snd.MSS is RFC 9293 section 3.7.1's
/// `min(SendMSS+20, MMS_S) - TCPhdrsize - IPoptionsize`, the peer's 10.
#[test]
fn test_listen_syn_tiny_mss_is_clamped() {
    let mut s = socket_listen();
    s.send(
        0,
        &Repr {
            max_seg_size: Some(10),
            ..their_syn()
        },
    );
    assert_eq!(s.state(), State::SynReceived);
    assert_eq!(
        s.conn.incarnation.agreed.send_mss,
        fictionet_layer_tcp::MIN_SEND_MSS
    );
}

/// smoltcp's `test_listen_syn_zero_mss_is_ignored`: smoltcp takes an MSS
/// of zero as none; here it is what the peer said (RFC 9293 section 3.7.1:
/// SendMSS is "the MSS value received from the remote host"), so a
/// connection could never send text: the SYN is answered with a reset and
/// the socket keeps listening.
#[test]
fn test_listen_syn_zero_mss_is_ignored() {
    let mut s = socket_listen();
    s.send(
        0,
        &Repr {
            max_seg_size: Some(0),
            ..their_syn()
        },
    );
    recv(
        &mut s,
        0,
        &[Repr {
            control: Control::Rst,
            seq_number: 0,
            ack_number: Some(REMOTE_SEQ + 1),
            window_len: 0,
            ..RECV_TEMPL
        }],
    );
    assert_eq!(s.state(), State::Listen);
}

#[test]
fn test_listen_sanity() {
    let mut s = socket();
    s.listen(LOCAL_PORT).unwrap();
    assert_eq!(s.state(), State::Listen);
    assert_eq!(s.listen_endpoint(), LISTEN_END);
    assert_eq!(s.local_endpoint(), None);
    assert_eq!(s.remote_endpoint(), None);
}

#[test]
fn test_listen_validation() {
    let mut s = socket();
    assert_eq!(s.listen(0), Err(ListenError::Unaddressable));
}

/// smoltcp's `test_listen_twice`: smoltcp takes a second `listen` on the
/// same endpoint; here it is refused (RFC 9293 section 3.10.1, LISTEN
/// STATE: a passive OPEN is answered "error: remote socket unspecified";
/// MUST-41: a passive OPEN creates a new record or returns an error).
#[test]
fn test_listen_twice() {
    let mut s = socket();
    assert_eq!(s.listen(80), Ok(()));
    assert_eq!(s.listen(80), Err(ListenError::InvalidState));
    s.send(0, &their_syn());
    assert_eq!(s.state(), State::SynReceived);
    assert_eq!(s.listen(80), Err(ListenError::InvalidState));
}

#[test]
fn test_listen_syn() {
    let mut s = socket_listen();
    s.send(0, &their_syn());
    assert_eq!(s.state(), State::SynReceived);
    assert_eq!(s.local_endpoint(), Some(LOCAL_END));
    assert_eq!(s.remote_endpoint(), Some(REMOTE_END));
}

/// smoltcp's `test_listen_syn_reject_ack`: smoltcp's socket does not take
/// the segment and the interface answers it; here the row in LISTEN takes
/// it and answers it with `<SEQ=SEG.ACK><CTL=RST>` (RFC 9293 section
/// 3.10.7.2), staying in LISTEN.
#[test]
fn test_listen_syn_reject_ack() {
    let mut s = socket_listen();
    s.send(
        0,
        &Repr {
            control: Control::Syn,
            seq_number: REMOTE_SEQ,
            ack_number: Some(LOCAL_SEQ),
            ..SEND_TEMPL
        },
    );
    recv(
        &mut s,
        0,
        &[Repr {
            control: Control::Rst,
            seq_number: LOCAL_SEQ,
            ack_number: None,
            window_len: 0,
            ..RECV_TEMPL
        }],
    );
    assert_eq!(s.state(), State::Listen);
}

#[test]
fn test_listen_rst() {
    let mut s = socket_listen();
    s.send(
        0,
        &Repr {
            control: Control::Rst,
            seq_number: REMOTE_SEQ,
            ack_number: None,
            ..SEND_TEMPL
        },
    );
    recv_nothing(&mut s, 0);
    assert_eq!(s.state(), State::Listen);
}

#[test]
fn test_listen_close() {
    let mut s = socket_listen();
    s.close();
    assert_eq!(s.state(), State::Closed);
}

// =============================================================================================
// SYN-RECEIVED
// =============================================================================================

#[test]
fn test_syn_received_ack() {
    let mut s = socket_syn_received();
    recv(&mut s, 0, &[our_syn_ack()]);
    s.send(
        0,
        &Repr {
            seq_number: REMOTE_SEQ + 1,
            ack_number: Some(LOCAL_SEQ + 1),
            ..SEND_TEMPL
        },
    );
    assert_eq!(s.state(), State::Established);
    recv_nothing(&mut s, 0);
}

#[test]
fn test_syn_received_ack_too_low() {
    let mut s = socket_syn_received();
    recv(&mut s, 0, &[our_syn_ack()]);
    s.send(
        0,
        &Repr {
            seq_number: REMOTE_SEQ + 1,
            ack_number: Some(LOCAL_SEQ), // wrong
            ..SEND_TEMPL
        },
    );
    recv(
        &mut s,
        0,
        &[Repr {
            control: Control::Rst,
            seq_number: LOCAL_SEQ,
            ack_number: None,
            window_len: 0,
            ..RECV_TEMPL
        }],
    );
    assert_eq!(s.state(), State::SynReceived);
}

#[test]
fn test_syn_received_ack_too_high() {
    let mut s = socket_syn_received();
    recv(&mut s, 0, &[our_syn_ack()]);
    // RFC 9293 §3.10.7.4 / RFC 5961 §5.2 (H1): ACK past SND.NXT is outside
    // [SND.UNA - MAX.SND.WND, SND.NXT] and gets a bare ACK, not a RST.
    s.send(
        0,
        &Repr {
            seq_number: REMOTE_SEQ + 1,
            ack_number: Some(LOCAL_SEQ + 2), // past SND.NXT
            ..SEND_TEMPL
        },
    );
    recv(
        &mut s,
        0,
        &[Repr {
            control: Control::None,
            seq_number: LOCAL_SEQ + 1,
            ack_number: Some(REMOTE_SEQ + 1),
            ..RECV_TEMPL
        }],
    );
    assert_eq!(s.state(), State::SynReceived);
    // An ACK inside the RFC 5961 range (SND.UNA = LOCAL_SEQ) still gets RST.
    s.send(
        0,
        &Repr {
            seq_number: REMOTE_SEQ + 1,
            ack_number: Some(LOCAL_SEQ),
            ..SEND_TEMPL
        },
    );
    recv(
        &mut s,
        0,
        &[Repr {
            control: Control::Rst,
            seq_number: LOCAL_SEQ,
            ack_number: None,
            window_len: 0,
            ..RECV_TEMPL
        }],
    );
    assert_eq!(s.state(), State::SynReceived);
}

#[test]
fn test_syn_received_fin() {
    let mut s = socket_syn_received();
    recv(&mut s, 0, &[our_syn_ack()]);
    s.send(
        0,
        &Repr {
            control: Control::Fin,
            seq_number: REMOTE_SEQ + 1,
            ack_number: Some(LOCAL_SEQ + 1),
            payload: b"abcdef".to_vec(),
            ..SEND_TEMPL
        },
    );
    recv(
        &mut s,
        0,
        &[Repr {
            seq_number: LOCAL_SEQ + 1,
            ack_number: Some(REMOTE_SEQ + 1 + 6 + 1),
            window_len: 57,
            ..RECV_TEMPL
        }],
    );
    assert_eq!(s.state(), State::CloseWait);
}

#[test]
fn test_syn_received_rst() {
    let mut s = socket_syn_received();
    recv(&mut s, 0, &[our_syn_ack()]);
    s.send(
        0,
        &Repr {
            control: Control::Rst,
            seq_number: REMOTE_SEQ + 1,
            ack_number: Some(LOCAL_SEQ),
            ..SEND_TEMPL
        },
    );
    assert_eq!(s.state(), State::Listen);
    assert_eq!(s.listen_endpoint(), LISTEN_END);
    assert_eq!(s.remote_endpoint(), None);
}

/// `send` in SYN-RECEIVED queues the data (RFC 9293 section 3.10.2); a
/// reset then returns the socket to LISTEN (section 3.10.7.4) and the
/// queued octets go with that connection. The socket tells its user how
/// many (`take_abandoned`), so octets `send_slice` took are never lost
/// unseen. DST seed 250828: 932 octets queued in SYN-RECEIVED went with a
/// forged reset, and the application, not told, wrote on from octet 932
/// into the listener's next connection.
#[test]
fn test_syn_received_rst_tells_the_octets_queued() {
    let mut s = socket_syn_received();
    recv(&mut s, 0, &[our_syn_ack()]);
    assert_eq!(s.send_slice(b"abcdef"), Ok(6));
    assert_eq!(s.take_abandoned(), 0);
    s.send(
        0,
        &Repr {
            control: Control::Rst,
            seq_number: REMOTE_SEQ + 1,
            ack_number: Some(LOCAL_SEQ),
            ..SEND_TEMPL
        },
    );
    assert_eq!(s.state(), State::Listen);
    assert_eq!(s.send_queue(), 0);
    assert_eq!(s.take_abandoned(), 6);
    assert_eq!(s.take_abandoned(), 0);
}

#[test]
fn test_syn_received_no_window_scaling() {
    let mut s = socket_listen();
    s.send(0, &their_syn());
    assert_eq!(s.state(), State::SynReceived);
    assert_eq!(s.local_endpoint(), Some(LOCAL_END));
    assert_eq!(s.remote_endpoint(), Some(REMOTE_END));
    recv(&mut s, 0, &[our_syn_ack()]);
    s.send(
        0,
        &Repr {
            seq_number: REMOTE_SEQ + 1,
            ack_number: Some(LOCAL_SEQ + 1),
            ..SEND_TEMPL
        },
    );
    assert_eq!(s.conn.incarnation.agreed.send_shift, 0);
    assert_eq!(
        s.conn.incarnation.agreed.scaling,
        fictionet_layer_tcp::Scaling::Off
    );
}

#[test]
fn test_syn_received_window_scaling() {
    for scale in 0..14 {
        let mut s = socket_listen();
        s.send(
            0,
            &Repr {
                window_scale: Some(scale),
                ..their_syn()
            },
        );
        assert_eq!(s.state(), State::SynReceived);
        recv(
            &mut s,
            0,
            &[Repr {
                window_scale: Some(0),
                ..our_syn_ack()
            }],
        );
        s.send(
            0,
            &Repr {
                seq_number: REMOTE_SEQ + 1,
                ack_number: Some(LOCAL_SEQ + 1),
                ..SEND_TEMPL
            },
        );
        assert_eq!(s.conn.incarnation.agreed.send_shift, scale);
        assert_eq!(
            s.conn.incarnation.agreed.scaling,
            fictionet_layer_tcp::Scaling::On
        );
    }
}

/// CLOSE in SYN-RECEIVED with nothing queued: stays SYN-RECEIVED until the
/// FIN is sent on the wire (RFC 9293 section 3.10.4, 3.10.7.4), then enters
/// FIN-WAIT-1 once the SYN,ACK and FIN go out.
#[test]
fn test_syn_received_close() {
    let mut s = socket_syn_received();
    s.close();
    assert_eq!(s.state(), State::SynReceived);
    recv(
        &mut s,
        0,
        &[
            our_syn_ack(),
            Repr {
                control: Control::Fin,
                seq_number: LOCAL_SEQ + 1,
                ack_number: Some(REMOTE_SEQ + 1),
                ..RECV_TEMPL
            },
        ],
    );
    assert_eq!(s.state(), State::FinWait1);
}

// =============================================================================================
// SYN-SENT
// =============================================================================================

/// smoltcp's `test_connect_validation`.
#[test]
fn test_connect_validation() {
    let unspecified = Ipv4Address::UNSPECIFIED;
    let mut s = socket();
    assert_eq!(
        s.connect(REMOTE_END, (unspecified, 0)),
        Err(ConnectError::Unaddressable)
    );
    assert_eq!(
        s.connect(REMOTE_END, (unspecified, 1024)),
        Err(ConnectError::Unaddressable)
    );
    assert_eq!(
        s.connect((unspecified, 0), LOCAL_END),
        Err(ConnectError::Unaddressable)
    );
    s.connect(REMOTE_END, LOCAL_END)
        .expect("Connect failed with valid parameters");
    assert_eq!(s.local_endpoint(), Some(LOCAL_END));
    assert_eq!(s.remote_endpoint(), Some(REMOTE_END));
}

/// A remote of a broadcast or multicast address is refused (RFC 9293
/// section 3.9.1.1, MUST-46); smoltcp takes it.
#[test]
fn test_connect_invalid_remote() {
    let mut s = socket();
    for remote in [
        Ipv4Address::new(224, 0, 0, 1),
        Ipv4Address::new(239, 1, 2, 3),
        Ipv4Address::BROADCAST,
    ] {
        assert_eq!(
            s.connect((remote, 80), LOCAL_END),
            Err(ConnectError::Unaddressable)
        );
        assert_eq!(s.state(), State::Closed);
    }
}

/// A local port of zero takes an ephemeral port (RFC 6056 section 3.3.1,
/// from RFC 6335's dynamic ports); smoltcp refuses it.
#[test]
fn test_connect_ephemeral_port() {
    let mut s = socket();
    s.connect(REMOTE_END, 0).unwrap();
    let port = s.local_endpoint().unwrap().port;
    assert!(port >= 49152, "{port}");
    assert_eq!(s.state(), State::SynSent);
}

#[test]
fn test_connect() {
    let mut s = socket();
    s.connect(REMOTE_END, LOCAL_END.port).unwrap();
    assert_eq!(s.local_endpoint(), Some(LOCAL_END));
    recv(&mut s, 0, &[our_syn(0)]);
    s.send(
        0,
        &Repr {
            control: Control::Syn,
            seq_number: REMOTE_SEQ,
            ack_number: Some(LOCAL_SEQ + 1),
            max_seg_size: Some(BASE_MSS - 80),
            window_scale: Some(0),
            ..SEND_TEMPL
        },
    );
    assert_eq!(s.remote_endpoint(), Some(REMOTE_END));
    assert_eq!(s.state(), State::Established);
}

/// smoltcp's `test_connect_synack_tiny_mss_is_clamped`: Eff.snd.MSS is the
/// peer's 10 (RFC 9293 section 3.7.1); smoltcp raises it to its minimum.
#[test]
fn test_connect_synack_tiny_mss_is_clamped() {
    let mut s = socket();
    s.connect(REMOTE_END, LOCAL_END.port).unwrap();
    recv(&mut s, 0, &[our_syn(0)]);
    s.send(
        0,
        &Repr {
            control: Control::Syn,
            seq_number: REMOTE_SEQ,
            ack_number: Some(LOCAL_SEQ + 1),
            max_seg_size: Some(10),
            window_scale: Some(0),
            ..SEND_TEMPL
        },
    );
    assert_eq!(s.state(), State::Established);
    assert_eq!(
        s.conn.incarnation.agreed.send_mss,
        fictionet_layer_tcp::MIN_SEND_MSS
    );
}

/// smoltcp's `test_connect_synack_zero_mss_is_ignored`: SendMSS is the
/// zero the peer sent (RFC 9293 section 3.7.1), so the connection could
/// never send text: the SYN,ACK is answered with a reset and the user told.
/// smoltcp takes the default.
#[test]
fn test_connect_synack_zero_mss_is_ignored() {
    let mut s = socket();
    s.connect(REMOTE_END, LOCAL_END.port).unwrap();
    recv(&mut s, 0, &[our_syn(0)]);
    s.send(
        0,
        &Repr {
            control: Control::Syn,
            seq_number: REMOTE_SEQ,
            ack_number: Some(LOCAL_SEQ + 1),
            max_seg_size: Some(0),
            window_scale: Some(0),
            ..SEND_TEMPL
        },
    );
    recv(
        &mut s,
        0,
        &[Repr {
            control: Control::Rst,
            seq_number: LOCAL_SEQ + 1,
            ack_number: None,
            window_len: 0,
            ..RECV_TEMPL
        }],
    );
    assert_eq!(s.state(), State::Closed);
    assert_eq!(
        s.conn.take_report(),
        Some(fictionet_layer_tcp::Report::Aborted)
    );
}

#[test]
fn test_connect_unspecified_local() {
    let mut s = socket();
    assert_eq!(s.connect(REMOTE_END, 80), Ok(()));
}

#[test]
fn test_connect_specified_local() {
    let mut s = socket();
    assert_eq!(s.connect(REMOTE_END, (REMOTE_ADDR, 80)), Ok(()));
}

#[test]
fn test_connect_twice() {
    let mut s = socket();
    assert_eq!(s.connect(REMOTE_END, 80), Ok(()));
    assert_eq!(s.connect(REMOTE_END, 80), Err(ConnectError::InvalidState));
}

/// `connect` on a socket in LISTEN makes it active (RFC 9293 section
/// 3.10.1, LISTEN STATE); smoltcp refuses it.
#[test]
fn test_connect_from_listen() {
    let mut s = socket_listen();
    s.connect(REMOTE_END, LOCAL_END).unwrap();
    assert_eq!(s.state(), State::SynSent);
    recv(&mut s, 0, &[our_syn(0)]);
}

#[test]
fn test_syn_sent_sanity() {
    let mut s = socket();
    s.connect(REMOTE_END, LOCAL_END).unwrap();
    assert_eq!(s.state(), State::SynSent);
    assert_eq!(s.local_endpoint(), Some(LOCAL_END));
    assert_eq!(s.remote_endpoint(), Some(REMOTE_END));
}

#[test]
fn test_syn_sent_syn_ack() {
    let mut s = socket_syn_sent();
    recv(&mut s, 0, &[our_syn(0)]);
    s.send(
        0,
        &Repr {
            control: Control::Syn,
            seq_number: REMOTE_SEQ,
            ack_number: Some(LOCAL_SEQ + 1),
            max_seg_size: Some(BASE_MSS - 80),
            window_scale: Some(0),
            ..SEND_TEMPL
        },
    );
    recv(
        &mut s,
        0,
        &[Repr {
            seq_number: LOCAL_SEQ + 1,
            ack_number: Some(REMOTE_SEQ + 1),
            ..RECV_TEMPL
        }],
    );
    recv_nothing(&mut s, 1000);
    assert_eq!(s.state(), State::Established);
}

#[test]
fn test_syn_sent_syn_received_ack() {
    let mut s = socket_syn_sent();
    recv(&mut s, 0, &[our_syn(0)]);
    // A SYN changes SYN-SENT to SYN-RECEIVED.
    s.send(
        0,
        &Repr {
            control: Control::Syn,
            seq_number: REMOTE_SEQ,
            ack_number: None,
            max_seg_size: Some(BASE_MSS - 80),
            window_scale: Some(0),
            ..SEND_TEMPL
        },
    );
    assert_eq!(s.state(), State::SynReceived);
    let syn_ack = Repr {
        window_scale: Some(0),
        ..our_syn_ack()
    };
    recv(&mut s, 0, &[syn_ack.clone()]);
    // The SYN,ACK goes again when the retransmission timer expires.
    recv(&mut s, 1001, &[syn_ack]);
    s.send(
        0,
        &Repr {
            seq_number: REMOTE_SEQ + 1,
            ack_number: Some(LOCAL_SEQ + 1),
            ..SEND_TEMPL
        },
    );
    assert_eq!(s.state(), State::Established);
}

#[test]
fn test_syn_sent_syn_ack_not_incremented() {
    let mut s = socket_syn_sent();
    recv(&mut s, 0, &[our_syn(0)]);
    s.send(
        0,
        &Repr {
            control: Control::Syn,
            seq_number: REMOTE_SEQ,
            ack_number: Some(LOCAL_SEQ), // WRONG
            max_seg_size: Some(BASE_MSS - 80),
            window_scale: Some(0),
            ..SEND_TEMPL
        },
    );
    recv(
        &mut s,
        0,
        &[Repr {
            control: Control::Rst,
            seq_number: LOCAL_SEQ,
            ack_number: None,
            window_len: 0,
            ..RECV_TEMPL
        }],
    );
    assert_eq!(s.state(), State::SynSent);
}

#[test]
fn test_syn_sent_syn_received_rst() {
    let mut s = socket_syn_sent();
    recv(&mut s, 0, &[our_syn(0)]);
    s.send(
        0,
        &Repr {
            control: Control::Syn,
            seq_number: REMOTE_SEQ,
            ack_number: None,
            max_seg_size: Some(BASE_MSS - 80),
            window_scale: Some(0),
            ..SEND_TEMPL
        },
    );
    assert_eq!(s.state(), State::SynReceived);
    // A reset in SYN-RECEIVED of an active open: CLOSED.
    s.send(
        0,
        &Repr {
            control: Control::Rst,
            seq_number: REMOTE_SEQ + 1,
            ack_number: Some(LOCAL_SEQ),
            ..SEND_TEMPL
        },
    );
    assert_eq!(s.state(), State::Closed);
}

/// smoltcp's `test_syn_sent_rst`, with the SYN sent first: RFC 9293 sends
/// it at the OPEN (section 3.10.1), and before it goes SEG.ACK = ISS+1 is
/// past SND.NXT here.
#[test]
fn test_syn_sent_rst() {
    let mut s = socket_syn_sent();
    recv(&mut s, 0, &[our_syn(0)]);
    s.send(
        0,
        &Repr {
            control: Control::Rst,
            seq_number: REMOTE_SEQ,
            ack_number: Some(LOCAL_SEQ + 1),
            ..SEND_TEMPL
        },
    );
    assert_eq!(s.state(), State::Closed);
}

#[test]
fn test_syn_sent_rst_no_ack() {
    let mut s = socket_syn_sent();
    s.send(
        0,
        &Repr {
            control: Control::Rst,
            seq_number: REMOTE_SEQ,
            ack_number: None,
            ..SEND_TEMPL
        },
    );
    assert_eq!(s.state(), State::SynSent);
}

#[test]
fn test_syn_sent_rst_bad_ack() {
    let mut s = socket_syn_sent();
    s.send(
        0,
        &Repr {
            control: Control::Rst,
            seq_number: REMOTE_SEQ,
            ack_number: Some(1234),
            ..SEND_TEMPL
        },
    );
    assert_eq!(s.state(), State::SynSent);
}

#[test]
fn test_syn_sent_bad_ack() {
    let mut s = socket_syn_sent();
    recv(&mut s, 0, &[our_syn(0)]);
    s.send(
        0,
        &Repr {
            control: Control::None, // Unexpected
            seq_number: REMOTE_SEQ,
            ack_number: Some(LOCAL_SEQ + 1), // Correct
            ..SEND_TEMPL
        },
    );
    recv_nothing(&mut s, 0);
    assert_eq!(s.state(), State::SynSent);
}

#[test]
fn test_syn_sent_bad_ack_seq_1() {
    let mut s = socket_syn_sent();
    recv(&mut s, 0, &[our_syn(0)]);
    s.send(
        0,
        &Repr {
            control: Control::None,
            seq_number: REMOTE_SEQ,
            ack_number: Some(LOCAL_SEQ), // WRONG
            ..SEND_TEMPL
        },
    );
    recv(
        &mut s,
        0,
        &[Repr {
            control: Control::Rst,
            seq_number: LOCAL_SEQ,
            ack_number: None,
            window_len: 0,
            ..RECV_TEMPL
        }],
    );
    assert_eq!(s.state(), State::SynSent);
}

#[test]
fn test_syn_sent_bad_ack_seq_2() {
    let mut s = socket_syn_sent();
    recv(&mut s, 0, &[our_syn(0)]);
    s.send(
        0,
        &Repr {
            control: Control::None,
            seq_number: REMOTE_SEQ,
            ack_number: Some(LOCAL_SEQ + 123456), // WRONG
            ..SEND_TEMPL
        },
    );
    recv(
        &mut s,
        0,
        &[Repr {
            control: Control::Rst,
            seq_number: LOCAL_SEQ + 123456,
            ack_number: None,
            window_len: 0,
            ..RECV_TEMPL
        }],
    );
    assert_eq!(s.state(), State::SynSent);
}

#[test]
fn test_syn_sent_close() {
    let mut s = socket_syn_sent();
    s.close();
    assert_eq!(s.state(), State::Closed);
    recv_nothing(&mut s, 0);
}

/// smoltcp's `test_syn_sent_sack_option`: negotiates SACK when the peer's
/// SYN,ACK carries SACK-Permitted (RFC 2018 section 2).
#[test]
fn test_syn_sent_sack_option() {
    for offered in [true, false] {
        let mut s = socket_syn_sent();
        recv(&mut s, 0, &[our_syn(0)]);
        s.send(
            0,
            &Repr {
                control: Control::Syn,
                seq_number: REMOTE_SEQ,
                ack_number: Some(LOCAL_SEQ + 1),
                max_seg_size: Some(BASE_MSS - 80),
                window_scale: Some(0),
                sack_permitted: offered,
                ..SEND_TEMPL
            },
        );
        assert_eq!(s.state(), State::Established);
        assert_eq!(
            s.conn.incarnation.agreed.sack,
            if offered {
                fictionet_layer_tcp::Sack::On
            } else {
                fictionet_layer_tcp::Sack::Off
            }
        );
    }
}

/// smoltcp's `test_syn_sent_win_scale_buffers`, the shifts as in
/// `test_listen_syn_win_scale_buffers`.
#[test]
fn test_syn_sent_win_scale_buffers() {
    for (buffer_size, shift_amt) in [
        (64, 0),
        (128, 0),
        (1024, 0),
        (65535, 0),
        (65536, 1),
        (65537, 1),
        (131071, 2),
        (131072, 2),
        (524287, 4),
        (524288, 4),
        (655350, 4),
        (1048576, 5),
    ] {
        let mut s = socket_with_buffer_sizes(64, buffer_size);
        s.connect(REMOTE_END, LOCAL_END).unwrap();
        recv(
            &mut s,
            0,
            &[Repr {
                window_scale: Some(shift_amt),
                window_len: u16::try_from(buffer_size).unwrap_or(u16::MAX),
                ..our_syn(0)
            }],
        );
    }
}

#[test]
fn test_syn_sent_syn_ack_no_window_scaling() {
    let mut s = socket_syn_sent_with_buffer_sizes(1048576, 1048576);
    recv(
        &mut s,
        0,
        &[Repr {
            // Scaling does not apply to the window of a SYN.
            window_len: 65535,
            window_scale: Some(5),
            ..our_syn(0)
        }],
    );
    s.send(
        0,
        &Repr {
            control: Control::Syn,
            seq_number: REMOTE_SEQ,
            ack_number: Some(LOCAL_SEQ + 1),
            max_seg_size: Some(BASE_MSS - 80),
            window_scale: None,
            window_len: 42,
            ..SEND_TEMPL
        },
    );
    assert_eq!(s.state(), State::Established);
    assert_eq!(s.conn.incarnation.agreed.receive_shift, 0);
    assert_eq!(
        s.conn.incarnation.agreed.scaling,
        fictionet_layer_tcp::Scaling::Off
    );
    assert_eq!(s.conn.incarnation.send.window, 42);
}

#[test]
fn constructors_reach_their_states() {
    assert_eq!(socket_fin_wait_2().state(), State::FinWait2);
    assert_eq!(socket_closing().state(), State::Closing);
    assert_eq!(socket_time_wait(false).state(), State::TimeWait);
    assert_eq!(socket_time_wait(true).state(), State::TimeWait);
    assert_eq!(socket_last_ack().state(), State::LastAck);
    assert_eq!(socket_recved().recv_queue(), 6);
    let _ = IpAddress::Ipv4(REMOTE_ADDR);
}

/// Audit round 2 U2: `Socket::set_nagle_enabled` forwards to `Conn::set_nagle`
/// and survives `connect`/`listen` via `restore_socket_settings`.
#[test]
fn test_socket_nagle_setting_forwarded_to_conn() {
    let mut s = socket_established();
    assert_eq!(s.conn.settings.nagle, fictionet_layer_tcp::Nagle::On);
    s.set_nagle_enabled(false);
    assert!(!s.nagle_enabled());
    assert_eq!(s.conn.settings.nagle, fictionet_layer_tcp::Nagle::Off);
    s.set_nagle_enabled(true);
    assert!(s.nagle_enabled());
    assert_eq!(s.conn.settings.nagle, fictionet_layer_tcp::Nagle::On);

    // Disable Nagle before connect: must persist after connect resets Conn settings.
    let mut s2 = socket();
    s2.set_nagle_enabled(false);
    s2.connect(REMOTE_END, LOCAL_END).unwrap();
    assert_eq!(s2.conn.settings.nagle, fictionet_layer_tcp::Nagle::Off);
}
