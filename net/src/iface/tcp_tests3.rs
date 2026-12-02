//! smoltcp 0.14's TCP socket tests, last part: retransmission, windows,
//! flow control, timeouts and keep-alives, buffers, delayed ACKs, Nagle,
//! timestamps (see `tcp_tests` for the differences every test shares).
//!
//! Differences these share:
//! - Congestion control is RFC 5681's, always on: the initial window is
//!   four segments for an SMSS up to 1095 octets (section 3.1, equation
//!   1), and after a retransmission timeout cwnd is one segment, the loss
//!   window, so one segment is retransmitted until an ACK comes. smoltcp's
//!   tests run without congestion control.
//! - RTT is sampled from timestamps (RFC 7323 section 4.1), so without
//!   them the RTO stays at its initial second (RFC 6298 section 2.1) and
//!   backs off (section 5.5).
//! - Every data segment carries PSH; RFC 1122 section 4.2.2.2 requires it
//!   on the last buffered one, and smoltcp sets it there alone.

#![allow(
    clippy::too_many_lines,
    clippy::unreadable_literal,
    clippy::doc_markdown,
    clippy::cloned_ref_to_slice_refs
)]

use std::vec;

use super::harness::{
    BASE_MSS, Control, LISTEN_END, LOCAL_ADDR, LOCAL_END, LOCAL_PORT, LOCAL_SEQ, OTHER_ADDR,
    RECV_TEMPL, REMOTE_ADDR, REMOTE_END, REMOTE_PORT, REMOTE_SEQ, Repr, SEND_TEMPL, TestSocket,
    recv, recv_exact, recv_nothing, socket_with_buffer_sizes,
};
use super::tcp_tests::{
    our_fin, our_syn, socket_close_wait, socket_established, socket_established_with_buffer_sizes,
    socket_fin_wait_1, socket_last_ack, socket_listen, socket_syn_received, socket_syn_sent,
    their_syn,
};
use crate::socket::tcp::{RecvError, State};
use crate::time::Duration;

const FAR: u64 = u64::MAX;

fn ack(sent: u32, window: u16) -> Repr {
    Repr {
        seq_number: REMOTE_SEQ + 1,
        ack_number: Some(LOCAL_SEQ + 1 + sent),
        window_len: window,
        ..SEND_TEMPL
    }
}

fn ours(sent: u32, got: u32) -> Repr {
    Repr {
        seq_number: LOCAL_SEQ + 1 + sent,
        ack_number: Some(REMOTE_SEQ + 1 + got),
        ..RECV_TEMPL
    }
}

fn text(sent: u32, payload: &[u8]) -> Repr {
    Repr {
        payload: payload.to_vec(),
        ..ours(sent, 0)
    }
}

fn data(at: u32, payload: &[u8]) -> Repr {
    Repr {
        seq_number: REMOTE_SEQ + 1 + at,
        ack_number: Some(LOCAL_SEQ + 1),
        payload: payload.to_vec(),
        ..SEND_TEMPL
    }
}

/// ESTABLISHED from a passive open whose SYN offered `mss`, on buffers of
/// `tx` and `rx` octets. smoltcp's tests set `remote_mss` by hand; an
/// option below the send MSS floor (`MIN_SEND_MSS`, Linux
/// `tcp_min_snd_mss`) is taken as the floor, so a smaller `mss` is set by
/// hand here after the handshake, as smoltcp's tests do, with the initial
/// window it gives.
fn established_mss(mss: u16, tx: usize, rx: usize) -> TestSocket {
    let mut s = socket_with_buffer_sizes(tx, rx);
    s.listen(LISTEN_END).unwrap();
    s.send(
        0,
        &Repr {
            max_seg_size: Some(mss),
            ..their_syn()
        },
    );
    recv(
        &mut s,
        0,
        &[Repr {
            control: Control::Syn,
            seq_number: LOCAL_SEQ,
            ack_number: Some(REMOTE_SEQ + 1),
            max_seg_size: Some(BASE_MSS),
            window_len: u16::try_from(rx).unwrap_or(u16::MAX),
            ..RECV_TEMPL
        }],
    );
    s.send(0, &ack(0, 256));
    assert_eq!(s.state(), State::Established);
    if u64::from(mss) < fictionet_layer_tcp::MIN_SEND_MSS {
        let mss = u64::from(mss);
        s.conn.incarnation.agreed.send_mss = mss;
        s.conn.incarnation.congestion = s.conn.incarnation.congestion.lowered_before_data(mss);
    }
    s
}

// =============================================================================================
// Retransmission
// =============================================================================================

#[test]
fn test_data_retransmit() {
    let mut s = socket_established();
    s.send_slice(b"abcdef").unwrap();
    recv_exact(
        &mut s,
        1000,
        &Repr {
            control: Control::Psh,
            ..text(0, b"abcdef")
        },
    );
    recv_nothing(&mut s, 1050);
    recv_exact(
        &mut s,
        2000,
        &Repr {
            control: Control::Psh,
            ..text(0, b"abcdef")
        },
    );
}

/// smoltcp's `test_congestion_window_limits_data_in_flight`: RFC 5681's
/// initial window for an SMSS of 1024 is four segments (smoltcp's Reno
/// starts at two), and an ACK of one in slow start lets two more go.
#[test]
fn test_congestion_window_limits_data_in_flight() {
    let mut s = established_mss(1024, 8192, 64);
    s.send(0, &ack(0, 65535));
    let all = [b'x'; 8192];
    s.send_slice(&all).unwrap();
    for i in 0..4 {
        recv_exact(
            &mut s,
            0,
            &Repr {
                control: Control::Psh,
                ..text(1024 * i, &all[..1024])
            },
        );
    }
    recv_nothing(&mut s, 0);
    s.send(10, &ack(1024, 65535));
    for i in 4..6 {
        recv_exact(
            &mut s,
            10,
            &Repr {
                control: Control::Psh,
                ..text(1024 * i, &all[..1024])
            },
        );
    }
    recv_nothing(&mut s, 10);
}

/// The first segment is acknowledged, so the duplicate ACKs of the second
/// cover more than recover, which starts at the ISS (RFC 6582 section 3.2
/// steps 1 and 2).
#[test]
fn test_congestion_window_doesnt_limit_fast_retransmit() {
    let mut s = established_mss(1024, 8192, 64);
    s.send(0, &ack(0, 65535));
    let all = [b'x'; 8192];
    s.send_slice(&all).unwrap();
    for _ in 0..4 {
        let _ = s.pull(0).expect("segment");
    }
    recv_nothing(&mut s, 0);
    s.send(5, &ack(1024, 65535));
    for _ in 0..2 {
        let _ = s.pull(5).expect("segment");
    }
    recv_nothing(&mut s, 5);
    for _ in 0..3 {
        s.send(10, &ack(1024, 65535));
    }
    // The fast retransmit goes though cwnd is full.
    recv_exact(
        &mut s,
        20,
        &Repr {
            control: Control::Psh,
            ..text(1024, &all[1024..2048])
        },
    );
}

/// smoltcp's `test_data_retransmit_bursts`: after the timeout cwnd is one
/// segment, so the first goes again alone (RFC 5681 section 3.1), and
/// again at the backed-off RTO.
#[test]
fn test_data_retransmit_bursts() {
    let mut s = established_mss(6, 64, 64);
    s.send_slice(b"abcdef012345").unwrap();
    recv_exact(
        &mut s,
        0,
        &Repr {
            control: Control::Psh,
            ..text(0, b"abcdef")
        },
    );
    recv_exact(
        &mut s,
        0,
        &Repr {
            control: Control::Psh,
            ..text(6, b"012345")
        },
    );
    recv_nothing(&mut s, 0);
    recv_nothing(&mut s, 50);
    recv_exact(
        &mut s,
        1000,
        &Repr {
            control: Control::Psh,
            ..text(0, b"abcdef")
        },
    );
    recv_nothing(&mut s, 1550);
    recv_exact(
        &mut s,
        3000,
        &Repr {
            control: Control::Psh,
            ..text(0, b"abcdef")
        },
    );
}

/// smoltcp's `test_data_retransmit_bursts_half_ack`: the ACK of new data
/// restarts the retransmission timer (RFC 6298 section 5.3), so the second
/// segment goes again one RTO after it, at 1005.
#[test]
fn test_data_retransmit_bursts_half_ack() {
    let mut s = established_mss(6, 64, 64);
    s.send_slice(b"abcdef012345").unwrap();
    let _ = s.pull(0);
    let _ = s.pull(0);
    s.send(5, &ack(6, 6));
    recv_nothing(&mut s, 1004);
    recv_exact(
        &mut s,
        1005,
        &Repr {
            control: Control::Psh,
            ..text(6, b"012345")
        },
    );
    recv_nothing(&mut s, 1550);
}

#[test]
fn test_retransmit_timer_restart_on_partial_ack() {
    let mut s = established_mss(6, 64, 64);
    s.send_slice(b"abcdef012345").unwrap();
    let _ = s.pull(0);
    let _ = s.pull(0);
    s.send(600, &ack(6, 6));
    recv_nothing(&mut s, 1599);
    recv_exact(
        &mut s,
        1600,
        &Repr {
            control: Control::Psh,
            ..text(6, b"012345")
        },
    );
}

#[test]
fn test_data_retransmit_bursts_half_ack_close() {
    let mut s = established_mss(6, 64, 64);
    s.send_slice(b"abcdef012345").unwrap();
    s.close();
    recv_exact(
        &mut s,
        0,
        &Repr {
            control: Control::Psh,
            ..text(0, b"abcdef")
        },
    );
    recv_exact(
        &mut s,
        0,
        &Repr {
            control: Control::Fin,
            ..text(6, b"012345")
        },
    );
    s.send(5, &ack(6, 6));
    recv_exact(
        &mut s,
        1005,
        &Repr {
            control: Control::Fin,
            ..text(6, b"012345")
        },
    );
    recv_nothing(&mut s, 1550);
}

#[test]
fn test_send_data_after_syn_ack_retransmit() {
    let mut s = socket_syn_received();
    let syn_ack = Repr {
        control: Control::Syn,
        seq_number: LOCAL_SEQ,
        ack_number: Some(REMOTE_SEQ + 1),
        max_seg_size: Some(BASE_MSS),
        ..RECV_TEMPL
    };
    recv(&mut s, 50, &[syn_ack.clone()]);
    recv(&mut s, 1050, &[syn_ack]);
    s.send(1050, &ack(0, 256));
    assert_eq!(s.state(), State::Established);
    s.send_slice(b"abcdef").unwrap();
    recv(&mut s, 1050, &[text(0, b"abcdef")]);
}

#[test]
fn test_established_retransmit_for_dup_ack() {
    let mut s = socket_established();
    s.send_slice(b"abc").unwrap();
    recv(&mut s, 1000, &[text(0, b"abc")]);
    assert_eq!(s.send_queue(), 3);
    s.send(1000, &ack(0, 256));
    recv(&mut s, 4000, &[text(0, b"abc")]);
}

/// smoltcp's `..._retransmit_reset_after_ack` tests: three six-octet SENDs
/// into a window of 6, each segment acknowledged before the next. Sender
/// SWS avoidance (RFC 9293 section 3.8.6.2.1, rfc/tcp's `SenderSwsOk`):
/// six octets are below Eff.snd.MSS and half the largest window offered
/// (256), so while more is queued than fits they wait for the override
/// timeout, one RTO after the window last held them (at 1000 and 2005);
/// the last six, all that is queued, fit the window with nothing
/// unacknowledged and go at once (rule 2). smoltcp sends each at once.
/// `got` is what this end acknowledges of the peer, `fin` whether CLOSE
/// was called.
fn retransmit_reset_after_ack(mut s: TestSocket, got: u32, fin: bool) {
    s.send(
        0,
        &Repr {
            seq_number: REMOTE_SEQ + 1 + got,
            ..ack(0, 6)
        },
    );
    s.send_slice(b"abcdef").unwrap();
    s.send_slice(b"123456").unwrap();
    s.send_slice(b"ABCDEF").unwrap();
    if fin {
        s.close();
    }
    recv_nothing(&mut s, 0);
    let parts: [(&[u8], u64); 3] = [(b"abcdef", 1000), (b"123456", 2005), (b"ABCDEF", 2010)];
    for (i, (part, time)) in parts.iter().enumerate() {
        let sent = 6 * u32::try_from(i).unwrap();
        let control = if fin & (i == 2) {
            Control::Fin
        } else {
            Control::None
        };
        if i < 2 {
            recv_nothing(&mut s, time - 1);
        }
        recv(
            &mut s,
            *time,
            &[Repr {
                control,
                payload: part.to_vec(),
                // The peer's FIN, when taken, moved RCV.NXT and not the
                // right edge (RFC 9293 3.8.6.2.2, MUST-39).
                window_len: 64 - u16::try_from(got).unwrap(),
                ..ours(sent, got)
            }],
        );
        s.send(
            time + 5,
            &Repr {
                seq_number: REMOTE_SEQ + 1 + got,
                ..ack(sent + 6, 6)
            },
        );
        if i == 0 {
            // The interface polls after what came: the window holds the
            // next six, and the override timer starts.
            recv_nothing(&mut s, time + 5);
        }
    }
}

#[test]
fn test_established_retransmit_reset_after_ack() {
    retransmit_reset_after_ack(socket_established(), 0, false);
}

/// smoltcp's `test_established_queue_during_retransmission`: the timeout
/// at 2000 (one RTO after the first segment) resends it, and the ACK of
/// two segments lets the third go again.
#[test]
fn test_established_queue_during_retransmission() {
    let mut s = established_mss(6, 64, 64);
    s.send_slice(b"abcdef123456ABCDEF").unwrap();
    recv_exact(
        &mut s,
        1000,
        &Repr {
            control: Control::Psh,
            ..text(0, b"abcdef")
        },
    );
    recv_exact(
        &mut s,
        1005,
        &Repr {
            control: Control::Psh,
            ..text(6, b"123456")
        },
    );
    recv_exact(
        &mut s,
        1010,
        &Repr {
            control: Control::Psh,
            ..text(12, b"ABCDEF")
        },
    );
    recv(&mut s, 3000, &[text(0, b"abcdef")]);
    s.send(3005, &ack(12, 256));
    recv(&mut s, 3010, &[text(12, b"ABCDEF")]);
}

#[test]
fn test_close_wait_retransmit_reset_after_ack() {
    retransmit_reset_after_ack(socket_close_wait(), 1, false);
}

#[test]
fn test_fin_wait_1_retransmit_reset_after_ack() {
    retransmit_reset_after_ack(socket_established(), 0, true);
}

/// smoltcp's `test_fast_retransmit_after_triple_duplicate_ack`, with an
/// SMSS of 3: the initial window is four segments. `aaa` is acknowledged
/// (cwnd 15), so `eee` and `FFF` go, and the duplicate ACKs of `BBB` cover
/// more than recover, which starts at the ISS (RFC 6582 section 3.2 steps
/// 1 and 2). The third duplicate ACK resends `BBB` alone (RFC 5681 section
/// 3.2, step 3); ssthresh is 7 and the window inflated to ssthresh + 3 SMSS
/// = 16 leaves no room past the 15 octets in flight. Under RFC 5681
/// section 4.3, at most half the outstanding segments (5 / 2 = 2) may be
/// sent per RTT during loss recovery: a fourth duplicate ACK inflates cwnd
/// and `ggg` goes, a fifth inflates it again while holding `HHH`. The
/// partial ACK resends `FFF` (RFC 6582 section 3.2 step 5); the full ACK
/// ends recovery and `HHH` goes.
#[test]
fn test_fast_retransmit_after_triple_duplicate_ack() {
    let mut s = established_mss(3, 64, 64);
    s.send_slice(b"aaaBBBcccDDDeeeFFFgggHHH").unwrap();
    recv_exact(
        &mut s,
        1000,
        &Repr {
            control: Control::Psh,
            ..text(0, b"aaa")
        },
    );
    recv_exact(
        &mut s,
        1005,
        &Repr {
            control: Control::Psh,
            ..text(3, b"BBB")
        },
    );
    recv_exact(
        &mut s,
        1010,
        &Repr {
            control: Control::Psh,
            ..text(6, b"ccc")
        },
    );
    recv_exact(
        &mut s,
        1015,
        &Repr {
            control: Control::Psh,
            ..text(9, b"DDD")
        },
    );
    recv_nothing(&mut s, 1015);
    s.send(1050, &ack(3, 256));
    recv(&mut s, 1050, &[text(12, b"eee"), text(15, b"FFF")]);
    for time in [1055, 1060, 1065] {
        s.send(time, &ack(3, 256));
    }
    recv(&mut s, 1100, &[text(3, b"BBB")]);
    assert_eq!(s.conn.incarnation.congestion.ssthresh, 7);
    assert_eq!(s.conn.incarnation.congestion.cwnd, 16);
    let cwnd_before = s.conn.incarnation.congestion.cwnd;
    s.send(1102, &ack(3, 256));
    assert_eq!(s.conn.incarnation.congestion.cwnd, cwnd_before + 3);
    recv(&mut s, 1110, &[text(18, b"ggg")]);
    s.send(1112, &ack(3, 256));
    assert_eq!(s.conn.incarnation.congestion.cwnd, cwnd_before + 6);
    recv_nothing(&mut s, 1113);
    s.send(1115, &ack(15, 256));
    recv(&mut s, 1116, &[text(15, b"FFF")]);
    s.send(1120, &ack(21, 256));
    recv(&mut s, 1121, &[text(21, b"HHH")]);
    s.send(1130, &ack(24, 256));
    assert_eq!(s.send_queue(), 0);
}

/// smoltcp's `test_fast_retransmit_duplicate_detection_with_data`: a
/// segment with data is not a duplicate ACK (RFC 5681 section 2, (b)); it
/// is answered. RFC 5681 counts duplicate ACKs without asking that they
/// be consecutive, so it leaves the count as it was (smoltcp resets it).
#[test]
fn test_fast_retransmit_duplicate_detection_with_data() {
    let mut s = socket_established();
    s.send_slice(b"abc").unwrap();
    recv(&mut s, 1000, &[text(0, b"abc")]);
    s.send(1000, &ack(0, 256));
    s.send(1000, &ack(0, 256));
    assert_eq!(s.conn.incarnation.congestion.duplicate_acks, 2);
    s.send(1000, &data(0, b"xxxxxx"));
    recv(
        &mut s,
        1000,
        &[Repr {
            window_len: 58,
            ..ours(3, 6)
        }],
    );
    assert_eq!(s.conn.incarnation.congestion.duplicate_acks, 2);
}

/// smoltcp's `test_fast_retransmit_duplicate_detection_with_window_update`:
/// a changed window is not a duplicate (RFC 5681 section 2, (e)).
#[test]
fn test_fast_retransmit_duplicate_detection_with_window_update() {
    let mut s = socket_established();
    s.send_slice(b"abc").unwrap();
    recv(&mut s, 1000, &[text(0, b"abc")]);
    s.send(1000, &ack(0, 256));
    s.send(1000, &ack(0, 256));
    assert_eq!(s.conn.incarnation.congestion.duplicate_acks, 2);
    s.send(1000, &ack(0, 400));
    assert_eq!(s.conn.incarnation.congestion.duplicate_acks, 2);
    // The next duplicate (window 400 again) is the third. It acknowledges
    // only the SYN, so it does not cover more than recover, which starts
    // at the ISS (RFC 6582 section 3.2 steps 1 and 2): no fast retransmit.
    s.send(1000, &ack(0, 400));
    assert_eq!(s.conn.incarnation.congestion.duplicate_acks, 3);
    recv_nothing(&mut s, 1000);
}

#[test]
fn test_fast_retransmit_duplicate_detection() {
    let mut s = established_mss(6, 64, 64);
    // Nothing outstanding: not a duplicate (RFC 5681 section 2, (a)).
    s.send(0, &ack(0, 256));
    assert_eq!(s.conn.incarnation.congestion.duplicate_acks, 0);
    s.send_slice(b"xxxxxxyyyyyywwwwwwzzzzzz").unwrap();
    for i in 0..4u64 {
        let _ = s.pull(1000 + 5 * i);
    }
    s.send(1050, &ack(0, 256));
    s.send(1055, &ack(0, 256));
    assert_eq!(s.conn.incarnation.congestion.duplicate_acks, 2);
    // A new ACK ends the count.
    s.send(1060, &ack(18, 256));
    assert_eq!(s.conn.incarnation.congestion.duplicate_acks, 0);
    s.send(1120, &ack(24, 256));
    assert_eq!(s.send_queue(), 0);
}

/// smoltcp's `test_fast_retransmit_dup_acks_counter`: the count does not
/// overflow (it is a `u64`, and fast recovery inflates rather than counts
/// past three).
#[test]
fn test_fast_retransmit_dup_acks_counter() {
    let mut s = socket_established();
    s.send_slice(b"abc").unwrap();
    recv(&mut s, 0, &[text(0, b"abc")]);
    for _ in 0..300 {
        s.send(0, &ack(0, 256));
    }
    assert_eq!(s.conn.incarnation.congestion.duplicate_acks, 300);
}

#[test]
fn test_fast_retransmit_zero_window() {
    let mut s = socket_established();
    s.send(1000, &ack(0, 256));
    s.send_slice(b"abc").unwrap();
    recv(&mut s, 1000, &[text(0, b"abc")]);
    s.send(1050, &ack(0, 256));
    s.send(1050, &ack(0, 256));
    s.send(1050, &ack(0, 0));
    recv_nothing(&mut s, 1050);
}

/// smoltcp's `test_retransmit_exponential_backoff` (RFC 6298 section 5.5).
#[test]
fn test_retransmit_exponential_backoff() {
    let mut s = socket_established();
    s.send_slice(b"abcdef").unwrap();
    recv(&mut s, 0, &[text(0, b"abcdef")]);
    recv_nothing(&mut s, 999);
    recv(&mut s, 1000, &[text(0, b"abcdef")]);
    recv_nothing(&mut s, 2999);
    recv(&mut s, 3000, &[text(0, b"abcdef")]);
}

/// smoltcp's `test_data_retransmit_ack_more_than_expected`: one segment
/// goes again at the timeout (cwnd is one segment), and an ACK of all
/// three, past what was sent since, is taken (SND.NXT as RFC 9293 has it
/// is the highest position sent).
#[test]
fn test_data_retransmit_ack_more_than_expected() {
    let mut s = established_mss(6, 64, 64);
    s.send_slice(b"aaaaaabbbbbbcccccc").unwrap();
    recv(
        &mut s,
        0,
        &[text(0, b"aaaaaa"), text(6, b"bbbbbb"), text(12, b"cccccc")],
    );
    recv_nothing(&mut s, 50);
    recv(&mut s, 1000, &[text(0, b"aaaaaa")]);
    s.send(3000, &ack(6, 256));
    assert_ne!(s.conn.incarnation.timers.retransmit, FAR);
    s.send(3000, &ack(18, 256));
    assert_eq!(s.conn.incarnation.timers.retransmit, FAR);
    assert_eq!(s.send_queue(), 0);
    recv_nothing(&mut s, 5000);
}

#[test]
fn test_retransmit_fin() {
    let mut s = socket_established();
    s.close();
    recv(&mut s, 0, &[our_fin()]);
    recv_nothing(&mut s, 999);
    recv(&mut s, 1000, &[our_fin()]);
}

#[test]
fn test_retransmit_fin_wait() {
    let mut s = socket_fin_wait_1();
    recv(&mut s, 0, &[our_fin()]);
    s.send(
        0,
        &Repr {
            control: Control::Fin,
            ..ack(0, 256)
        },
    );
    recv(
        &mut s,
        0,
        &[Repr {
            window_len: 63,
            ..ours(1, 1)
        }],
    );
    recv_nothing(&mut s, 999);
    recv(
        &mut s,
        1000,
        &[Repr {
            control: Control::Fin,
            window_len: 63,
            ..ours(0, 1)
        }],
    );
    recv_nothing(&mut s, 2999);
    recv(
        &mut s,
        3000,
        &[Repr {
            control: Control::Fin,
            window_len: 63,
            ..ours(0, 1)
        }],
    );
}

// =============================================================================================
// Windows
// =============================================================================================

#[test]
fn test_maximum_segment_size() {
    let mut s = established_mss(1000, 32767, 64);
    s.send(0, &ack(0, 32767));
    s.send_slice(&[0; 1200]).unwrap();
    let got = s.pull(0).expect("segment");
    assert_eq!(got.payload.len(), 1000);
}

/// smoltcp's `test_recv_out_of_recv_win`: the second segment is acknowledged
/// at once (RFC 9293 section 3.8.6.3: at least every second segment), and
/// text past the window offered is not taken.
#[test]
fn test_recv_out_of_recv_win() {
    let mut s = established_mss(32, 64, 64);
    s.set_ack_delay(Some(Duration::from_millis(10)));
    s.send(0, &data(0, &[0; 32]));
    recv_nothing(&mut s, 0);
    s.send(0, &data(32, &[0; 1]));
    recv(
        &mut s,
        0,
        &[Repr {
            window_len: 31,
            ..ours(0, 33)
        }],
    );
    s.recv_slice(&mut [0; 1]).unwrap();
    recv_nothing(&mut s, 0);
    // The 31 octets that fit the window offered are taken; the delayed ACK
    // goes 10 ms after.
    s.send(0, &data(33, &[0; 32]));
    recv_nothing(&mut s, 9);
    recv(
        &mut s,
        10,
        &[Repr {
            window_len: 0,
            ..ours(0, 64)
        }],
    );
}

#[test]
fn test_close_wait_no_window_update() {
    let mut s = socket_established();
    s.send(
        0,
        &Repr {
            control: Control::Fin,
            ..data(0, &[1, 2, 3, 4])
        },
    );
    assert_eq!(s.state(), State::CloseWait);
    recv(
        &mut s,
        0,
        &[Repr {
            window_len: 59,
            ..ours(0, 5)
        }],
    );
    assert_eq!(s.recv_slice(&mut [0; 32]), Ok(4));
    recv_nothing(&mut s, 0);
}

#[test]
fn test_time_wait_no_window_update() {
    let mut s = super::tcp_tests::socket_fin_wait_2();
    s.send(
        0,
        &Repr {
            control: Control::Fin,
            ack_number: Some(LOCAL_SEQ + 2),
            ..data(0, &[1, 2, 3, 4])
        },
    );
    assert_eq!(s.state(), State::TimeWait);
    recv(
        &mut s,
        0,
        &[Repr {
            window_len: 59,
            ..ours(1, 5)
        }],
    );
    assert_eq!(s.recv_slice(&mut [0; 32]), Ok(4));
    assert_eq!(s.recv_slice(&mut [0; 32]), Err(RecvError::Finished));
    recv_nothing(&mut s, 0);
}

/// smoltcp's `test_psh_transmit`: PSH on both segments (see the module's
/// notes); smoltcp's sets it on the second alone.
#[test]
fn test_psh_transmit() {
    let mut s = established_mss(6, 64, 64);
    s.send_slice(b"abcdef").unwrap();
    s.send_slice(b"123456").unwrap();
    recv_exact(
        &mut s,
        0,
        &Repr {
            control: Control::Psh,
            ..text(0, b"abcdef")
        },
    );
    recv_exact(
        &mut s,
        0,
        &Repr {
            control: Control::Psh,
            ..text(6, b"123456")
        },
    );
}

#[test]
fn test_psh_receive() {
    let mut s = socket_established();
    s.send(
        0,
        &Repr {
            control: Control::Psh,
            ..data(0, b"abcdef")
        },
    );
    recv(
        &mut s,
        0,
        &[Repr {
            window_len: 58,
            ..ours(0, 6)
        }],
    );
}

#[test]
fn test_zero_window_ack() {
    let mut s = socket_established_with_buffer_sizes(64, 6);
    s.send(0, &data(0, b"abcdef"));
    recv(
        &mut s,
        0,
        &[Repr {
            window_len: 0,
            ..ours(0, 6)
        }],
    );
    s.send(0, &data(6, b"123456"));
    recv(
        &mut s,
        0,
        &[Repr {
            window_len: 0,
            ..ours(0, 6)
        }],
    );
}

#[test]
fn test_zero_window_ack_not_rate_limited() {
    let mut s = socket_established_with_buffer_sizes(64, 6);
    s.send(0, &data(0, b"abcdef"));
    recv(
        &mut s,
        0,
        &[Repr {
            window_len: 0,
            ..ours(0, 6)
        }],
    );
    for time in [0, 100] {
        s.send(time, &data(6, b"123456"));
        recv(
            &mut s,
            time,
            &[Repr {
                window_len: 0,
                ..ours(0, 6)
            }],
        );
    }
}

/// smoltcp's `test_zero_window_fin`: with RCV.WND zero no segment that
/// occupies sequence space is acceptable (RFC 9293 section 3.10.7.4, Table
/// 6; only ACKs, URGs and RSTs get the "special allowance"), so the FIN is
/// answered with an ACK and not taken. smoltcp takes it.
#[test]
fn test_zero_window_fin() {
    let mut s = socket_established_with_buffer_sizes(64, 6);
    s.send(0, &data(0, b"abcdef"));
    recv(
        &mut s,
        0,
        &[Repr {
            window_len: 0,
            ..ours(0, 6)
        }],
    );
    s.send(
        0,
        &Repr {
            control: Control::Fin,
            ..data(6, b"")
        },
    );
    assert_eq!(s.state(), State::Established);
    recv(
        &mut s,
        0,
        &[Repr {
            window_len: 0,
            ..ours(0, 6)
        }],
    );
}

#[test]
fn test_zero_window_ack_on_window_growth() {
    let mut s = socket_established_with_buffer_sizes(64, 6);
    s.send(0, &data(0, b"abcdef"));
    recv(
        &mut s,
        0,
        &[Repr {
            window_len: 0,
            ..ours(0, 6)
        }],
    );
    recv_nothing(&mut s, 0);
    s.recv(|b| {
        assert_eq!(&b[..3], b"abc");
        (3, ())
    })
    .unwrap();
    recv(
        &mut s,
        0,
        &[Repr {
            window_len: 3,
            ..ours(0, 6)
        }],
    );
    s.recv(|b| {
        assert_eq!(b, b"def");
        (b.len(), ())
    })
    .unwrap();
    recv(
        &mut s,
        0,
        &[Repr {
            window_len: 6,
            ..ours(0, 6)
        }],
    );
}

/// smoltcp's `test_window_update_with_delay_ack`: a window update goes
/// only when the window grows by the smaller of half the buffer and one
/// segment (RFC 9293 section 3.8.6.2.2, receiver SWS avoidance), here
/// three octets; smoltcp announces two.
#[test]
fn test_window_update_with_delay_ack() {
    let mut s = socket_established_with_buffer_sizes(6, 6);
    s.set_ack_delay(Some(Duration::from_millis(10)));
    s.send(0, &data(0, b"abcdef"));
    recv_nothing(&mut s, 5);
    s.recv(|b| {
        assert_eq!(&b[..2], b"ab");
        (2, ())
    })
    .unwrap();
    recv_nothing(&mut s, 5);
    s.recv(|b| {
        assert_eq!(&b[..1], b"c");
        (1, ())
    })
    .unwrap();
    recv(
        &mut s,
        5,
        &[Repr {
            window_len: 3,
            ..ours(0, 6)
        }],
    );
}

#[test]
fn test_fill_peer_window() {
    let mut s = established_mss(6, 64, 64);
    s.send_slice(b"abcdef123456!@#$%^").unwrap();
    recv(
        &mut s,
        0,
        &[text(0, b"abcdef"), text(6, b"123456"), text(12, b"!@#$%^")],
    );
}

#[test]
fn test_announce_window_after_read() {
    let mut s = socket_established_with_buffer_sizes(64, 6);
    s.send(0, &data(0, b"abc"));
    recv(
        &mut s,
        0,
        &[Repr {
            window_len: 3,
            ..ours(0, 3)
        }],
    );
    s.recv(|b| (b.len(), ())).unwrap();
    recv(
        &mut s,
        0,
        &[Repr {
            window_len: 6,
            ..ours(0, 3)
        }],
    );
    s.send(0, &data(6, b"def"));
    recv(
        &mut s,
        0,
        &[Repr {
            window_len: 6,
            ..ours(0, 3)
        }],
    );
    s.send(0, &data(3, b"abc"));
    recv(
        &mut s,
        0,
        &[Repr {
            window_len: 0,
            ..ours(0, 9)
        }],
    );
}

/// smoltcp's zero-window-probe tests: the persist timer runs while text
/// waits on a zero window and nothing is outstanding (RFC 9293 section
/// 3.8.6.1), whether the window closed first or the text came first.
#[test]
fn test_zero_window_probe_enter_on_win_update() {
    let mut s = socket_established();
    s.send_slice(b"abcdef123456!@#$%^").unwrap();
    s.send(0, &ack(0, 0));
    recv_nothing(&mut s, 0);
    assert_ne!(s.conn.incarnation.timers.persist, FAR);
}

#[test]
fn test_zero_window_probe_enter_on_send() {
    let mut s = socket_established();
    s.send(0, &ack(0, 0));
    recv_nothing(&mut s, 0);
    assert_eq!(s.conn.incarnation.timers.persist, FAR);
    s.send_slice(b"abcdef123456!@#$%^").unwrap();
    recv_nothing(&mut s, 0);
    assert_ne!(s.conn.incarnation.timers.persist, FAR);
}

#[test]
fn test_zero_window_probe_exit() {
    let mut s = socket_established();
    s.send_slice(b"abcdef123456!@#$%^").unwrap();
    s.send(0, &ack(0, 0));
    recv_nothing(&mut s, 0);
    assert_ne!(s.conn.incarnation.timers.persist, FAR);
    // A window of 6 is open, but six octets are below Eff.snd.MSS and half
    // the largest window: the same timer, now the SWS override timeout
    // (RFC 9293 section 3.8.6.2.1), lets them go.
    s.send(0, &ack(0, 6));
    recv_nothing(&mut s, 0);
    recv(&mut s, 1000, &[text(0, b"abcdef")]);
}

#[test]
fn test_zero_window_probe_exit_ack() {
    let mut s = socket_established();
    s.send_slice(b"abcdef123456!@#$%^").unwrap();
    s.send(0, &ack(0, 0));
    recv_nothing(&mut s, 0);
    recv(&mut s, 1000, &[text(0, b"a")]);
    // The window opens to 6: held by the sender's SWS avoidance until the
    // override timeout (RFC 9293 section 3.8.6.2.1).
    s.send(1010, &ack(1, 6));
    recv_nothing(&mut s, 1010);
    recv(&mut s, 2010, &[text(1, b"bcdef1")]);
}

/// smoltcp's `test_zero_window_probe_not_capped_by_cwnd`: the probe goes
/// though cwnd is full.
#[test]
fn test_zero_window_probe_not_capped_by_cwnd() {
    let mut s = established_mss(1024, 8192, 64);
    s.send(0, &ack(0, 4096));
    let all = [b'x'; 8192];
    s.send_slice(&all).unwrap();
    for _ in 0..4 {
        let _ = s.pull(0).expect("segment");
    }
    s.send(10, &ack(0, 0));
    recv_nothing(&mut s, 10);
    // The four segments are outstanding: at the retransmission timeout
    // nothing fits the zero window, so the first octet goes again alone as
    // the probe, though cwnd is full.
    recv(
        &mut s,
        1000,
        &[Repr {
            payload: all[..1].to_vec(),
            ..ours(0, 0)
        }],
    );
}

/// smoltcp's `test_zero_window_probe_backoff_nack_reply` and
/// `test_zero_window_probe_backoff_no_reply`: the first probe one RTO
/// after the window closed, then at intervals growing exponentially (RFC
/// 9293 section 3.8.6.1, SHLD-29): the probe is retransmitted as text, so
/// its interval is the RTO, backed off at each timeout (RFC 6298 section
/// 5.5), 1 s then 2 s; smoltcp's are 2 s then 4 s.
#[test]
fn test_zero_window_probe_backoff_nack_reply() {
    let mut s = socket_established();
    s.send_slice(b"abcdef123456!@#$%^").unwrap();
    s.send(0, &ack(0, 0));
    recv_nothing(&mut s, 0);
    recv_nothing(&mut s, 999);
    recv(&mut s, 1000, &[text(0, b"a")]);
    s.send(1100, &ack(0, 0));
    recv_nothing(&mut s, 1999);
    recv(&mut s, 2000, &[text(0, b"a")]);
    s.send(2100, &ack(0, 0));
    recv_nothing(&mut s, 3999);
    recv(&mut s, 4000, &[text(0, b"a")]);
}

#[test]
fn test_zero_window_probe_backoff_no_reply() {
    let mut s = socket_established();
    s.send_slice(b"abcdef123456!@#$%^").unwrap();
    s.send(0, &ack(0, 0));
    recv_nothing(&mut s, 0);
    recv_nothing(&mut s, 999);
    recv(&mut s, 1000, &[text(0, b"a")]);
    recv_nothing(&mut s, 1999);
    recv(&mut s, 2000, &[text(0, b"a")]);
}

#[test]
fn test_zero_window_probe_shift() {
    let mut s = socket_established();
    s.send_slice(b"abcdef123456!@#$%^").unwrap();
    s.send(0, &ack(0, 0));
    recv_nothing(&mut s, 0);
    recv_nothing(&mut s, 999);
    recv(&mut s, 1000, &[text(0, b"a")]);
    recv(&mut s, 2000, &[text(0, b"a")]);
    // The probe is taken; the window is still zero: the next probe, of the
    // next octet, one (backed-off) RTO later.
    s.send(3100, &ack(1, 0));
    recv_nothing(&mut s, 3100);
    recv_nothing(&mut s, 5099);
    recv(&mut s, 5100, &[text(1, b"b")]);
}

// =============================================================================================
// Timeouts and keep-alives
// =============================================================================================

/// smoltcp's `test_listen_timeout`: nothing waits in LISTEN.
#[test]
fn test_listen_timeout() {
    let mut s = socket_listen();
    s.set_timeout(Some(Duration::from_millis(100)));
    assert_eq!(s.wake(), FAR);
}

/// smoltcp's `test_connect_timeout`: the SYN outstanding past the user
/// timeout deletes the connection (RFC 9293 section 3.9.1.1), with no
/// reset: the reset of section 3.10.5 is ABORT's. smoltcp sends one.
#[test]
fn test_connect_timeout() {
    let mut s = socket();
    s.connect(REMOTE_END, LOCAL_END.port).unwrap();
    s.set_timeout(Some(Duration::from_millis(100)));
    recv(&mut s, 150, &[our_syn(150)]);
    assert_eq!(s.state(), State::SynSent);
    assert_eq!(s.wake(), 250);
    recv_nothing(&mut s, 250);
    assert_eq!(s.state(), State::Closed);
}

fn socket() -> TestSocket {
    super::harness::socket()
}

/// smoltcp's `test_established_timeout`: the timeout runs from the first
/// transmission of the text outstanding, not from when it was set.
#[test]
fn test_established_timeout() {
    let mut s = socket_established();
    s.set_timeout(Some(Duration::from_millis(2000)));
    recv_nothing(&mut s, 250);
    assert_eq!(s.wake(), FAR);
    s.send_slice(b"abcdef").unwrap();
    assert_eq!(s.wake(), 0);
    recv(&mut s, 255, &[text(0, b"abcdef")]);
    assert_eq!(s.wake(), 1255);
    recv(&mut s, 1255, &[text(0, b"abcdef")]);
    assert_eq!(s.wake(), 2255);
    recv_nothing(&mut s, 2255);
    assert_eq!(s.state(), State::Closed);
}

/// smoltcp's `test_established_keep_alive_timeout`: keep-alives with no
/// data (SHLD-12) every 50 ms once nothing was heard for 50 ms (MUST-26),
/// and with two unanswered (MUST-29: one is not enough) and nothing heard
/// for the 100 ms timeout, the connection is deleted, with no reset.
#[test]
fn test_established_keep_alive_timeout() {
    let mut s = socket_established();
    s.set_keep_alive(Some(Duration::from_millis(50)));
    s.set_timeout(Some(Duration::from_millis(100)));
    let probe = Repr {
        seq_number: LOCAL_SEQ,
        ack_number: Some(REMOTE_SEQ + 1),
        ..RECV_TEMPL
    };
    recv_nothing(&mut s, 49);
    recv(&mut s, 50, &[probe.clone()]);
    // Repeat keep-alive probe waits at least RTO (1000 ms) after the unanswered probe (MUST-29).
    assert_eq!(s.wake(), 1050);
    // An answer: heard at 55, resetting unanswered probes; the next probe at 105.
    s.send(55, &ack(0, 256));
    assert_eq!(s.wake(), 105);
    recv(&mut s, 105, &[probe.clone()]);
    recv(&mut s, 1105, &[probe]);
    // Two unanswered: deleted once at least RTO has elapsed after the last probe (2105).
    recv_nothing(&mut s, 2105);
    assert_eq!(s.state(), State::Closed);
}

#[test]
fn test_fin_wait_1_timeout() {
    let mut s = socket_fin_wait_1();
    s.set_timeout(Some(Duration::from_millis(1000)));
    recv(&mut s, 100, &[our_fin()]);
    recv_nothing(&mut s, 1100);
    assert_eq!(s.state(), State::Closed);
}

#[test]
fn test_last_ack_timeout() {
    let mut s = socket_close_wait();
    s.close();
    s.set_timeout(Some(Duration::from_millis(1000)));
    recv(
        &mut s,
        100,
        &[Repr {
            control: Control::Fin,
            window_len: 63,
            ..ours(0, 1)
        }],
    );
    assert_eq!(s.state(), State::LastAck);
    recv_nothing(&mut s, 1100);
    assert_eq!(s.state(), State::Closed);
    let _ = socket_last_ack;
}

/// smoltcp's `test_closed_timeout`: an ABORT's reset goes at once, and
/// then nothing waits.
#[test]
fn test_closed_timeout() {
    let mut s = socket_established();
    s.set_timeout(Some(Duration::from_millis(200)));
    s.abort();
    assert_eq!(s.wake(), 0);
    recv(
        &mut s,
        100,
        &[Repr {
            control: Control::Rst,
            seq_number: LOCAL_SEQ + 1,
            ack_number: None,
            window_len: 0,
            ..RECV_TEMPL
        }],
    );
    assert_eq!(s.wake(), FAR);
}

#[test]
fn test_responds_to_keep_alive() {
    let mut s = socket_established();
    s.send(
        0,
        &Repr {
            seq_number: REMOTE_SEQ,
            ..ack(0, 256)
        },
    );
    recv(&mut s, 0, &[ours(0, 0)]);
}

/// smoltcp's `test_sends_keep_alive`: the first keep-alive an interval
/// after the connection was last heard from (MUST-26); smoltcp sends one
/// at once.
#[test]
fn test_sends_keep_alive() {
    let mut s = socket_established();
    s.set_keep_alive(Some(Duration::from_millis(100)));
    let probe = Repr {
        seq_number: LOCAL_SEQ,
        ack_number: Some(REMOTE_SEQ + 1),
        ..RECV_TEMPL
    };
    assert_eq!(s.wake(), 100);
    recv_nothing(&mut s, 95);
    recv(&mut s, 100, &[probe.clone()]);
    // Repeat probe waits at least RTO (1000 ms) past the previous unanswered probe (MUST-29).
    assert_eq!(s.wake(), 1100);
    recv_nothing(&mut s, 1095);
    recv(&mut s, 1100, &[probe.clone()]);
    s.send(1150, &ack(0, 256));
    assert_eq!(s.wake(), 1250);
    recv_nothing(&mut s, 1245);
    recv(&mut s, 1250, &[probe]);
}

/// Keep-alives are off by default (MUST-25).
#[test]
fn test_keep_alive_off_by_default() {
    let mut s = socket_established();
    assert_eq!(s.keep_alive(), None);
    recv_nothing(&mut s, 10_000_000);
}

/// smoltcp's `test_set_hop_limit`: the hop limit is kept (segments go with
/// the interface's: the IP layer takes no per-socket hop limit yet).
#[test]
fn test_set_hop_limit() {
    let mut s = socket_syn_received();
    s.set_hop_limit(Some(0x2a));
    assert_eq!(s.hop_limit(), Some(0x2a));
}

#[test]
#[should_panic(expected = "the time-to-live value of a packet must not be zero")]
fn test_set_hop_limit_zero() {
    let mut s = socket_syn_received();
    s.set_hop_limit(Some(0));
}

// =============================================================================================
// Buffers
// =============================================================================================

#[test]
fn test_out_of_order() {
    let mut s = socket_established();
    s.send(0, &data(3, b"def"));
    recv(&mut s, 0, &[ours(0, 0)]);
    s.recv(|b| {
        assert_eq!(b, b"");
        (b.len(), ())
    })
    .unwrap();
    s.send(0, &data(0, b"abcdef"));
    recv(
        &mut s,
        0,
        &[Repr {
            window_len: 58,
            ..ours(0, 6)
        }],
    );
    s.recv(|b| {
        assert_eq!(b, b"abcdef");
        (b.len(), ())
    })
    .unwrap();
}

/// smoltcp's `test_buffer_wraparound_rx`: three octets read, the window
/// update sent, then six that wrap round the six-octet buffer. (Without
/// the update the window offered is three, and only three are taken.)
#[test]
fn test_buffer_wraparound_rx() {
    let mut s = socket_established_with_buffer_sizes(64, 6);
    s.send(0, &data(0, b"abc"));
    s.recv(|b| {
        assert_eq!(b, b"abc");
        (b.len(), ())
    })
    .unwrap();
    recv(
        &mut s,
        0,
        &[Repr {
            window_len: 6,
            ..ours(0, 3)
        }],
    );
    s.send(0, &data(3, b"defghi"));
    let mut got = [0; 6];
    assert_eq!(s.recv_slice(&mut got), Ok(6));
    assert_eq!(&got, b"defghi");
}

/// smoltcp's `test_buffer_wraparound_tx`, the buffer's first three octets
/// taken by an ACK.
#[test]
fn test_buffer_wraparound_tx() {
    let mut s = socket_established_with_buffer_sizes(9, 64);
    s.set_nagle_enabled(false);
    assert_eq!(s.send_slice(b"xxxyyy"), Ok(6));
    recv(&mut s, 0, &[text(0, b"xxxyyy")]);
    s.send(0, &ack(3, 256));
    assert_eq!(s.send_queue(), 3);
    assert_eq!(s.send_slice(b"abcdef"), Ok(6));
    recv(&mut s, 0, &[text(6, b"abcdef")]);
}

#[test]
fn test_rx_close_fin() {
    let mut s = socket_established();
    s.send(
        0,
        &Repr {
            control: Control::Fin,
            ..data(0, b"abc")
        },
    );
    s.recv(|d| {
        assert_eq!(d, b"abc");
        (3, ())
    })
    .unwrap();
    assert_eq!(s.recv(|_| (0, ())), Err(RecvError::Finished));
}

#[test]
fn test_rx_close_fin_in_fin_wait_1() {
    let mut s = socket_fin_wait_1();
    s.send(
        0,
        &Repr {
            control: Control::Fin,
            ..data(0, b"abc")
        },
    );
    // RFC 9293 §3.10.7.4 (C1) + §3.6 (U4): FIN in FIN-WAIT-1 enters CLOSING;
    // already-received bytes drain first, then RECEIVE returns connection closing.
    assert_eq!(s.state(), State::Closing);
    s.recv(|d| {
        assert_eq!(d, b"abc");
        (3, ())
    })
    .unwrap();
    assert_eq!(s.recv(|_| (0, ())), Err(RecvError::Finished));
}

#[test]
fn test_rx_close_fin_in_fin_wait_2() {
    let mut s = super::tcp_tests::socket_fin_wait_2();
    s.send(
        0,
        &Repr {
            control: Control::Fin,
            ack_number: Some(LOCAL_SEQ + 2),
            ..data(0, b"abc")
        },
    );
    assert_eq!(s.state(), State::TimeWait);
    s.recv(|d| {
        assert_eq!(d, b"abc");
        (3, ())
    })
    .unwrap();
    assert_eq!(s.recv(|_| (0, ())), Err(RecvError::Finished));
}

/// smoltcp's `test_rx_close_fin_with_hole` and `test_rx_close_rst_with_hole`:
/// a reset whose SEG.SEQ is not RCV.NXT is answered with a challenge ACK
/// and not taken (RFC 5961 section 3.2, RFC 9293 section 3.10.7.4); smoltcp
/// takes one anywhere in the window. A reset at RCV.NXT is taken.
#[test]
fn test_rx_close_fin_with_hole() {
    let mut s = socket_established();
    s.send(0, &data(0, b"abc"));
    s.send(
        0,
        &Repr {
            control: Control::Fin,
            ..data(6, b"ghi")
        },
    );
    recv(
        &mut s,
        0,
        &[Repr {
            window_len: 61,
            ..ours(0, 3)
        }],
    );
    s.recv(|d| {
        assert_eq!(d, b"abc");
        (3, ())
    })
    .unwrap();
    s.recv(|d| {
        assert_eq!(d, b"");
        (0, ())
    })
    .unwrap();
    s.send(
        0,
        &Repr {
            control: Control::Rst,
            ..data(9, b"")
        },
    );
    recv(
        &mut s,
        0,
        &[Repr {
            window_len: 61,
            ..ours(0, 3)
        }],
    );
    assert_eq!(s.state(), State::Established);
    s.send(
        0,
        &Repr {
            control: Control::Rst,
            ..data(3, b"")
        },
    );
    assert_eq!(s.recv(|_| (0, ())), Err(RecvError::InvalidState));
}

/// smoltcp's `test_rx_close_rst`: a reset flushes the buffers (RFC 9293
/// section 3.10.7.4: "All segment queues should be flushed"), so what was
/// not read is gone; smoltcp keeps it readable.
#[test]
fn test_rx_close_rst() {
    let mut s = socket_established();
    s.send(0, &data(0, b"abc"));
    s.send(
        0,
        &Repr {
            control: Control::Rst,
            ..data(3, b"")
        },
    );
    assert_eq!(s.state(), State::Closed);
    assert_eq!(s.recv(|_| (0, ())), Err(RecvError::InvalidState));
}

#[test]
fn test_rx_close_rst_with_hole() {
    let mut s = socket_established();
    s.send(0, &data(0, b"abc"));
    s.send(0, &data(6, b"ghi"));
    recv(
        &mut s,
        0,
        &[Repr {
            window_len: 61,
            ..ours(0, 3)
        }],
    );
    s.send(
        0,
        &Repr {
            control: Control::Rst,
            ..data(9, b"")
        },
    );
    recv(
        &mut s,
        0,
        &[Repr {
            window_len: 61,
            ..ours(0, 3)
        }],
    );
    s.recv(|d| {
        assert_eq!(d, b"abc");
        (3, ())
    })
    .unwrap();
    assert_eq!(s.state(), State::Established);
}

// =============================================================================================
// Delayed ACKs and Nagle
// =============================================================================================

#[test]
fn test_delayed_ack() {
    let mut s = socket_established();
    s.set_ack_delay(Some(Duration::from_millis(10)));
    s.send(0, &data(0, b"abc"));
    recv_nothing(&mut s, 0);
    recv(
        &mut s,
        11,
        &[Repr {
            window_len: 61,
            ..ours(0, 3)
        }],
    );
}

/// A one-second delayed-ACK setting still acknowledges within half a
/// second, as RFC 9293 section 3.8.6.3 requires.
#[test]
fn test_delayed_ack_under_half_second() {
    let mut s = socket_established();
    s.set_ack_delay(Some(Duration::from_millis(1000)));
    s.send(0, &data(0, b"abc"));
    recv_nothing(&mut s, 0);
    recv(
        &mut s,
        499,
        &[Repr {
            window_len: 61,
            ..ours(0, 3)
        }],
    );
}

#[test]
fn test_delayed_ack_win() {
    let mut s = socket_established();
    s.set_ack_delay(Some(Duration::from_millis(10)));
    s.send(0, &data(0, b"abc"));
    s.recv(|d| {
        assert_eq!(d, b"abc");
        (3, ())
    })
    .unwrap();
    recv_nothing(&mut s, 0);
    recv(
        &mut s,
        11,
        &[Repr {
            window_len: 61,
            ..ours(0, 3)
        }],
    );
}

#[test]
fn test_delayed_ack_reply() {
    let mut s = socket_established();
    s.set_ack_delay(Some(Duration::from_millis(10)));
    s.send(0, &data(0, b"abc"));
    s.recv(|d| {
        assert_eq!(d, b"abc");
        (3, ())
    })
    .unwrap();
    s.send_slice(b"xyz").unwrap();
    recv(
        &mut s,
        0,
        &[Repr {
            payload: b"xyz".to_vec(),
            window_len: 61,
            ..ours(0, 3)
        }],
    );
}

/// smoltcp's `test_delayed_ack_every_rmss` and `..._or_more`: an ACK goes
/// at once for every second segment (RFC 9293 section 3.8.6.3: "an ACK
/// SHOULD be generated for at least every second full-sized segment");
/// smoltcp waits for a full receive MSS of octets.
#[test]
fn test_delayed_ack_every_rmss() {
    let mss: u32 = 536;
    let mut s = socket_established_with_buffer_sizes(2 * 536, 2 * 536);
    s.set_ack_delay(Some(Duration::from_millis(10)));
    s.send(0, &data(0, &vec![0; 535]));
    recv_nothing(&mut s, 0);
    s.send(0, &data(mss - 1, b"a"));
    recv(
        &mut s,
        0,
        &[Repr {
            window_len: 536,
            ..ours(0, mss)
        }],
    );
    s.send(0, &data(mss, b"a"));
    recv_nothing(&mut s, 0);
}

#[test]
fn test_nagle() {
    let mut s = established_mss(6, 64, 64);
    s.send_slice(b"abcdef").unwrap();
    recv(&mut s, 0, &[text(0, b"abcdef")]);
    s.send_slice(b"foobar").unwrap();
    recv(&mut s, 0, &[text(6, b"foobar")]);
    s.send_slice(b"aaabbbccc").unwrap();
    recv(&mut s, 0, &[text(12, b"aaabbb")]);
    s.send(0, &ack(18, 256));
    recv(&mut s, 0, &[text(18, b"ccc")]);
}

/// smoltcp's `test_nagle_works_with_reduced_payload_from_options`: a
/// segment of Eff.snd.MSS (the peer's 64 less the Timestamps option's 12)
/// is full-sized, and goes with data outstanding.
#[test]
fn test_nagle_works_with_reduced_payload_from_options() {
    const fn ts_gen() -> u32 {
        0
    }
    let mut s = socket_with_buffer_sizes(256, 64);
    s.set_tsval_generator(Some(ts_gen));
    s.listen(LISTEN_END).unwrap();
    s.send(
        0,
        &Repr {
            max_seg_size: Some(64),
            timestamp: Some((7, 0)),
            ..their_syn()
        },
    );
    let _ = s.pull(0).expect("SYN,ACK");
    s.send(
        0,
        &Repr {
            timestamp: Some((8, 0)),
            ..ack(0, 256)
        },
    );
    let off = s.conn.incarnation.send_cold.ts_offset;
    s.send_slice(b"abcdef").unwrap();
    recv(
        &mut s,
        0,
        &[Repr {
            timestamp: Some((off, 8)),
            ..text(0, b"abcdef")
        }],
    );
    s.send_slice(&[0; 64 - 12]).unwrap();
    recv(
        &mut s,
        0,
        &[Repr {
            timestamp: Some((off, 8)),
            ..text(6, &[0; 52])
        }],
    );
}

/// smoltcp's `test_final_packet_in_stream_doesnt_wait_for_nagle`: the last
/// small segment waits for the ACK of the data outstanding (RFC 9293
/// section 3.7.4: the sender "buffers all user data (regardless of the PSH
/// bit) until the outstanding data has been acknowledged or until the TCP
/// endpoint can send a full-sized segment"), its FIN with it; smoltcp lets
/// the last segment go at once.
#[test]
fn test_final_packet_in_stream_doesnt_wait_for_nagle() {
    let mut s = established_mss(6, 64, 64);
    s.send_slice(b"abcdef0").unwrap();
    s.close();
    recv_exact(
        &mut s,
        0,
        &Repr {
            control: Control::Psh,
            ..text(0, b"abcdef")
        },
    );
    recv_nothing(&mut s, 0);
    s.send(0, &ack(6, 256));
    recv_exact(
        &mut s,
        0,
        &Repr {
            control: Control::Fin,
            ..text(6, b"0")
        },
    );
}

#[test]
fn test_doesnt_accept_wrong_port() {
    let s = socket_established_with_buffer_sizes(64, 6);
    assert!(!s.accepts(&Repr {
        dst_port: LOCAL_PORT + 1,
        ..ack(0, 256)
    }));
    assert!(!s.accepts(&Repr {
        src_port: REMOTE_PORT + 1,
        ..ack(0, 256)
    }));
}

#[test]
fn test_doesnt_accept_wrong_ip() {
    let s = socket_established();
    let seg = data(0, b"abcdef");
    assert!(s.accepts_between(&seg, REMOTE_ADDR, LOCAL_ADDR));
    assert!(!s.accepts_between(&seg, OTHER_ADDR, LOCAL_ADDR));
    assert!(!s.accepts_between(&seg, REMOTE_ADDR, OTHER_ADDR));
}

/// A listening socket bound to an address takes connections to it alone
/// (smoltcp's `listen` on an endpoint with an address).
#[test]
fn test_listen_on_address() {
    let mut s = socket();
    s.listen(LOCAL_END).unwrap();
    assert!(s.accepts_between(&their_syn(), REMOTE_ADDR, LOCAL_ADDR));
    assert!(!s.accepts_between(&their_syn(), REMOTE_ADDR, OTHER_ADDR));
}

// =============================================================================================
// Timestamps
// =============================================================================================

/// smoltcp's `test_tsval_established_connection`: TSval is this end's
/// clock in milliseconds, TSecr the peer's latest TSval (RFC 7323 section
/// 3.2), once both SYNs carried the option.
#[test]
fn test_tsval_established_connection() {
    const fn ts_gen() -> u32 {
        0
    }
    let mut s = socket_with_buffer_sizes(64, 64);
    s.set_tsval_generator(Some(ts_gen));
    s.listen(LISTEN_END).unwrap();
    s.send(
        0,
        &Repr {
            timestamp: Some((7, 0)),
            ..their_syn()
        },
    );
    let _ = s.pull(0).expect("SYN,ACK");
    s.send(
        0,
        &Repr {
            timestamp: Some((8, 0)),
            ..ack(0, 256)
        },
    );
    let off = s.conn.incarnation.send_cold.ts_offset;
    s.send_slice(b"abcdef").unwrap();
    recv(
        &mut s,
        1,
        &[Repr {
            timestamp: Some((off.wrapping_add(1), 8)),
            ..text(0, b"abcdef")
        }],
    );
    s.send(
        2,
        &Repr {
            timestamp: Some((500, off.wrapping_add(1))),
            ..ack(6, 256)
        },
    );
    assert_eq!(s.send_queue(), 0);
    s.send_slice(b"foobar").unwrap();
    recv(
        &mut s,
        3,
        &[Repr {
            timestamp: Some((off.wrapping_add(3), 500)),
            ..text(6, b"foobar")
        }],
    );
}

#[test]
fn test_tsval_disabled_in_remote_client() {
    let mut s = socket_listen();
    s.send(0, &their_syn());
    recv(
        &mut s,
        0,
        &[Repr {
            control: Control::Syn,
            seq_number: LOCAL_SEQ,
            ack_number: Some(REMOTE_SEQ + 1),
            max_seg_size: Some(BASE_MSS),
            ..RECV_TEMPL
        }],
    );
    s.send(0, &ack(0, 256));
    assert_eq!(s.state(), State::Established);
    s.send_slice(b"abcdef").unwrap();
    recv(&mut s, 0, &[text(0, b"abcdef")]);
}

/// smoltcp's `test_tsval_disabled_in_local_server`: timestamps are off by
/// default, so a peer SYN offering timestamps is answered without them.
#[test]
fn test_tsval_disabled_in_local_server() {
    let mut s = socket_listen();
    s.send(
        0,
        &Repr {
            timestamp: Some((500, 0)),
            ..their_syn()
        },
    );
    recv(
        &mut s,
        0,
        &[Repr {
            control: Control::Syn,
            seq_number: LOCAL_SEQ,
            ack_number: Some(REMOTE_SEQ + 1),
            max_seg_size: Some(BASE_MSS),
            timestamp: None,
            ..RECV_TEMPL
        }],
    );
    s.send(
        0,
        &Repr {
            timestamp: Some((501, 0)),
            ..ack(0, 256)
        },
    );
    assert_eq!(s.state(), State::Established);
    s.send_slice(b"abcdef").unwrap();
    recv(&mut s, 0, &[text(0, b"abcdef")]);
}

#[test]
fn test_tsval_disabled_in_remote_server() {
    const fn ts_gen() -> u32 {
        0
    }
    let mut s = socket_with_buffer_sizes(64, 64);
    s.set_tsval_generator(Some(ts_gen));
    s.connect(REMOTE_END, LOCAL_END).unwrap();
    recv(
        &mut s,
        0,
        &[Repr {
            timestamp: Some((0, 0)),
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
            window_scale: Some(0),
            ..SEND_TEMPL
        },
    );
    recv(&mut s, 0, &[ours(0, 0)]);
    s.send_slice(b"abcdef").unwrap();
    recv(&mut s, 0, &[text(0, b"abcdef")]);
}

/// smoltcp's `test_tsval_disabled_in_local_client`: timestamps are off by
/// default, so our SYN omits them and a SYN,ACK carrying them does not enable
/// timestamps on subsequent segments.
#[test]
fn test_tsval_disabled_in_local_client() {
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
            timestamp: Some((500, 0)),
            ..SEND_TEMPL
        },
    );
    recv(&mut s, 0, &[ours(0, 0)]);
    s.send_slice(b"abcdef").unwrap();
    recv(&mut s, 0, &[text(0, b"abcdef")]);
}

/// smoltcp's `recv_error_check`: before the connection is open (LISTEN,
/// SYN-SENT, SYN-RECEIVED) there is nothing to read, and every read call
/// answers `InvalidState` (smoltcp 0.14 `may_recv` is false there).
#[test]
fn test_recv_before_established_is_invalid_state() {
    for mut s in [socket_listen(), socket_syn_sent(), socket_syn_received()] {
        let state = s.state();
        assert_eq!(
            s.recv(|_| (0, ())),
            Err(RecvError::InvalidState),
            "recv in {state}"
        );
        assert_eq!(
            s.recv_slice(&mut [0; 8]),
            Err(RecvError::InvalidState),
            "recv_slice in {state}"
        );
        assert_eq!(
            s.peek_slice(&mut [0; 8]),
            Err(RecvError::InvalidState),
            "peek_slice in {state}"
        );
    }
}

#[test]
fn socket_settings_report_the_effective_row_values() {
    let mut receive = [0; 64];
    let mut send = [0; 64];
    let mut socket = crate::socket::tcp::Socket::new(
        crate::socket::tcp::SocketBuffer::new(&mut receive[..]),
        crate::socket::tcp::SocketBuffer::new(&mut send[..]),
    );
    socket.conn.set_user_timeout(250);
    socket.conn.set_keep_alive(500);
    socket.conn.settings.ack_delay_ms = 12;
    assert!(socket.conn.set_hop_limit(Some(40)));
    socket.conn.set_timestamps(true);

    assert_eq!(socket.timeout(), Some(Duration::from_millis(250)));
    assert_eq!(socket.keep_alive(), Some(Duration::from_millis(500)));
    assert_eq!(socket.ack_delay(), Some(Duration::from_millis(12)));
    assert_eq!(socket.hop_limit(), Some(40));
    assert!(socket.timestamp_enabled());
}

#[test]
fn a_same_ack_with_sack_blocks_enters_fast_recovery() {
    use fictionet_layer_tcp::{Recovery, Sack};
    use fictionet_proto_tcp::segment::SackBlock;

    let mss = 64_u32;
    let mut socket = socket_with_buffer_sizes(512, 512);
    socket.listen(LISTEN_END).unwrap();
    socket.send(
        0,
        &Repr {
            max_seg_size: Some(mss as u16),
            sack_permitted: true,
            ..their_syn()
        },
    );
    let syn_ack = socket.pull(0).expect("SYN,ACK");
    assert!(syn_ack.sack_permitted);
    socket.send(0, &ack(0, 256));
    assert_eq!(socket.state(), State::Established);
    assert_eq!(socket.conn.incarnation.agreed.sack, Sack::On);
    assert_eq!(socket.send_slice(&[5; 256]), Ok(256));
    let una = LOCAL_SEQ + 1;
    for offset in 0..4 {
        let segment = socket.pull(10).expect("data in the first flight");
        assert_eq!(segment.seq_number, una + offset * mss);
        assert_eq!(segment.payload.len(), mss as usize);
    }
    assert_eq!(socket.conn.incarnation.congestion.recovery, Recovery::None);

    let sack_ack = Repr {
        sack: vec![
            SackBlock {
                left: una + mss * 3,
                right: una + mss * 4,
            },
            SackBlock {
                left: una + mss,
                right: una + mss * 3,
            },
        ],
        ..ack(0, 255)
    };
    let network = super::harness::inbound();
    assert_eq!(Repr::decode(&network, &sack_ack.encode(&network)), sack_ack);
    socket.send(20, &sack_ack);
    assert_eq!(socket.conn.incarnation.congestion.recovery, Recovery::Fast);
    assert!(socket.conn.incarnation.congestion.duplicate_acks < 3);
    let retransmitted = socket
        .pull(20)
        .expect("retransmission of the missing range");
    assert_eq!(retransmitted.seq_number, una);
    assert_eq!(retransmitted.payload, vec![5; mss as usize]);
}
