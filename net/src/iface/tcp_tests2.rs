//! smoltcp 0.14's TCP socket tests, continued: ESTABLISHED, the closing
//! states, and transitions through several (see `tcp_tests` for the
//! differences every test shares).

#![allow(
    clippy::too_many_lines,
    clippy::unreadable_literal,
    clippy::doc_markdown,
    clippy::cloned_ref_to_slice_refs
)]

use std::vec;
use std::vec::Vec;

use super::harness::{
    BASE_MSS, Control, LISTEN_END, LOCAL_END, LOCAL_SEQ, RECV_TEMPL, REMOTE_END, REMOTE_SEQ, Repr,
    SEND_TEMPL, TestSocket, recv, recv_nothing, socket_with_buffer_sizes,
};
use super::tcp_tests::{
    our_fin, our_syn, socket_close_wait, socket_closing, socket_established,
    socket_established_with_buffer_sizes, socket_fin_wait_1, socket_fin_wait_2, socket_last_ack,
    socket_listen, socket_recved, socket_syn_sent, socket_time_wait, their_syn,
};
use crate::socket::tcp::State;

/// The peer's acknowledgment of everything this end sent, `sent` octets
/// past the SYN, with `window`.
fn ack(sent: u32, window: u16) -> Repr {
    Repr {
        seq_number: REMOTE_SEQ + 1,
        ack_number: Some(LOCAL_SEQ + 1 + sent),
        window_len: window,
        ..SEND_TEMPL
    }
}

/// This end's segment at `LOCAL_SEQ + 1 + sent`, acknowledging the peer's
/// `got` octets past its SYN.
fn ours(sent: u32, got: u32) -> Repr {
    Repr {
        seq_number: LOCAL_SEQ + 1 + sent,
        ack_number: Some(REMOTE_SEQ + 1 + got),
        ..RECV_TEMPL
    }
}

/// The peer's segment of `payload` at `REMOTE_SEQ + 1 + at`.
fn data(at: u32, payload: &[u8]) -> Repr {
    Repr {
        seq_number: REMOTE_SEQ + 1 + at,
        ack_number: Some(LOCAL_SEQ + 1),
        payload: payload.to_vec(),
        ..SEND_TEMPL
    }
}

#[test]
fn test_syn_sent_syn_ack_window_scaling() {
    let mut s = socket_syn_sent();
    recv(&mut s, 0, &[our_syn(0)]);
    s.send(
        0,
        &Repr {
            control: Control::Syn,
            seq_number: REMOTE_SEQ,
            ack_number: Some(LOCAL_SEQ + 1),
            max_seg_size: Some(BASE_MSS - 80),
            window_scale: Some(7),
            window_len: 42,
            ..SEND_TEMPL
        },
    );
    assert_eq!(s.state(), State::Established);
    assert_eq!(s.conn.incarnation.agreed.send_shift, 7);
    // Scaling does not apply to the window of a SYN.
    assert_eq!(s.conn.incarnation.send.window, 42);
}

// =============================================================================================
// ESTABLISHED
// =============================================================================================

#[test]
fn test_established_recv() {
    let mut s = socket_established();
    s.send(0, &data(0, b"abcdef"));
    recv(
        &mut s,
        0,
        &[Repr {
            window_len: 58,
            ..ours(0, 6)
        }],
    );
    let mut buf = [0u8; 6];
    assert_eq!(s.recv_slice(&mut buf), Ok(6));
    assert_eq!(&buf, b"abcdef");
}

#[test]
fn test_peek_slice() {
    let mut s = socket_established_with_buffer_sizes(10, 10);
    s.send(0, &data(0, b"0123456"));
    let mut peeked = [0u8; 10];
    let n = s.peek_slice(&mut peeked).unwrap();
    let mut got = [0u8; 10];
    let m = s.recv_slice(&mut got).unwrap();
    assert_eq!(&peeked[..n], &got[..m]);
    assert_eq!(&got[..m], b"0123456");
}

/// smoltcp's `test_peek_slice_buffer_wrap`, its buffer filled by segments:
/// eight octets, six read, then five more after the window update the
/// read owes (RFC 9293 section 3.8.6.2.2), which wrap round the buffer.
#[test]
fn test_peek_slice_buffer_wrap() {
    let mut s = socket_established_with_buffer_sizes(10, 10);
    s.send(0, &data(0, b"01234567"));
    recv(
        &mut s,
        0,
        &[Repr {
            window_len: 2,
            ..ours(0, 8)
        }],
    );
    let mut six = [0u8; 6];
    assert_eq!(s.recv_slice(&mut six), Ok(6));
    recv(
        &mut s,
        0,
        &[Repr {
            window_len: 8,
            ..ours(0, 8)
        }],
    );
    s.send(0, &data(8, b"01234"));
    let mut peeked = [0u8; 10];
    let n = s.peek_slice(&mut peeked).unwrap();
    let mut got = [0u8; 10];
    let m = s.recv_slice(&mut got).unwrap();
    assert_eq!(&peeked[..n], &got[..m]);
    assert_eq!(&got[..m], b"6701234");
}

/// smoltcp's `test_established_rfc2018_cases`, case 2 of RFC 2018 pages 8
/// and 9 (the first of eight 500-octet segments lost): SACK is not
/// implemented, so each later segment is held and answered with a
/// duplicate ACK of 5000 without SACK blocks (RFC 5681 section 4.2).
#[test]
fn test_established_rfc2018_cases() {
    let mut s = socket_established_with_buffer_sizes(4000, 4000);
    let segment: Vec<u8> = b"abcdefghij".repeat(50);
    // RFC 9293 3.8.6.2.2 (MUST-39): the right edge stays where it was
    // until the room beyond it reaches min(RCV.BUFF / 2, Eff.snd.MSS)
    // (536 here: the peer's SYN carried no MSS option, RFC 9293 3.7.1);
    // smoltcp offers all the room (3500) on every ACK.
    let windows = [3500, 3000, 3500, 3000, 3500, 3000, 3500, 3000, 3500, 3000];
    for (offset, window) in (0..5000).step_by(500).zip(windows) {
        s.send(0, &data(offset, &segment));
        recv(
            &mut s,
            0,
            &[Repr {
                window_len: window,
                ..ours(0, offset + 500)
            }],
        );
        let mut buf = [0u8; 500];
        assert_eq!(s.recv_slice(&mut buf), Ok(500));
        assert_eq!(&buf[..], &segment[..]);
    }
    for offset in (500..3500).step_by(500) {
        s.send(0, &data(offset + 5000, &segment));
        recv(
            &mut s,
            0,
            &[Repr {
                window_len: 4000,
                ..ours(0, 5000)
            }],
        );
    }
}

/// smoltcp's `test_established_sack_no_overflow_on_near_max_seqnumber`:
/// out-of-order text just before the sequence space wraps is held and
/// answered with a duplicate ACK (no SACK block, as above).
#[test]
fn test_established_sack_no_overflow_on_near_max_seqnumber() {
    let mut s = socket_listen();
    let irs = 0u32.wrapping_sub(5);
    s.send(
        0,
        &Repr {
            seq_number: irs,
            ..their_syn()
        },
    );
    recv(
        &mut s,
        0,
        &[Repr {
            control: Control::Syn,
            seq_number: LOCAL_SEQ,
            ack_number: Some(irs.wrapping_add(1)),
            max_seg_size: Some(BASE_MSS),
            ..RECV_TEMPL
        }],
    );
    s.send(
        0,
        &Repr {
            seq_number: irs.wrapping_add(1),
            ack_number: Some(LOCAL_SEQ + 1),
            ..SEND_TEMPL
        },
    );
    s.send(
        0,
        &Repr {
            seq_number: irs.wrapping_add(1 + 10),
            ack_number: Some(LOCAL_SEQ + 1),
            payload: b"AAAAAAAAAA".to_vec(),
            ..SEND_TEMPL
        },
    );
    recv(
        &mut s,
        0,
        &[Repr {
            seq_number: LOCAL_SEQ + 1,
            ack_number: Some(irs.wrapping_add(1)),
            ..RECV_TEMPL
        }],
    );
}

/// smoltcp's `test_established_sliding_window_recv`: a 262143-octet
/// receive buffer with scaling agreed. smoltcp sets the shift to 2 by
/// hand; here it is the buffer's (3, see `test_listen_syn_win_scale_buffers`),
/// so 1400 octets in, the window is (262143 - 1400) >> 3.
#[test]
fn test_established_sliding_window_recv() {
    let mut s = socket_with_buffer_sizes(64, 262143);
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
            control: Control::Syn,
            seq_number: LOCAL_SEQ,
            ack_number: Some(REMOTE_SEQ + 1),
            max_seg_size: Some(BASE_MSS),
            window_scale: Some(3),
            window_len: 65535,
            ..RECV_TEMPL
        }],
    );
    s.send(0, &ack(0, 256));
    let segment: Vec<u8> = b"abcdefghijklmn".repeat(100);
    s.send(0, &data(0, &segment));
    recv(
        &mut s,
        0,
        &[Repr {
            window_len: ((262143 - 1400) >> 3) as u16,
            ..ours(0, 1400)
        }],
    );
}

#[test]
fn test_established_send() {
    let mut s = socket_established();
    s.send_slice(b"abcdef").unwrap();
    recv(
        &mut s,
        0,
        &[Repr {
            payload: b"abcdef".to_vec(),
            ..ours(0, 0)
        }],
    );
    assert_eq!(s.send_queue(), 6);
    s.send(0, &ack(6, 256));
    assert_eq!(s.send_queue(), 0);
    s.send_slice(b"foobar").unwrap();
    recv(
        &mut s,
        0,
        &[Repr {
            payload: b"foobar".to_vec(),
            ..ours(6, 0)
        }],
    );
    s.send(0, &ack(12, 256));
    assert_eq!(s.send_queue(), 0);
}

#[test]
fn test_established_send_no_ack_send() {
    let mut s = socket_established();
    s.set_nagle_enabled(false);
    s.send_slice(b"abcdef").unwrap();
    recv(
        &mut s,
        0,
        &[Repr {
            payload: b"abcdef".to_vec(),
            ..ours(0, 0)
        }],
    );
    s.send_slice(b"foobar").unwrap();
    recv(
        &mut s,
        0,
        &[Repr {
            payload: b"foobar".to_vec(),
            ..ours(6, 0)
        }],
    );
}

/// smoltcp's `test_established_send_buf_gt_win`, the peer's window of 16
/// set by its segment. smoltcp sends the 16 octets at once.
#[test]
fn test_established_send_buf_gt_win() {
    let data32: Vec<u8> = (0u8..32).collect();
    let mut s = socket_established();
    s.send(0, &ack(0, 16));
    s.send_slice(&data32).unwrap();
    // Sender SWS avoidance (RFC 9293 section 3.8.6.2.1, rfc/tcp's
    // SenderSwsOk): less than Eff.snd.MSS and than half the largest window
    // the peer offered (256), with more queued than fits, the text waits
    // for the override timeout, one RTO.
    recv_nothing(&mut s, 0);
    recv(
        &mut s,
        1000,
        &[Repr {
            payload: data32[..16].to_vec(),
            ..ours(0, 0)
        }],
    );
}

#[test]
fn test_established_send_window_shrink() {
    let mut s = socket_established();
    s.send_slice(b"abcdef").unwrap();
    recv(
        &mut s,
        0,
        &[Repr {
            payload: b"abcdef".to_vec(),
            ..ours(0, 0)
        }],
    );
    assert_eq!(s.send_queue(), 6);
    // The peer acknowledges nothing, sends data and shrinks its window
    // below what was sent.
    s.send(
        0,
        &Repr {
            window_len: 3,
            ..data(0, b"xyzxyz")
        },
    );
    assert_eq!(s.send_queue(), 6);
    // More data does not go: it does not fit the window.
    s.send_slice(b"foobar").unwrap();
    recv(
        &mut s,
        0,
        &[Repr {
            window_len: 64 - 6,
            ..ours(6, 6)
        }],
    );
}

#[test]
fn test_established_receive_partially_outside_window() {
    let mut s = socket_established();
    s.send(0, &data(0, b"abc"));
    s.recv(|d| {
        assert_eq!(d, b"abc");
        (3, ())
    })
    .unwrap();
    // The peer retransmits, and sends more.
    s.send(0, &data(0, b"abcdef"));
    s.recv(|d| {
        assert_eq!(d, b"def");
        (3, ())
    })
    .unwrap();
}

#[test]
fn test_established_receive_partially_outside_window_fin() {
    let mut s = socket_established();
    s.send(0, &data(0, b"abc"));
    s.recv(|d| {
        assert_eq!(d, b"abc");
        (3, ())
    })
    .unwrap();
    s.send(
        0,
        &Repr {
            control: Control::Fin,
            ..data(0, b"abcdef")
        },
    );
    s.recv(|d| {
        assert_eq!(d, b"def");
        (3, ())
    })
    .unwrap();
    assert_eq!(s.state(), State::CloseWait);
}

/// smoltcp's `test_established_send_wrap`, with the text crossing the end
/// of the sequence space: this end's ISS is 2^32 - 2.
#[test]
fn test_established_send_wrap() {
    let iss = 0u32.wrapping_sub(2);
    let mut s = socket_with_buffer_sizes(64, 64);
    s.connect(REMOTE_END, LOCAL_END).unwrap();
    s.fix_iss_at(iss);
    let _ = s.pull(0).expect("SYN");
    s.send(
        0,
        &Repr {
            control: Control::Syn,
            seq_number: REMOTE_SEQ,
            ack_number: Some(iss.wrapping_add(1)),
            ..SEND_TEMPL
        },
    );
    let _ = s.pull(0).expect("ACK");
    s.send_slice(b"abc").unwrap();
    recv(
        &mut s,
        1000,
        &[Repr {
            seq_number: iss.wrapping_add(1),
            ack_number: Some(REMOTE_SEQ + 1),
            payload: b"abc".to_vec(),
            ..RECV_TEMPL
        }],
    );
    s.send(
        1000,
        &Repr {
            seq_number: REMOTE_SEQ + 1,
            ack_number: Some(iss.wrapping_add(4)),
            ..SEND_TEMPL
        },
    );
    assert_eq!(s.send_queue(), 0);
}

#[test]
fn test_established_no_ack() {
    let mut s = socket_established();
    s.send(
        0,
        &Repr {
            seq_number: REMOTE_SEQ + 1,
            ack_number: None,
            ..SEND_TEMPL
        },
    );
    recv_nothing(&mut s, 0);
}

#[test]
fn test_established_bad_ack() {
    let mut s = socket_established();
    // Below anything this end sent (its ISS): outside the ACK range, which
    // is capped at the octets acknowledged (Linux tcp_ack), so answered with
    // an ACK and dropped (RFC 5961 section 5.2). smoltcp ignores it.
    s.send(
        0,
        &Repr {
            ack_number: Some(LOCAL_SEQ - 1),
            ..ack(0, 256)
        },
    );
    recv(&mut s, 0, &[ours(0, 0)]);
    // Past SND.NXT: an ACK in reply (RFC 9293 section 3.10.7.4), once
    // `INVALID_RATELIMIT_MS` has passed since the last such answer (Linux
    // tcp_invalid_ratelimit); before that the segment is only dropped.
    let past = Repr {
        ack_number: Some(LOCAL_SEQ + 10),
        ..ack(0, 256)
    };
    s.send(499, &past);
    recv_nothing(&mut s, 499);
    s.send(500, &past);
    recv(&mut s, 500, &[ours(0, 0)]);
    assert_eq!(s.conn.incarnation.send.una, s.conn.incarnation.send.next);
}

/// smoltcp's `test_established_bad_seq`: an unacceptable segment is
/// answered with an ACK (RFC 9293 section 3.10.7.4, first check: "an
/// acknowledgment should be sent in reply"), at most once per
/// `INVALID_RATELIMIT_MS` when it carries no text (Linux
/// tcp_invalid_ratelimit, 500 ms); smoltcp limits these to one a second.
#[test]
fn test_established_bad_seq() {
    let mut s = socket_established();
    for (time, answered) in [(0, true), (100, false), (2000, true)] {
        s.send(
            time,
            &Repr {
                seq_number: REMOTE_SEQ + 1 + 256,
                ..ack(0, 256)
            },
        );
        if answered {
            recv(&mut s, time, &[ours(0, 0)]);
        } else {
            recv_nothing(&mut s, time);
        }
    }
    assert_eq!(
        s.conn.incarnation.recv.next,
        fictionet_layer_tcp::CYCLE + u64::from(REMOTE_SEQ) + 1
    );
}

#[test]
fn test_old_data_ack_not_rate_limited() {
    let mut s = socket_established();
    s.send(0, &data(0, b"abcdef"));
    recv(
        &mut s,
        0,
        &[Repr {
            window_len: 58,
            ..ours(0, 6)
        }],
    );
    let mut buf = [0u8; 6];
    assert_eq!(s.recv_slice(&mut buf), Ok(6));
    for time in [100, 200] {
        s.send(time, &data(0, b"abcdef"));
        recv(
            &mut s,
            time,
            &[Repr {
                window_len: 58,
                ..ours(0, 6)
            }],
        );
    }
}

#[test]
fn test_bad_seq_rst_dropped_silently() {
    let mut s = socket_established();
    for (time, payload) in [(0, &b""[..]), (100, &b"abcdef"[..])] {
        s.send(
            time,
            &Repr {
                control: Control::Rst,
                seq_number: REMOTE_SEQ + 1 + 256,
                ack_number: Some(LOCAL_SEQ + 1),
                payload: payload.to_vec(),
                ..SEND_TEMPL
            },
        );
        recv_nothing(&mut s, time);
        assert_eq!(s.state(), State::Established);
    }
}

/// smoltcp's `test_bad_seq_syn_with_data_rate_limited`: a SYN on a
/// synchronized connection gets a challenge ACK (RFC 5961 section 4.2),
/// at most one per 500 ms (section 7; Linux `syn_challenge` through
/// `__tcp_oow_rate_limited`): the second, 100 ms later, is paced.
#[test]
fn test_bad_seq_syn_with_data_rate_limited() {
    let mut s = socket_established();
    for time in [0, 100] {
        s.send(
            time,
            &Repr {
                control: Control::Syn,
                seq_number: REMOTE_SEQ + 1 + 256,
                ack_number: Some(LOCAL_SEQ + 1),
                payload: b"abcdef".to_vec(),
                ..SEND_TEMPL
            },
        );
        if time == 0 {
            recv(&mut s, time, &[ours(0, 0)]);
        } else {
            recv_nothing(&mut s, time);
        }
        assert_eq!(s.state(), State::Established);
    }
}

/// A passive open whose SYN offers timestamps (TSval 7) and `mss`.
fn established_with_stamps(tx_len: usize, mss: u16) -> TestSocket {
    const fn ts_gen() -> u32 {
        0
    }
    let mut s = socket_with_buffer_sizes(tx_len, 64);
    s.set_tsval_generator(Some(ts_gen));
    s.listen(LISTEN_END).unwrap();
    s.send(
        0,
        &Repr {
            max_seg_size: Some(mss),
            timestamp: Some((7, 0)),
            ..their_syn()
        },
    );
    let off = s.conn.incarnation.send_cold.ts_offset;
    recv(
        &mut s,
        0,
        &[Repr {
            control: Control::Syn,
            seq_number: LOCAL_SEQ,
            ack_number: Some(REMOTE_SEQ + 1),
            max_seg_size: Some(BASE_MSS),
            timestamp: Some((off, 7)),
            ..RECV_TEMPL
        }],
    );
    s.send(
        0,
        &Repr {
            window_len: 9999,
            timestamp: Some((8, 0)),
            ..ack(0, 256)
        },
    );
    assert_eq!(s.state(), State::Established);
    s
}

/// smoltcp's `test_established_options_reduce_payload_when_local_mss_limited`:
/// the peer's MSS of 64 less the Timestamps option's 12 octets (RFC 9293
/// section 3.7.1). TSval is this end's clock in milliseconds (0 here);
/// smoltcp's test sets it to 1.
#[test]
fn test_established_options_reduce_payload_when_local_mss_limited() {
    let mut s = established_with_stamps(64, 64);
    let off = s.conn.incarnation.send_cold.ts_offset;
    s.send_slice(&[0; 64]).unwrap();
    recv(
        &mut s,
        0,
        &[Repr {
            payload: vec![0; 64 - 12],
            timestamp: Some((off, 8)),
            ..ours(0, 0)
        }],
    );
}

#[test]
fn test_established_options_reduce_payload_when_remote_mss_limited() {
    let mss = usize::from(BASE_MSS);
    let mut s = established_with_stamps(mss, 9999);
    let off = s.conn.incarnation.send_cold.ts_offset;
    s.send_slice(&vec![0; mss]).unwrap();
    recv(
        &mut s,
        0,
        &[Repr {
            payload: vec![0; mss - 12],
            timestamp: Some((off, 8)),
            ..ours(0, 0)
        }],
    );
}

/// smoltcp's `test_established_tiny_mss_with_options_makes_progress`: the
/// peer's MSS of 10 is smaller than the Timestamps option, so Eff.snd.MSS
/// is zero (RFC 9293 section 3.7.1: "min(SendMSS+20, MMS_S) - TCPhdrsize -
/// IPoptionsize", TCPhdrsize 32) and no text may go: the connection could
/// never send, so the SYN,ACK is answered with a reset and the user told.
/// smoltcp raises the MSS to its minimum and sends.
#[test]
fn test_established_tiny_mss_with_options_makes_progress() {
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
            max_seg_size: Some(10),
            window_scale: Some(0),
            timestamp: Some((500, 0)),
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
            timestamp: Some((0, 500)),
            ..RECV_TEMPL
        }],
    );
    assert_eq!(s.state(), State::Closed);
    assert_eq!(
        s.conn.take_report(),
        Some(fictionet_layer_tcp::Report::Aborted)
    );
    assert!(s.send_slice(&[0; 64]).is_err());
    recv_nothing(&mut s, 0);
}

#[test]
fn test_established_fin() {
    let mut s = socket_established();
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
            ..ours(0, 1)
        }],
    );
    assert_eq!(s.state(), State::CloseWait);
}

#[test]
fn test_established_fin_after_missing() {
    let mut s = socket_established();
    s.send(
        0,
        &Repr {
            control: Control::Fin,
            ..data(6, b"123456")
        },
    );
    recv(&mut s, 0, &[ours(0, 0)]);
    assert_eq!(s.state(), State::Established);
    s.send(0, &data(0, b"abcdef"));
    recv(
        &mut s,
        0,
        &[Repr {
            window_len: 51,
            ..ours(0, 13)
        }],
    );
    assert_eq!(s.state(), State::CloseWait);
}

#[test]
fn test_established_send_fin() {
    let mut s = socket_established();
    s.send_slice(b"abcdef").unwrap();
    s.send(
        0,
        &Repr {
            control: Control::Fin,
            ..ack(0, 256)
        },
    );
    assert_eq!(s.state(), State::CloseWait);
    recv(
        &mut s,
        0,
        &[Repr {
            payload: b"abcdef".to_vec(),
            window_len: 63,
            ..ours(0, 1)
        }],
    );
}

#[test]
fn test_established_rst() {
    let mut s = socket_established();
    s.send(
        0,
        &Repr {
            control: Control::Rst,
            ..ack(0, 256)
        },
    );
    assert_eq!(s.state(), State::Closed);
}

#[test]
fn test_established_rst_no_ack() {
    let mut s = socket_established();
    s.send(
        0,
        &Repr {
            control: Control::Rst,
            ack_number: None,
            ..ack(0, 256)
        },
    );
    assert_eq!(s.state(), State::Closed);
}

#[test]
fn test_established_close() {
    let mut s = socket_established();
    s.close();
    assert_eq!(s.state(), State::FinWait1);
}

/// smoltcp's `test_established_abort`: the reset is RFC 9293 section
/// 3.10.5's `<SEQ=SND.NXT><CTL=RST>`, with no ACK and no window; smoltcp's
/// carries an ACK and the window.
#[test]
fn test_established_abort() {
    let mut s = socket_established();
    s.abort();
    assert_eq!(s.state(), State::Closed);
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
}

/// An ABORT's reset still goes when the socket is opened again before the
/// next poll.
#[test]
fn test_abort_then_listen_sends_the_reset() {
    let mut s = socket_established();
    s.abort();
    s.listen(LISTEN_END).unwrap();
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
    assert_eq!(s.state(), State::Listen);
}

/// An ABORT's reset still goes when the socket connects again before the
/// next poll (RFC 9293 section 3.10.5: "Send a reset segment:
/// <SEQ=SND.NXT><CTL=RST>").
#[test]
fn test_abort_then_connect_sends_the_reset() {
    let mut s = socket_established();
    s.abort();
    s.connect(REMOTE_END, LOCAL_END).unwrap();
    let first = s.pull(0);
    assert_eq!(
        first.as_ref().map(|r| (r.control, r.seq_number)),
        Some((Control::Rst, LOCAL_SEQ + 1)),
        "the reset goes first: {first:?}"
    );
    assert_eq!(s.state(), State::SynSent);
}

/// An ABORT's reset still goes when the socket listens again and takes a
/// SYN before the next poll.
#[test]
fn test_abort_then_listen_and_syn_sends_the_reset() {
    let mut s = socket_established();
    s.abort();
    s.listen(LISTEN_END).unwrap();
    s.send(0, &their_syn());
    assert_eq!(s.state(), State::SynReceived);
    let first = s.pull(0);
    assert_eq!(
        first.as_ref().map(|r| (r.control, r.seq_number)),
        Some((Control::Rst, LOCAL_SEQ + 1)),
        "the reset goes first: {first:?}"
    );
}

#[test]
fn test_established_rst_bad_seq() {
    let mut s = socket_established();
    s.send(
        0,
        &Repr {
            control: Control::Rst,
            seq_number: REMOTE_SEQ, // Wrong seq
            ack_number: None,
            ..SEND_TEMPL
        },
    );
    recv_nothing(&mut s, 0);
    assert_eq!(s.state(), State::Established);
    s.send(
        2000,
        &Repr {
            control: Control::Rst,
            seq_number: REMOTE_SEQ + 1,
            ack_number: None,
            ..SEND_TEMPL
        },
    );
    assert_eq!(s.state(), State::Closed);
}

#[test]
fn test_established_bad_seq_challenge_ack_updated() {
    let mut s = socket_established();
    s.send(
        0,
        &Repr {
            seq_number: REMOTE_SEQ, // Wrong seq
            ..ack(0, 256)
        },
    );
    recv(&mut s, 0, &[ours(0, 0)]);
    assert_eq!(s.state(), State::Established);
    s.send(0, &data(0, b"a"));
    s.send(
        2000,
        &Repr {
            seq_number: REMOTE_SEQ, // Wrong seq
            ..ack(0, 256)
        },
    );
    recv(
        &mut s,
        2000,
        &[Repr {
            window_len: 63,
            ..ours(0, 1)
        }],
    );
}

// =============================================================================================
// FIN-WAIT-1, FIN-WAIT-2, CLOSING
// =============================================================================================

#[test]
fn test_fin_wait_1_fin_ack() {
    let mut s = socket_fin_wait_1();
    recv(&mut s, 0, &[our_fin()]);
    s.send(0, &ack(1, 256));
    assert_eq!(s.state(), State::FinWait2);
}

#[test]
fn test_fin_wait_1_fin_fin() {
    let mut s = socket_fin_wait_1();
    recv(&mut s, 0, &[our_fin()]);
    s.send(
        0,
        &Repr {
            control: Control::Fin,
            ..ack(0, 256)
        },
    );
    assert_eq!(s.state(), State::Closing);
}

#[test]
fn test_fin_wait_1_fin_with_data_queued() {
    let mut s = socket_established();
    s.send(0, &ack(0, 6));
    s.send_slice(b"abcdef123456").unwrap();
    s.close();
    // Sender SWS avoidance (RFC 9293 section 3.8.6.2.1, rfc/tcp's
    // SenderSwsOk): less than Eff.snd.MSS and than half the largest window
    // the peer offered (256), with more queued than fits, the text waits
    // for the override timeout, one RTO.
    recv_nothing(&mut s, 0);
    assert_eq!(
        s.pull(1000),
        Some(Repr {
            control: Control::Psh,
            payload: b"abcdef".to_vec(),
            ..ours(0, 0)
        })
    );
    s.send(0, &ack(6, 6));
    assert_eq!(s.state(), State::FinWait1);
}

#[test]
fn test_fin_wait_1_recv() {
    let mut s = socket_fin_wait_1();
    s.send(0, &data(0, b"abc"));
    assert_eq!(s.state(), State::FinWait1);
    s.recv(|d| {
        assert_eq!(d, b"abc");
        (3, ())
    })
    .unwrap();
}

#[test]
fn test_fin_wait_1_close() {
    let mut s = socket_fin_wait_1();
    s.close();
    assert_eq!(s.state(), State::FinWait1);
}

#[test]
fn test_fin_wait_2_fin() {
    let mut s = socket_fin_wait_2();
    s.send(
        1000,
        &Repr {
            control: Control::Fin,
            ..ack(1, 256)
        },
    );
    assert_eq!(s.state(), State::TimeWait);
}

#[test]
fn test_fin_wait_2_recv() {
    let mut s = socket_fin_wait_2();
    s.send(
        0,
        &Repr {
            ack_number: Some(LOCAL_SEQ + 1 + 1),
            ..data(0, b"abc")
        },
    );
    assert_eq!(s.state(), State::FinWait2);
    s.recv(|d| {
        assert_eq!(d, b"abc");
        (3, ())
    })
    .unwrap();
    recv(
        &mut s,
        0,
        &[Repr {
            window_len: 61,
            ..ours(1, 3)
        }],
    );
}

#[test]
fn test_fin_wait_2_close() {
    let mut s = socket_fin_wait_2();
    s.close();
    assert_eq!(s.state(), State::FinWait2);
}

#[test]
fn test_closing_ack_fin() {
    let mut s = socket_closing();
    recv(
        &mut s,
        0,
        &[Repr {
            window_len: 63,
            ..ours(1, 1)
        }],
    );
    s.send(
        1000,
        &Repr {
            seq_number: REMOTE_SEQ + 1 + 1,
            ack_number: Some(LOCAL_SEQ + 1 + 1),
            ..SEND_TEMPL
        },
    );
    assert_eq!(s.state(), State::TimeWait);
}

#[test]
fn test_closing_close() {
    let mut s = socket_closing();
    s.close();
    assert_eq!(s.state(), State::Closing);
}

// =============================================================================================
// TIME-WAIT
// =============================================================================================

/// smoltcp's `test_time_wait_from_fin_wait_2_ack` and
/// `test_time_wait_from_closing_no_ack`: the constructor takes the ACK of
/// the peer's FIN; nothing more goes.
#[test]
fn test_time_wait_from_fin_wait_2_ack() {
    let mut s = socket_time_wait(false);
    recv_nothing(&mut s, 0);
}

#[test]
fn test_time_wait_from_closing_no_ack() {
    let mut s = socket_time_wait(true);
    recv_nothing(&mut s, 0);
}

#[test]
fn test_time_wait_close() {
    let mut s = socket_time_wait(false);
    s.close();
    assert_eq!(s.state(), State::TimeWait);
}

/// smoltcp's `test_time_wait_retransmit`: the peer's FIN again is
/// acknowledged and restarts the 2 MSL timer (RFC 9293 section 3.10.7.4,
/// TIME-WAIT: "restart the 2 MSL time-wait timeout").
#[test]
fn test_time_wait_retransmit() {
    let mut s = socket_time_wait(false);
    s.send(
        5_000,
        &Repr {
            control: Control::Fin,
            ..ack(1, 256)
        },
    );
    recv(
        &mut s,
        5_000,
        &[Repr {
            window_len: 63,
            ..ours(1, 1)
        }],
    );
    assert_eq!(
        s.conn.incarnation.timers.time_wait,
        5_000 + 2 * fictionet_layer_tcp::MSL_MS
    );
}

/// smoltcp's `test_time_wait_timeout`: TIME-WAIT lasts 2 MSL, 240 s, the
/// MSL taken to be 2 minutes (RFC 9293 sections 3.4.1 and 3.10.7.4,
/// MUST-13); smoltcp's lasts 10 s.
#[test]
fn test_time_wait_timeout() {
    let mut s = socket_time_wait(false);
    assert_eq!(s.state(), State::TimeWait);
    recv_nothing(&mut s, 2 * fictionet_layer_tcp::MSL_MS - 1);
    assert_eq!(s.state(), State::TimeWait);
    recv_nothing(&mut s, 2 * fictionet_layer_tcp::MSL_MS);
    assert_eq!(s.state(), State::Closed);
}

// =============================================================================================
// CLOSE-WAIT, LAST-ACK
// =============================================================================================

#[test]
fn test_close_wait_ack() {
    let mut s = socket_close_wait();
    s.send_slice(b"abcdef").unwrap();
    recv(
        &mut s,
        0,
        &[Repr {
            payload: b"abcdef".to_vec(),
            window_len: 63,
            ..ours(0, 1)
        }],
    );
    s.send(
        0,
        &Repr {
            seq_number: REMOTE_SEQ + 1 + 1,
            ..ack(6, 256)
        },
    );
    assert_eq!(s.send_queue(), 0);
}

/// smoltcp's `test_close_wait_close`: the state stays CLOSE-WAIT until the
/// FIN goes (see `socket_last_ack`).
#[test]
fn test_close_wait_close() {
    let mut s = socket_close_wait();
    s.close();
    assert_eq!(s.state(), State::CloseWait);
    let _ = s.pull(0);
    assert_eq!(s.state(), State::LastAck);
}

#[test]
fn test_last_ack_fin_ack() {
    let mut s = socket_last_ack();
    assert_eq!(s.state(), State::LastAck);
    s.send(
        0,
        &Repr {
            seq_number: REMOTE_SEQ + 1 + 1,
            ..ack(1, 256)
        },
    );
    assert_eq!(s.state(), State::Closed);
}

/// smoltcp's `test_last_ack_ack_not_of_fin` and
/// `test_last_ack_duplicate_ack_challenge_ack`: an ACK of SND.UNA, not of
/// the FIN, is a duplicate and is not answered (RFC 9293 section
/// 3.10.7.4, fifth check: "If the ACK is a duplicate (SEG.ACK =< SND.UNA),
/// it can be ignored"); smoltcp sends a challenge ACK.
#[test]
fn test_last_ack_ack_not_of_fin() {
    let mut s = socket_last_ack();
    s.send(
        0,
        &Repr {
            seq_number: REMOTE_SEQ + 1 + 1,
            ..ack(0, 256)
        },
    );
    recv_nothing(&mut s, 0);
    assert_eq!(s.state(), State::LastAck);
    s.send(
        0,
        &Repr {
            seq_number: REMOTE_SEQ + 1 + 1,
            ..ack(1, 256)
        },
    );
    assert_eq!(s.state(), State::Closed);
}

/// smoltcp's `test_last_ack_partial_ack_no_challenge_ack`: text before the
/// FIN, its ACK alone moves SND.UNA, and the state stays LAST-ACK.
#[test]
fn test_last_ack_partial_ack_no_challenge_ack() {
    let mut s = socket_close_wait();
    s.send_slice(b"x").unwrap();
    s.close();
    recv(
        &mut s,
        0,
        &[Repr {
            control: Control::Fin,
            payload: b"x".to_vec(),
            window_len: 63,
            ..ours(0, 1)
        }],
    );
    assert_eq!(s.state(), State::LastAck);
    s.send(
        0,
        &Repr {
            seq_number: REMOTE_SEQ + 1 + 1,
            ..ack(1, 256)
        },
    );
    recv_nothing(&mut s, 0);
    assert_eq!(s.state(), State::LastAck);
    assert_eq!(
        s.conn.incarnation.send.una,
        fictionet_layer_tcp::CYCLE + u64::from(LOCAL_SEQ) + 2
    );
}

#[test]
fn test_last_ack_close() {
    let mut s = socket_last_ack();
    s.close();
    assert_eq!(s.state(), State::LastAck);
}

// =============================================================================================
// Through several states
// =============================================================================================

#[test]
fn test_listen() {
    let mut s = socket_with_buffer_sizes(64, 64);
    s.listen(LISTEN_END).unwrap();
    assert_eq!(s.state(), State::Listen);
}

#[test]
fn test_three_way_handshake() {
    let mut s = socket_listen();
    s.send(0, &their_syn());
    assert_eq!(s.state(), State::SynReceived);
    assert_eq!(s.local_endpoint(), Some(LOCAL_END));
    assert_eq!(s.remote_endpoint(), Some(REMOTE_END));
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
}

#[test]
fn test_remote_close() {
    let mut s = socket_established();
    s.send(
        0,
        &Repr {
            control: Control::Fin,
            ..ack(0, 256)
        },
    );
    assert_eq!(s.state(), State::CloseWait);
    recv(
        &mut s,
        0,
        &[Repr {
            window_len: 63,
            ..ours(0, 1)
        }],
    );
    s.close();
    recv(
        &mut s,
        0,
        &[Repr {
            control: Control::Fin,
            window_len: 63,
            ..ours(0, 1)
        }],
    );
    assert_eq!(s.state(), State::LastAck);
    s.send(
        0,
        &Repr {
            seq_number: REMOTE_SEQ + 1 + 1,
            ..ack(1, 256)
        },
    );
    assert_eq!(s.state(), State::Closed);
}

#[test]
fn test_local_close() {
    let mut s = socket_established();
    s.close();
    assert_eq!(s.state(), State::FinWait1);
    recv(&mut s, 0, &[our_fin()]);
    s.send(0, &ack(1, 256));
    assert_eq!(s.state(), State::FinWait2);
    s.send(
        0,
        &Repr {
            control: Control::Fin,
            ..ack(1, 256)
        },
    );
    assert_eq!(s.state(), State::TimeWait);
    recv(
        &mut s,
        0,
        &[Repr {
            window_len: 63,
            ..ours(1, 1)
        }],
    );
}

#[test]
fn test_simultaneous_close() {
    let mut s = socket_established();
    s.close();
    recv(&mut s, 0, &[our_fin()]);
    s.send(
        0,
        &Repr {
            control: Control::Fin,
            ..ack(0, 256)
        },
    );
    assert_eq!(s.state(), State::Closing);
    recv(
        &mut s,
        0,
        &[Repr {
            window_len: 63,
            ..ours(1, 1)
        }],
    );
    s.send(
        0,
        &Repr {
            seq_number: REMOTE_SEQ + 1 + 1,
            ..ack(1, 256)
        },
    );
    assert_eq!(s.state(), State::TimeWait);
    recv_nothing(&mut s, 0);
}

#[test]
fn test_simultaneous_close_combined_fin_ack() {
    let mut s = socket_established();
    s.close();
    recv(&mut s, 0, &[our_fin()]);
    s.send(
        0,
        &Repr {
            control: Control::Fin,
            ..ack(1, 256)
        },
    );
    assert_eq!(s.state(), State::TimeWait);
    recv(
        &mut s,
        0,
        &[Repr {
            window_len: 63,
            ..ours(1, 1)
        }],
    );
}

#[test]
fn test_simultaneous_close_raced() {
    let mut s = socket_established();
    s.close();
    s.send(
        0,
        &Repr {
            control: Control::Fin,
            ..ack(0, 256)
        },
    );
    // RFC 9293 §3.10.7.4 (C1): peer FIN in FIN-WAIT-1 enters CLOSING.
    assert_eq!(s.state(), State::Closing);
    recv(
        &mut s,
        0,
        &[Repr {
            control: Control::Fin,
            window_len: 63,
            ..ours(0, 1)
        }],
    );
    assert_eq!(s.state(), State::Closing);
    s.send(
        0,
        &Repr {
            seq_number: REMOTE_SEQ + 1 + 1,
            ..ack(1, 256)
        },
    );
    assert_eq!(s.state(), State::TimeWait);
    recv_nothing(&mut s, 0);
}

#[test]
fn test_simultaneous_close_raced_with_data() {
    let mut s = socket_established();
    s.send_slice(b"abcdef").unwrap();
    s.close();
    s.send(
        0,
        &Repr {
            control: Control::Fin,
            ..ack(0, 256)
        },
    );
    // RFC 9293 §3.10.7.4 (C1): peer FIN in FIN-WAIT-1 enters CLOSING.
    assert_eq!(s.state(), State::Closing);
    recv(
        &mut s,
        0,
        &[Repr {
            control: Control::Fin,
            payload: b"abcdef".to_vec(),
            window_len: 63,
            ..ours(0, 1)
        }],
    );
    s.send(
        0,
        &Repr {
            seq_number: REMOTE_SEQ + 1 + 1,
            ..ack(7, 256)
        },
    );
    assert_eq!(s.state(), State::TimeWait);
    recv_nothing(&mut s, 0);
}

#[test]
fn test_fin_with_data() {
    let mut s = socket_established();
    s.send_slice(b"abcdef").unwrap();
    s.close();
    recv(
        &mut s,
        0,
        &[Repr {
            control: Control::Fin,
            payload: b"abcdef".to_vec(),
            ..ours(0, 0)
        }],
    );
}

#[test]
fn test_mutual_close_with_data_1() {
    let mut s = socket_established();
    s.send_slice(b"abcdef").unwrap();
    s.close();
    recv(
        &mut s,
        0,
        &[Repr {
            control: Control::Fin,
            payload: b"abcdef".to_vec(),
            ..ours(0, 0)
        }],
    );
    s.send(
        0,
        &Repr {
            control: Control::Fin,
            ..ack(7, 256)
        },
    );
    assert_eq!(s.state(), State::TimeWait);
}

#[test]
fn test_mutual_close_with_data_2() {
    let mut s = socket_established();
    s.send_slice(b"abcdef").unwrap();
    s.close();
    recv(
        &mut s,
        0,
        &[Repr {
            control: Control::Fin,
            payload: b"abcdef".to_vec(),
            ..ours(0, 0)
        }],
    );
    s.send(0, &ack(7, 256));
    assert_eq!(s.state(), State::FinWait2);
    s.send(
        0,
        &Repr {
            control: Control::Fin,
            ..ack(7, 256)
        },
    );
    recv(
        &mut s,
        0,
        &[Repr {
            window_len: 63,
            ..ours(7, 1)
        }],
    );
    assert_eq!(s.state(), State::TimeWait);
}

#[test]
fn test_duplicate_seq_ack() {
    let mut s = socket_recved();
    s.send(0, &data(0, b"abcdef"));
    recv(
        &mut s,
        0,
        &[Repr {
            window_len: 58,
            ..ours(0, 6)
        }],
    );
}

/// A `connect` refused for its arguments leaves a socket in TIME-WAIT as it
/// was, as smoltcp's does: the socket is reset only for a connect that is
/// carried out.
#[test]
fn test_refused_connect_keeps_time_wait() {
    let mut s = socket_time_wait(false);
    let unspecified = crate::wire::IpEndpoint::new(
        crate::wire::IpAddress::Ipv4(crate::wire::Ipv4Address::new(192, 168, 1, 2)),
        0,
    );
    assert_eq!(
        s.connect(unspecified, LOCAL_END),
        Err(crate::socket::tcp::ConnectError::Unaddressable)
    );
    assert_eq!(s.state(), State::TimeWait);
}
