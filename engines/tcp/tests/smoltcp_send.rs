//! Send scenarios from smoltcp 0.14.0's socket tests. Checks concern RFC
//! behavior rather than smoltcp's packetization or initial window choices.

mod support;

use fictionet_engine_tcp::{
    CallError, Config, Options, Report, SackBlock, Segment, State, Timestamps, ToUser, UserCall,
    flags,
};
use support::*;

fn connected(mss: u16, nagle: bool) -> Connected {
    active(
        Config { nagle, ..plain() },
        99,
        5000,
        Options {
            mss: Some(mss),
            ..Options::absent()
        },
    )
}

fn write(c: &mut Connected, bytes: &[u8]) -> Vec<Segment<Buf>> {
    assert!(c.host.command(UserCall::Send {
        data: octets(bytes),
        urgent: false,
        push: true,
    }));
    c.host.sent()
}

fn ack(c: &mut Connected, next: u32, window: u16) -> Vec<Segment<Buf>> {
    assert!(
        c.host
            .arrive(segment(c.peer_next, next, flags::ACK, window, &[]))
    );
    c.host.sent()
}

fn data(packets: &[Segment<Buf>]) -> Vec<u8> {
    packets.iter().flat_map(|p| text(&p.payload)).collect()
}

fn stream(packets: &[Segment<Buf>], start: u32, expected: &[u8]) {
    let mut next = start;
    for p in packets.iter().filter(|p| !p.payload.is_empty()) {
        assert_eq!(p.seq, next, "contiguous stream sequence space");
        assert!(has(p, flags::ACK));
        assert_eq!(p.flags & (flags::RST | flags::SYN), 0);
        next = next.wrapping_add(p.payload.len() as u32);
    }
    assert_eq!(data(packets), expected);
}

fn retransmits(packets: &[Segment<Buf>], start: u32, expected: &[u8]) {
    let head = packets
        .iter()
        .find(|p| !p.payload.is_empty())
        .expect("retransmit the left edge");
    assert_eq!(head.seq, start);
    assert!(has(head, flags::ACK));
    assert_eq!(head.flags & (flags::RST | flags::SYN), 0);
    assert!(
        expected.starts_with(&text(&head.payload)),
        "retransmit unacknowledged stream octets"
    );
}

/// smoltcp `test_established_send`: successive acknowledged writes retain
/// sequence and octet order (RFC 9293 sections 3.7 and 3.10.7.4).
#[test]
fn established_send() {
    let mut c = connected(1000, false);
    stream(&write(&mut c, b"abcdef"), 100, b"abcdef");
    ack(&mut c, 106, 65535);
    assert_eq!(c.host.tcp.in_flight(), 0);
    stream(&write(&mut c, b"foobar"), 106, b"foobar");
    ack(&mut c, 112, 65535);
    assert_eq!(c.host.tcp.in_flight(), 0);
    assert_eq!(c.host.tcp.unsent(), 0);
}

/// smoltcp `test_established_send_no_ack_send`: disabled Nagle permits
/// successive short writes with earlier text in flight (RFC 9293 section 3.7.4).
#[test]
fn established_send_no_ack_send() {
    let mut c = connected(1000, false);
    stream(&write(&mut c, b"abcdef"), 100, b"abcdef");
    stream(&write(&mut c, b"foobar"), 106, b"foobar");
    ack(&mut c, 112, 65535);
    assert_eq!(c.host.tcp.in_flight(), 0);
}

/// smoltcp `test_established_send_buf_gt_win`: queued bytes beyond the
/// peer's right edge stay unsent (RFC 9293 section 3.8.6).
#[test]
fn established_send_buf_gt_win() {
    let mut c = connected(16, false);
    ack(&mut c, 100, 16);
    let bytes: Vec<u8> = (0..32).collect();
    let out = write(&mut c, &bytes);
    stream(&out, 100, &bytes[..16]);
    assert!(
        out.iter()
            .all(|p| p.seq - 100 + p.payload.len() as u32 <= 16)
    );
    stream(&ack(&mut c, 116, 16), 116, &bytes[16..]);
    ack(&mut c, 132, 16);
    assert_eq!(c.host.tcp.in_flight(), 0);
}

/// smoltcp `test_established_send_window_shrink`: tolerate a shrinking
/// window, ACK received text, and defer new data outside it (RFC 9293
/// sections 3.8.6 and 3.10.7.4).
#[test]
fn established_send_window_shrink() {
    let mut c = connected(1000, false);
    stream(&write(&mut c, b"abcdef"), 100, b"abcdef");
    assert!(
        c.host
            .arrive(segment(c.peer_next, 100, flags::ACK, 3, b"xyzxyz"))
    );
    let mut out = c.host.sent();
    out.extend(write(&mut c, b"foobar"));
    assert!(data(&out).is_empty());
    assert!(
        out.iter()
            .any(|p| has(p, flags::ACK) && p.ack == c.peer_next + 6)
    );
    assert_eq!(c.host.read(), b"xyzxyz");
    assert_eq!(c.host.tcp.in_flight(), 6);
    c.peer_next += 6;
    stream(&ack(&mut c, 106, 1000), 106, b"foobar");
    ack(&mut c, 112, 1000);
    assert_eq!(c.host.tcp.in_flight(), 0);
}

/// smoltcp `test_established_send_wrap`: sequence arithmetic wraps
/// modulo 2^32 without altering stream bytes (RFC 9293 section 3.4).
#[test]
fn established_send_wrap() {
    let mut c = active(
        Config {
            nagle: false,
            ..plain()
        },
        u32::MAX - 2,
        5000,
        Options {
            mss: Some(2),
            ..Options::absent()
        },
    );
    stream(&write(&mut c, b"abc"), u32::MAX - 1, b"abc");
    ack(&mut c, 1, 65535);
    assert_eq!(c.host.tcp.in_flight(), 0);
    stream(&write(&mut c, b"def"), 1, b"def");
}

/// smoltcp `test_established_no_ack`: an established segment without
/// ACK is discarded before its text is processed (RFC 9293 section 3.10.7.4).
#[test]
fn established_no_ack() {
    let mut c = connected(1000, false);
    write(&mut c, b"local");
    assert!(c.host.arrive(segment(c.peer_next, 105, 0, 65535, b"peer")));
    assert!(c.host.read().is_empty());
    assert_eq!(c.host.tcp.in_flight(), 5);
    assert_eq!(c.host.tcp.state(), State::Established);
    assert!(c.host.sent().iter().all(|p| !has(p, flags::RST)));
}

/// smoltcp `test_established_bad_ack`: old ACKs cannot release text;
/// ACKs beyond SND.NXT draw the current ACK and are dropped (RFC 9293
/// section 3.10.7.4, fifth step; RFC 5961 section 5.2).
#[test]
fn established_bad_ack() {
    let mut c = connected(1000, false);
    write(&mut c, b"abcdef");
    ack(&mut c, 98, 65535);
    assert_eq!(c.host.tcp.in_flight(), 6);
    let out = ack(&mut c, 110, 65535);
    assert!(
        out.iter()
            .any(|p| has(p, flags::ACK) && p.seq == 106 && p.ack == c.peer_next)
    );
    assert!(out.iter().all(|p| !has(p, flags::RST)));
    assert_eq!(c.host.tcp.in_flight(), 6);
    ack(&mut c, 106, 65535);
    assert_eq!(c.host.tcp.in_flight(), 0);
}

fn options_connection(remote_mss: u16, path_mtu: u64, nagle: bool) -> Connected {
    active(
        Config {
            timestamps_enabled: true,
            ts_offset: 1,
            path_mtu,
            nagle,
            ..plain()
        },
        99,
        5000,
        Options {
            mss: Some(remote_mss),
            timestamps: Some(Timestamps {
                value: 100,
                echo: 0,
            }),
            ..Options::absent()
        },
    )
}

fn timestamp_ack(c: &mut Connected, next: u32, window: u16) -> Vec<Segment<Buf>> {
    let mut p = segment(c.peer_next, next, flags::ACK, window, &[]);
    p.options.timestamps = Some(Timestamps {
        value: 100,
        echo: c.host.now as u32,
    });
    assert!(c.host.arrive(p));
    c.host.sent()
}

fn options_payload_bound(remote_mss: u16, path_mtu: u64) {
    let mut c = options_connection(remote_mss, path_mtu, false);
    let bytes: Vec<u8> = (0..200).map(|i| (i % 251) as u8).collect();
    let mut out = write(&mut c, &bytes);
    let mut next = 100;
    let mut delivered = Vec::new();
    for _ in 0..200 {
        let part = data(&out);
        assert!(!part.is_empty(), "queued data must make progress");
        stream(
            &out,
            next,
            &bytes[delivered.len()..delivered.len() + part.len()],
        );
        for p in out.iter().filter(|p| !p.payload.is_empty()) {
            assert!(p.options.timestamps.is_some());
            // Ten timestamp bytes require at least two padding bytes:
            // the complete TCP header ends on a four-byte boundary.
            assert!(p.payload.len() + 12 <= usize::from(remote_mss));
            assert!(p.payload.len() as u64 + 20 + 20 + 12 <= path_mtu);
        }
        next = next.wrapping_add(part.len() as u32);
        delivered.extend(part);
        out = timestamp_ack(&mut c, next, 65535);
        if delivered.len() == bytes.len() {
            break;
        }
    }
    assert_eq!(delivered, bytes);
    assert_eq!(c.host.tcp.in_flight(), 0);
    assert_eq!(c.host.tcp.unsent(), 0);
}

/// smoltcp `test_established_options_reduce_payload_when_local_mss_limited`:
/// peer MSS minus TCP options bounds payload (RFC 9293 section 3.7.1).
#[test]
fn established_options_reduce_payload_when_local_mss_limited() {
    options_payload_bound(64, 1500);
}

/// smoltcp `test_established_options_reduce_payload_when_remote_mss_limited`:
/// path MTU minus IP and TCP headers bounds payload (RFC 9293 section 3.7.1).
#[test]
fn established_options_reduce_payload_when_remote_mss_limited() {
    options_payload_bound(9999, 104);
}

/// smoltcp `test_established_tiny_mss_with_options_makes_progress`: a tiny
/// MSS that fits timestamps plus text must progress without exceeding
/// MSS (RFC 9293 section 3.7.1). The source's ten-byte offer cannot fit
/// padded TS plus data and must not be clamped upward to send oversized
/// segments. Thirteen bytes allow the corresponding progress check.
#[test]
fn established_tiny_mss_with_options_makes_progress() {
    let mut c = options_connection(10, 1500, false);
    let out = write(&mut c, b"abcdef");
    assert!(out.iter().all(|p| p.payload.is_empty()));
    assert_eq!(c.host.tcp.unsent() + c.host.tcp.in_flight(), 6);
    assert_eq!(c.host.tcp.state(), State::Established);
    assert!(
        !c.host
            .was_told(|n| matches!(n, ToUser::Report(Report::Aborted)))
    );
    options_payload_bound(13, 1500);
}

/// smoltcp `test_established_send_fin`: close follows queued octets in
/// sequence space, with or without piggybacking (RFC 9293 section 3.10.4).
#[test]
fn established_send_fin() {
    let mut c = connected(1000, false);
    let mut out = write(&mut c, b"abcdef");
    assert!(c.host.command(UserCall::Close));
    out.extend(c.host.sent());
    stream(&out, 100, b"abcdef");
    assert!(
        out.iter()
            .any(|p| has(p, flags::FIN | flags::ACK) && p.seq + p.payload.len() as u32 == 106)
    );
    assert_eq!(c.host.tcp.state(), State::FinWaitOne);
    ack(&mut c, 107, 65535);
    assert_eq!(c.host.tcp.state(), State::FinWaitTwo);
}

/// smoltcp `test_data_retransmit_bursts`: a multi-segment flight loses
/// its head; RTO resends the earliest unacknowledged segment (RFC 6298 section 5.4).
#[test]
fn data_retransmit_bursts() {
    let mut c = connected(6, false);
    stream(&write(&mut c, b"abcdef012345"), 100, b"abcdef012345");
    c.host.advance(c.host.tcp.rto());
    let out = c.host.sent();
    let head = out
        .iter()
        .find(|p| !p.payload.is_empty())
        .expect("retransmit head");
    assert_eq!(head.seq, 100);
    assert_eq!(text(&head.payload), b"abcdef"[..head.payload.len()]);
    ack(&mut c, 112, 65535);
    assert_eq!(c.host.tcp.in_flight(), 0);
}

/// smoltcp `test_data_retransmit_bursts_half_ack_close`: a partial ACK
/// before RTO preserves the unacknowledged suffix and FIN (RFC 6298 section
/// 5.4; RFC 9293 section 3.10.4).
#[test]
fn data_retransmit_bursts_half_ack_close() {
    let mut c = connected(6, false);
    write(&mut c, b"abcdef012345");
    assert!(c.host.command(UserCall::Close));
    c.host.sent();
    ack(&mut c, 106, 6);
    c.host.advance(c.host.tcp.rto());
    let out = c.host.sent();
    let head = out
        .iter()
        .find(|p| !p.payload.is_empty())
        .expect("retransmit suffix");
    assert_eq!(head.seq, 106);
    assert_eq!(text(&head.payload), b"012345"[..head.payload.len()]);
    let mut out = ack(&mut c, 112, 6);
    c.host.advance(c.host.tcp.rto());
    out.extend(c.host.sent());
    assert!(
        out.iter()
            .any(|p| has(p, flags::FIN) && p.seq + p.payload.len() as u32 == 112)
    );
    ack(&mut c, 113, 6);
    assert_eq!(c.host.tcp.state(), State::FinWaitTwo);
}

/// smoltcp `test_send_data_after_syn_ack_retransmit`: a lost SYN-ACK
/// does not prevent established data transmission (RFC 9293 section 3.10.7.4).
#[test]
fn send_data_after_syn_ack_retransmit() {
    let mut h = Host::new(
        Config {
            nagle: false,
            ..plain()
        },
        99,
    );
    assert!(h.command(h.passive_open()));
    assert!(h.arrive(segment(5000, 0, flags::SYN, 65535, &[])));
    h.sent();
    h.advance(h.tcp.rto());
    assert!(
        h.sent()
            .iter()
            .any(|p| has(p, flags::SYN | flags::ACK) && p.seq == 99 && p.ack == 5001)
    );
    assert!(h.arrive(segment(5001, 100, flags::ACK, 65535, &[])));
    assert_eq!(h.tcp.state(), State::Established);
    let mut c = Connected {
        host: h,
        iss: 99,
        peer_next: 5001,
    };
    stream(&write(&mut c, b"abcdef"), 100, b"abcdef");
    ack(&mut c, 106, 65535);
    assert_eq!(c.host.tcp.in_flight(), 0);
}

/// smoltcp `test_established_retransmit_for_dup_ack`: an ACK of no new
/// text does not restart the RTO (RFC 6298 section 5.3).
#[test]
fn established_retransmit_for_dup_ack() {
    let mut c = connected(1000, false);
    write(&mut c, b"abc");
    let rto = c.host.tcp.rto();
    c.host.advance(rto / 2);
    c.host.sent();
    ack(&mut c, 100, 65535);
    c.host.advance(rto - rto / 2);
    retransmits(&c.host.sent(), 100, b"abc");
}

fn retransmit_reset_after_ack(close_wait: bool) {
    let mut c = connected(6, false);
    if close_wait {
        assert!(
            c.host
                .arrive(segment(c.peer_next, 100, flags::FIN | flags::ACK, 6, &[]))
        );
        c.peer_next += 1;
        c.host.sent();
        assert_eq!(c.host.tcp.state(), State::CloseWait);
    } else {
        ack(&mut c, 100, 6);
    }
    let bytes = b"abcdef123456ABCDEF";
    stream(&write(&mut c, bytes), 100, &bytes[..6]);
    c.host.advance(c.host.tcp.rto());
    retransmits(&c.host.sent(), 100, &bytes[..6]);
    stream(&ack(&mut c, 106, 6), 106, &bytes[6..12]);
    let rto = c.host.tcp.rto();
    c.host.advance(rto - 1);
    assert!(data(&c.host.sent()).is_empty());
    c.host.advance(1);
    retransmits(&c.host.sent(), 106, &bytes[6..12]);
    stream(&ack(&mut c, 112, 6), 112, &bytes[12..]);
    ack(&mut c, 118, 6);
    assert_eq!(c.host.tcp.in_flight(), 0);
    assert_eq!(c.host.tcp.unsent(), 0);
}

/// smoltcp `test_established_retransmit_reset_after_ack`: ACK progress
/// releases the next window and restarts RTO (RFC 6298 sections 5.2 and 5.3).
#[test]
fn established_retransmit_reset_after_ack() {
    retransmit_reset_after_ack(false);
}

/// smoltcp `test_close_wait_retransmit_reset_after_ack`: receive EOF
/// leaves the send stream and RTO operational (RFC 9293 section 3.10.2;
/// RFC 6298 section 5.3).
#[test]
fn close_wait_retransmit_reset_after_ack() {
    retransmit_reset_after_ack(true);
}

/// smoltcp `test_established_queue_during_retransmission`: a cumulative
/// ACK after a head retransmission removes the covered queued segments;
/// the next timeout retransmits only the remaining hole (RFC 6298 section 5.4).
#[test]
fn established_queue_during_retransmission() {
    let mut c = connected(6, false);
    stream(
        &write(&mut c, b"abcdef123456ABCDEF"),
        100,
        b"abcdef123456ABCDEF",
    );
    c.host.advance(c.host.tcp.rto());
    let out = c.host.sent();
    assert!(out.iter().any(|p| p.seq == 100 && !p.payload.is_empty()));
    let mut out = ack(&mut c, 112, 65535);
    c.host.advance(c.host.tcp.rto());
    out.extend(c.host.sent());
    assert!(
        out.iter()
            .filter(|p| !p.payload.is_empty())
            .all(|p| p.seq >= 112)
    );
    retransmits(&out, 112, b"ABCDEF");
    ack(&mut c, 118, 65535);
    assert_eq!(c.host.tcp.in_flight(), 0);
}

/// smoltcp `test_fast_retransmit_dup_acks_counter`: duplicate ACKs past
/// a small counter's range must not prevent recovery and subsequent
/// independent loss detection (RFC 5681 section 3.2).
#[test]
fn fast_retransmit_dup_acks_counter() {
    let mut c = connected(1000, false);
    write(&mut c, b"abc");
    let mut out = Vec::new();
    for _ in 0..260 {
        out.extend(ack(&mut c, 100, 65535));
    }
    assert!(
        out.iter()
            .any(|p| p.seq == 100 && text(&p.payload) == b"abc")
    );
    ack(&mut c, 103, 65535);
    stream(&write(&mut c, b"def"), 103, b"def");
    for _ in 0..2 {
        assert!(data(&ack(&mut c, 103, 65535)).is_empty());
    }
    assert!(
        ack(&mut c, 103, 65535)
            .iter()
            .any(|p| p.seq == 103 && text(&p.payload) == b"def")
    );
    ack(&mut c, 106, 65535);
    assert_eq!(c.host.tcp.in_flight(), 0);
}

/// smoltcp `test_fast_retransmit_zero_window`: the third ACK changes
/// the window and is not a duplicate ACK (RFC 5681 section 2); it must
/// not cause fast retransmit or new out-of-window data.
#[test]
fn fast_retransmit_zero_window() {
    let mut c = connected(1000, false);
    write(&mut c, b"abc");
    for _ in 0..2 {
        ack(&mut c, 100, 65535);
    }
    assert!(data(&ack(&mut c, 100, 0)).is_empty());
    assert_eq!(c.host.tcp.snd_wnd(), 0);
    assert_eq!(c.host.tcp.state(), State::Established);
    assert!(data(&write(&mut c, b"def")).is_empty());
}

/// smoltcp `test_psh_transmit`: two writes form one ordered stream;
/// PSH does not consume sequence space or fix packet boundaries
/// (RFC 9293 sections 3.9.1.2 and 3.7).
#[test]
fn psh_transmit() {
    let mut c = connected(6, false);
    let mut out = write(&mut c, b"abcdef");
    out.extend(write(&mut c, b"123456"));
    stream(&out, 100, b"abcdef123456");
    assert!(out.iter().all(|p| p.payload.len() <= 6));
    ack(&mut c, 112, 65535);
    assert_eq!(c.host.tcp.in_flight(), 0);
}

/// smoltcp `test_fill_peer_window`: packetization respects the peer
/// window and MSS while sending queued text (RFC 9293 sections 3.7.1 and 3.8.6).
#[test]
fn fill_peer_window() {
    let mut c = connected(6, false);
    ack(&mut c, 100, 18);
    let out = write(&mut c, b"abcdef123456!@#$%^extra");
    stream(&out, 100, b"abcdef123456!@#$%^");
    assert!(
        out.iter()
            .all(|p| p.payload.len() <= 6 && p.seq - 100 + p.payload.len() as u32 <= 18)
    );
    stream(&ack(&mut c, 118, 18), 118, b"extra");
}

/// smoltcp `test_nagle_works_with_reduced_payload_from_options`: the
/// effective full segment includes option overhead (RFC 9293 sections
/// 3.7.1 and 3.7.4), so Nagle must not hold that segment behind a short write.
#[test]
fn nagle_works_with_reduced_payload_from_options() {
    let mut c = options_connection(64, 1500, true);
    stream(&write(&mut c, b"abcdef"), 100, b"abcdef");
    let out = write(&mut c, &[7; 54]);
    assert!(
        !data(&out).is_empty(),
        "a full effective segment may leave with text in flight"
    );
    for p in &out {
        assert!(p.payload.len() + 12 <= 64);
        assert!(p.options.timestamps.is_some());
    }
    let part = data(&out);
    stream(&out, 106, &[7; 54][..part.len()]);
    let rest = timestamp_ack(&mut c, 106 + part.len() as u32, 65535);
    assert_eq!([part, data(&rest)].concat(), [7; 54]);
}

/// smoltcp `test_final_packet_in_stream_doesnt_wait_for_nagle`: close
/// eventually sends the short tail before FIN (RFC 9293 sections 3.10.4
/// and 3.8.6.2.1); immediate flushing is an implementation choice.
#[test]
fn final_packet_in_stream_doesnt_wait_for_nagle() {
    let mut c = connected(6, true);
    let mut out = write(&mut c, b"abcdef0");
    assert!(c.host.command(UserCall::Close));
    out.extend(c.host.sent());
    let acknowledged = 100 + data(&out).len() as u32;
    out.extend(ack(&mut c, acknowledged, 65535));
    stream(&out, 100, b"abcdef0");
    assert!(
        out.iter()
            .any(|p| has(p, flags::FIN) && p.seq + p.payload.len() as u32 == 107)
    );
    ack(&mut c, 108, 65535);
    assert_eq!(c.host.tcp.state(), State::FinWaitTwo);
}

const PROBE_TEXT: &[u8] = b"abcdef123456!@#$%^";

fn probing(window_update: bool) -> Connected {
    let mut c = connected(6, false);
    if window_update {
        ack(&mut c, 100, 6);
        stream(&write(&mut c, PROBE_TEXT), 100, &PROBE_TEXT[..6]);
        ack(&mut c, 106, 0);
    } else {
        ack(&mut c, 100, 0);
        assert!(data(&write(&mut c, PROBE_TEXT)).is_empty());
    }
    assert_eq!(c.host.tcp.snd_wnd(), 0);
    c
}

fn next_probe(c: &mut Connected, base: u32) -> (u64, Vec<Segment<Buf>>) {
    let start = c.host.now;
    let deadline = c
        .host
        .tcp
        .wake_at()
        .expect("persist must schedule a probe")
        .0;
    assert!(deadline > start);
    c.host.advance(deadline - start);
    let out = c.host.sent();
    assert!(!out.is_empty(), "the persist deadline sends a probe");
    for p in &out {
        assert!(!has(p, flags::RST));
        assert!(has(p, flags::ACK));
        assert_eq!(p.ack, c.peer_next);
        if !p.payload.is_empty() {
            let offset = p.seq.wrapping_sub(100) as usize;
            assert!(offset >= base.wrapping_sub(100) as usize);
            assert!(offset + p.payload.len() <= PROBE_TEXT.len());
            assert_eq!(
                text(&p.payload),
                PROBE_TEXT[offset..offset + p.payload.len()]
            );
        }
    }
    assert_eq!(c.host.tcp.state(), State::Established);
    (deadline, out)
}

/// smoltcp `test_zero_window_probe_enter_on_win_update`: a window
/// update closing the window with queued data starts probing (RFC 9293 section 3.8.6.1).
#[test]
fn zero_window_probe_enter_on_win_update() {
    let mut c = probing(true);
    next_probe(&mut c, 106);
    assert!(c.host.tcp.unsent() + c.host.tcp.in_flight() > 0);
}

/// smoltcp `test_zero_window_probe_enter_on_send`: writing into a zero
/// window starts probing without discarding the stream (RFC 9293 section 3.8.6.1).
#[test]
fn zero_window_probe_enter_on_send() {
    let mut c = probing(false);
    next_probe(&mut c, 100);
    assert!(c.host.tcp.unsent() + c.host.tcp.in_flight() > 0);
}

/// smoltcp `test_zero_window_probe_exit_ack`: an ACK covering probe
/// data and reopening the window resumes at the new left edge
/// (RFC 9293 sections 3.8.6.1 and 3.10.7.4).
#[test]
fn zero_window_probe_exit_ack() {
    let mut c = probing(false);
    let (_, probe) = next_probe(&mut c, 100);
    let next = probe
        .iter()
        .filter(|p| !p.payload.is_empty())
        .map(|p| p.seq + p.payload.len() as u32)
        .max()
        .unwrap_or(100);
    let mut out = ack(&mut c, next, 1000);
    for _ in 0..PROBE_TEXT.len() {
        let end = out
            .iter()
            .filter(|p| !p.payload.is_empty())
            .map(|p| p.seq + p.payload.len() as u32)
            .max()
            .unwrap_or(next);
        let response = ack(&mut c, end, 1000);
        out.extend(response);
        if c.host.tcp.unsent() == 0 && c.host.tcp.in_flight() == 0 {
            break;
        }
    }
    stream(&out, next, &PROBE_TEXT[(next - 100) as usize..]);
    assert_eq!(c.host.tcp.unsent(), 0);
    assert_eq!(c.host.tcp.in_flight(), 0);
}

fn probe_backoff(reply: bool) {
    let mut c = probing(false);
    let mut previous_time = None;
    let mut previous_interval = None;
    for i in 0..4 {
        let (time, _) = next_probe(&mut c, 100);
        // The initial delay is not an interval between successive probes.
        if let Some(before) = previous_time {
            let interval = time - before;
            if let Some(earlier) = previous_interval {
                assert!(
                    interval > earlier,
                    "probe intervals must back off: {earlier} then {interval}"
                );
            }
            previous_interval = Some(interval);
        }
        previous_time = Some(time);
        if reply && i < 2 {
            assert!(data(&ack(&mut c, 100, 0)).is_empty());
            assert_eq!(c.host.tcp.state(), State::Established);
        }
    }
    assert!(!c.host.was_told(|n| matches!(
        n,
        ToUser::Report(Report::Aborted) | ToUser::Report(Report::ClosedNormally)
    )));
}

/// smoltcp `test_zero_window_probe_backoff_nack_reply`: nonadvancing
/// zero-window replies do not prevent increasing probe intervals or
/// close the connection (RFC 9293 section 3.8.6.1).
#[test]
fn zero_window_probe_backoff_nack_reply() {
    probe_backoff(true);
}

/// smoltcp `test_zero_window_probe_backoff_no_reply`: lost replies leave
/// probing active with increasing intervals (RFC 9293 section 3.8.6.1).
#[test]
fn zero_window_probe_backoff_no_reply() {
    probe_backoff(false);
}

/// smoltcp `test_zero_window_probe_shift`: a probe acknowledged while
/// the window stays zero shifts subsequent probing past acknowledged
/// octets (RFC 9293 sections 3.8.6.1 and 3.10.7.4).
#[test]
fn zero_window_probe_shift() {
    let mut c = probing(false);
    let (_, first) = next_probe(&mut c, 100);
    let next = first
        .iter()
        .filter(|p| !p.payload.is_empty())
        .map(|p| p.seq + p.payload.len() as u32)
        .max()
        .unwrap_or(100);
    ack(&mut c, next, 0);
    let (_, second) = next_probe(&mut c, next);
    assert!(second.iter().any(|p| if p.payload.is_empty() {
        p.seq == next.wrapping_sub(1)
    } else {
        p.seq == next
    }));
    assert_eq!(c.host.tcp.snd_wnd(), 0);
    assert_eq!(c.host.tcp.state(), State::Established);
}

/// smoltcp `test_data_retransmit`: delivery is cumulative and an ACK frees
/// the written text (RFC 9293 sections 3.7 and 3.10.7.4).
#[test]
fn send_and_acknowledge() {
    let mut c = connected(1460, false);
    assert_eq!(data(&write(&mut c, b"abcdef")), b"abcdef");
    ack(&mut c, 106, 65535);
    assert_eq!(c.host.tcp.in_flight(), 0);
    assert_eq!(c.host.tcp.unsent(), 0);
}

/// smoltcp `test_maximum_segment_size`: no payload exceeds the MSS offered
/// by the peer (RFC 9293 section 3.7.1); no exact packet count is required.
#[test]
fn peer_mss_bounds_segments() {
    let mut c = connected(1000, false);
    let bytes: Vec<u8> = (0..2400).map(|i| (i % 251) as u8).collect();
    let out = write(&mut c, &bytes);
    assert!(!out.is_empty());
    assert!(out.iter().all(|p| p.payload.len() <= 1000));
    assert_eq!(data(&out), bytes);
}

/// smoltcp `test_maximum_segment_size`: absent an MSS option, IPv4 uses
/// the default send MSS of 536 (RFC 9293 section 3.7.1).
#[test]
fn absent_mss_uses_ipv4_default() {
    let mut c = active(
        Config {
            nagle: false,
            ..plain()
        },
        99,
        5000,
        Options::absent(),
    );
    let out = write(&mut c, &[7; 1000]);
    assert_eq!(data(&out), [7; 1000]);
    assert!(out.iter().all(|p| p.payload.len() <= 536));
}

/// smoltcp `test_data_retransmit`: RFC 6298 sections 5.1 and 5.4 forbid
/// retransmitting before the running RTO expires.
#[test]
fn no_retransmission_before_rto() {
    let mut c = connected(1460, false);
    write(&mut c, b"abcdef");
    c.host.advance(c.host.tcp.rto() - 1);
    assert!(data(&c.host.sent()).is_empty());
    c.host.advance(1);
    let out = c.host.sent();
    retransmits(&out, 100, b"abcdef");
}

/// smoltcp `test_retransmit_exponential_backoff`: timeout retransmits the
/// head and doubles RTO (RFC 6298 sections 5.4 through 5.6).
#[test]
fn retransmission_backs_off() {
    let mut c = connected(1460, false);
    write(&mut c, b"abcdef");
    let rto = c.host.tcp.rto();
    c.host.advance(rto);
    retransmits(&c.host.sent(), 100, b"abcdef");
    assert_eq!(c.host.tcp.rto(), 2 * rto);
    c.host.advance(2 * rto - 1);
    assert!(data(&c.host.sent()).is_empty());
    c.host.advance(1);
    retransmits(&c.host.sent(), 100, b"abcdef");
}

/// smoltcp `test_data_retransmit_bursts_half_ack`: retransmit the first
/// unacknowledged octet, not an acknowledged prefix (RFC 6298 section 5.4).
#[test]
fn retransmit_first_unacknowledged() {
    let mut c = connected(1000, false);
    write(&mut c, b"abcdef012345");
    ack(&mut c, 106, 65535);
    c.host.advance(c.host.tcp.rto());
    let out = c.host.sent();
    retransmits(&out, 106, b"012345");
}

/// smoltcp `test_retransmit_timer_restart_on_partial_ack`: a new ACK
/// restarts the timer for the remaining flight (RFC 6298 section 5.3).
#[test]
fn partial_ack_restarts_retransmission_timer() {
    let mut c = connected(1000, false);
    write(&mut c, b"abcdef012345");
    c.host.advance(600);
    c.host.sent();
    ack(&mut c, 106, 65535);
    c.host.advance(c.host.tcp.rto() - 1);
    assert!(data(&c.host.sent()).is_empty());
    c.host.advance(1);
    let out = c.host.sent();
    retransmits(&out, 106, b"012345");
}

/// smoltcp `test_data_retransmit_ack_more_than_expected`: a cumulative
/// ACK of the whole flight stops the timer (RFC 6298 section 5.2).
#[test]
fn full_ack_stops_retransmission() {
    let mut c = connected(1000, false);
    write(&mut c, &[7; 2000]);
    ack(&mut c, 2100, 65535);
    c.host.advance(10000);
    assert!(data(&c.host.sent()).is_empty());
    assert_eq!(c.host.tcp.in_flight(), 0);
}

/// smoltcp `test_nagle`: while data is unacknowledged, hold another short
/// write; release it on ACK (RFC 9293 section 3.7.4 and RFC 896).
#[test]
fn nagle_holds_short_write_until_ack() {
    let mut c = connected(1000, true);
    assert_eq!(data(&write(&mut c, b"abc")), b"abc");
    assert!(data(&write(&mut c, b"def")).is_empty());
    assert_eq!(data(&ack(&mut c, 103, 65535)), b"def");
}

/// smoltcp `test_nagle`: full segments may leave with data in flight
/// (RFC 9293 section 3.7.4). Use a whole MSS, without pinning packet count.
#[test]
fn nagle_allows_full_segment() {
    let mut c = connected(1000, true);
    write(&mut c, b"abc");
    assert_eq!(data(&write(&mut c, &[9; 1000])), [9; 1000]);
}

/// smoltcp `test_buffer_wraparound_tx` disables Nagle; RFC 9293 section
/// 3.7.4 requires an application option to disable it.
#[test]
fn nagle_can_be_disabled() {
    let mut c = connected(1000, false);
    assert_eq!(data(&write(&mut c, b"abc")), b"abc");
    assert_eq!(data(&write(&mut c, b"def")), b"def");
}

/// smoltcp `test_congestion_window_limits_data_in_flight`: the initial
/// flight fits cwnd and rwnd; slow-start growth is at most one SMSS per
/// new ACK (RFC 5681 sections 2 and 3.1).
#[test]
fn slow_start_bounds_flight_and_growth() {
    let mut c = connected(1000, false);
    let before = c.host.tcp.congestion_window();
    assert!(before <= 4 * 1000);
    let out = write(&mut c, &[7; 12000]);
    assert!(data(&out).len() as u64 <= before);
    assert!(c.host.tcp.unsent() > 0);
    ack(&mut c, 1100, 65535);
    assert!(c.host.tcp.congestion_window() <= before + 1000);
    assert!(c.host.tcp.in_flight() <= c.host.tcp.congestion_window());
}

/// smoltcp `test_data_retransmit`: on RTO cwnd is at most one SMSS
/// (RFC 5681 section 3.1).
#[test]
fn timeout_reduces_congestion_window() {
    let mut c = connected(1000, false);
    write(&mut c, &[7; 4000]);
    c.host.advance(c.host.tcp.rto());
    assert!(!data(&c.host.sent()).is_empty());
    assert!(c.host.tcp.congestion_window() <= 1000);
}

/// After fast recovery reaches congestion avoidance, one window of text
/// acknowledged in 100-octet pieces (ACK division): the window before and
/// after.
fn divided_acks(byte_counting: bool) -> (u64, u64) {
    let mut c = active(
        Config {
            nagle: false,
            byte_counting,
            ..plain()
        },
        99,
        5000,
        Options {
            mss: Some(1000),
            ..Options::absent()
        },
    );
    write(&mut c, &[7; 4000]);
    for _ in 0..3 {
        ack(&mut c, 100, 65535);
    }
    ack(&mut c, 4100, 65535);
    let window = c.host.tcp.congestion_window();
    write(&mut c, &vec![7; window as usize]);
    for next in (4200..=4100 + window as u32).step_by(100) {
        ack(&mut c, next, 65535);
    }
    (window, c.host.tcp.congestion_window())
}

/// smoltcp `test_congestion_window_limits_data_in_flight`: with byte
/// counting (RFC 5681 section 3.1's RECOMMENDED way, and section 5 against
/// ACK division) one window of acknowledged text grows cwnd by at most one
/// SMSS, however the peer divides its ACKs.
#[test]
fn byte_counting_bounds_growth_per_window() {
    let (window, after) = divided_acks(true);
    assert!(
        after <= window + 1000,
        "cwnd grew from {window} to {after} within one window of divided ACKs"
    );
}

/// smoltcp `test_congestion_window_limits_data_in_flight`: RFC 5681
/// section 3.1 equation (3) bounds each ACK's congestion-avoidance growth;
/// a quotient of zero may be rounded up to one byte.
#[test]
fn equation_three_bounds_growth_per_ack() {
    let mut c = active(
        Config {
            nagle: false,
            byte_counting: false,
            ..plain()
        },
        99,
        5000,
        Options {
            mss: Some(1000),
            ..Options::absent()
        },
    );
    write(&mut c, &[7; 4000]);
    for _ in 0..3 {
        ack(&mut c, 100, 65535);
    }
    ack(&mut c, 4100, 65535);
    let window = c.host.tcp.congestion_window();
    write(&mut c, &vec![7; window as usize]);
    for next in (4200..=4100 + window as u32).step_by(100) {
        let before = c.host.tcp.congestion_window();
        ack(&mut c, next, 65535);
        let after = c.host.tcp.congestion_window();
        assert!(
            after <= before + (1000 * 1000u64).div_ceil(before).max(1),
            "cwnd grew from {before} to {after} on ACK {next}"
        );
    }
}

/// smoltcp `test_fast_retransmit_after_triple_duplicate_ack` and
/// `test_congestion_window_doesnt_limit_fast_retransmit`: the third
/// duplicate ACK retransmits the head before RTO (RFC 5681 section 3.2).
#[test]
fn three_duplicate_acks_retransmit_head() {
    let mut c = connected(1000, false);
    write(&mut c, &[7; 4000]);
    for _ in 0..2 {
        assert!(data(&ack(&mut c, 100, 65535)).is_empty());
    }
    let out = ack(&mut c, 100, 65535);
    assert!(out.iter().any(|p| p.seq == 100 && !p.payload.is_empty()));
    let inflated = c.host.tcp.congestion_window();
    ack(&mut c, 100, 65535);
    assert!(c.host.tcp.congestion_window() <= inflated + 1000);
    ack(&mut c, 4100, 65535);
    assert!(c.host.tcp.congestion_window() <= 2000);
}

/// smoltcp `test_fast_retransmit_duplicate_detection_with_data`: a packet
/// carrying text is not a duplicate ACK (RFC 5681 section 2).
#[test]
fn data_ack_does_not_trigger_fast_retransmit() {
    let mut c = connected(1000, false);
    write(&mut c, b"lost");
    for _ in 0..2 {
        ack(&mut c, 100, 65535);
    }
    assert!(
        c.host
            .arrive(segment(c.peer_next, 100, flags::ACK, 65535, b"peer"))
    );
    assert!(data(&c.host.sent()).is_empty());
    assert_eq!(c.host.read(), b"peer");
}

/// smoltcp `test_fast_retransmit_duplicate_detection_with_window_update`:
/// a changed advertised window is not a duplicate ACK (RFC 5681 section 2).
#[test]
fn window_update_does_not_trigger_fast_retransmit() {
    let mut c = connected(1000, false);
    write(&mut c, b"lost");
    for _ in 0..2 {
        ack(&mut c, 100, 65535);
    }
    assert!(data(&ack(&mut c, 100, 60000)).is_empty());
    assert_eq!(c.host.tcp.snd_wnd(), 60000);
}

/// smoltcp `test_fast_retransmit_duplicate_detection`: advancing the ACK
/// resets duplicate counting (RFC 5681 section 3.2).
#[test]
fn advancing_ack_resets_duplicate_count() {
    let mut c = connected(1000, false);
    write(&mut c, b"abcdef");
    for _ in 0..2 {
        ack(&mut c, 100, 65535);
    }
    ack(&mut c, 103, 65535);
    for _ in 0..2 {
        assert!(data(&ack(&mut c, 103, 65535)).is_empty());
    }
    assert_eq!(data(&ack(&mut c, 103, 65535)), b"def");
}

/// smoltcp `test_fast_retransmit_after_triple_duplicate_ack`: RFC 5681
/// section 3.2 step 6 deflates cwnd to ssthresh on the first new ACK,
/// including a partial ACK. A subsequent new ACK uses congestion avoidance.
#[test]
fn reno_partial_ack_deflates_and_ends_fast_recovery() {
    let mut c = connected(1000, false);
    write(&mut c, &[7; 4000]);
    for _ in 0..3 {
        ack(&mut c, 100, 65535);
    }
    let threshold = c.host.tcp.congestion_window() - 3 * 1000;
    ack(&mut c, 1100, 65535);
    assert_eq!(c.host.tcp.congestion_window(), threshold);
    ack(&mut c, 2100, 65535);
    let after = c.host.tcp.congestion_window();
    assert!(after >= threshold);
    assert!(after <= threshold + (1000 * 1000u64).div_ceil(threshold).max(1));
}

/// smoltcp `test_zero_window_probe_exit`: the peer's window limits new
/// data; a valid window update releases pending text (RFC 9293 sections
/// 3.8.6 and 3.10.7.4).
#[test]
fn peer_window_bounds_new_data_and_update_releases_it() {
    let mut c = connected(1000, false);
    ack(&mut c, 100, 1000);
    let mut out = write(&mut c, &[7; 2000]);
    assert!(
        out.iter()
            .all(|p| p.seq.wrapping_sub(100) as usize + p.payload.len() <= 1000)
    );
    assert_eq!(c.host.tcp.unsent(), 1000);
    out.extend(ack(&mut c, 1100, 2000));
    assert_eq!(data(&out), [7; 2000]);
}

/// smoltcp `test_window_update_with_delay_ack`: an older SEG.SEQ must
/// not overwrite a newer window update (RFC 9293 section 3.10.7.4 step 5).
#[test]
fn stale_window_update_is_ignored() {
    let mut c = connected(1000, false);
    assert!(
        c.host
            .arrive(segment(c.peer_next + 1, 100, flags::ACK, 2000, &[]))
    );
    c.host.sent();
    assert_eq!(c.host.tcp.snd_wnd(), 2000);
    ack(&mut c, 100, 1000);
    assert_eq!(c.host.tcp.snd_wnd(), 2000);
}

/// smoltcp `test_buffer_wraparound_tx`: ACKed send-buffer space is reusable
/// without changing byte order (RFC 9293 sections 3.7 and 3.10.2).
#[test]
fn send_buffer_space_is_reusable() {
    let mut c = active(
        with_send(
            Config {
                nagle: false,
                ..plain()
            },
            1000,
        ),
        99,
        5000,
        Options {
            mss: Some(1000),
            ..Options::absent()
        },
    );
    for i in 0..20 {
        let bytes: Vec<u8> = (0..1000).map(|j| ((i + j) % 251) as u8).collect();
        assert_eq!(data(&write(&mut c, &bytes)), bytes);
        ack(&mut c, 100 + (i + 1) * 1000, 65535);
        assert_eq!(c.host.tcp.in_flight(), 0);
    }
    assert!(
        !c.host
            .was_told(|n| matches!(n, ToUser::Refused(CallError::InsufficientResources)))
    );
}

/// smoltcp `test_zero_window_ack` and `test_zero_window_ack_on_window_growth`:
/// actual probes and their ACKs must keep the connection open past R2
/// (RFC 9293 section 3.8.6.1). Probes can carry any prefix of pending text
/// or use a bare ACK at the previous sequence number.
#[test]
fn zero_window_probes_survive_retry_horizon_then_deliver() {
    let mut a = Host::new(plain(), 99);
    let mut b = Host::new(with_receive(plain(), 1000), 5000);
    // B's application reads nothing: its 1000-octet buffer fills and its
    // window closes.
    b.hold(true);
    assert!(b.command(b.passive_open()));
    assert!(a.command(a.active_open()));
    for p in a.sent() {
        assert!(b.arrive(p));
    }
    for p in b.sent() {
        assert!(a.arrive(p));
    }
    for p in a.sent() {
        assert!(b.arrive(p));
    }
    assert_eq!(a.tcp.state(), State::Established);
    assert_eq!(b.tcp.state(), State::Established);
    let bytes: Vec<u8> = (0..3000).map(|i| (i % 251) as u8).collect();
    assert!(a.command(UserCall::Send {
        data: octets(&bytes),
        urgent: false,
        push: true,
    }));
    for _ in 0..10 {
        for p in a.sent() {
            assert!(b.arrive(p));
        }
        for p in b.sent() {
            assert!(a.arrive(p));
        }
    }
    assert_eq!(a.tcp.snd_wnd(), 0, "the filled buffer closes the window");
    assert_eq!(a.tcp.in_flight(), 0);
    let seq = 99u32 + 1 + 1000;
    a.told();
    b.told();
    let mut probes = 0;
    let mut answers = 0;
    for _ in 0..600 {
        a.advance(1000);
        b.advance(1000);
        for p in a.sent() {
            assert!(!has(&p, flags::RST));
            assert!(has(&p, flags::ACK));
            if p.payload.is_empty() {
                assert_eq!(p.seq, seq.wrapping_sub(1));
            } else {
                assert_eq!(p.seq, seq);
                assert!(bytes[1000..].starts_with(&text(&p.payload)));
            }
            probes += 1;
            assert!(b.arrive(p));
        }
        for p in b.sent() {
            if has(&p, flags::ACK) && p.ack == seq && p.window == 0 {
                answers += 1;
            }
            assert!(a.arrive(p));
        }
    }
    assert!(
        probes >= 2,
        "successive probes while the window stays zero (RFC 9293 3.8.6.1)"
    );
    assert!(answers >= 2, "the closed receiver answers each probe");
    assert!(b.read().is_empty());
    assert_eq!(a.tcp.state(), State::Established);
    assert_eq!(b.tcp.state(), State::Established);
    b.hold(false);
    for _ in 0..2000 {
        a.advance(100);
        b.advance(100);
        for p in b.sent() {
            assert!(a.arrive(p));
        }
        for p in a.sent() {
            assert!(b.arrive(p));
        }
        if b.read().len() == bytes.len() && a.tcp.in_flight() == 0 {
            break;
        }
    }
    assert_eq!(b.read(), bytes);
    assert_eq!(a.tcp.in_flight(), 0);
}

/// smoltcp `test_data_retransmit`, with peer SACK: selective ACKs must not
/// release the retransmission buffer before a cumulative ACK, and RTO must
/// retransmit the left edge even if SACKed (RFC 2018 section 5).
#[test]
fn sack_does_not_release_data_and_rto_retransmits_left_edge() {
    let mut c = active(
        Config {
            sack_enabled: true,
            nagle: false,
            ..plain()
        },
        99,
        5000,
        Options {
            sack_permitted: true,
            ..Options::absent()
        },
    );
    write(&mut c, b"abcde");
    let mut p = segment(c.peer_next, 100, flags::ACK, 65535, &[]);
    p.options.sack_len = 1;
    p.options.sack[0] = SackBlock {
        left: 100,
        right: 105,
    };
    assert!(c.host.arrive(p));
    c.host.sent();
    assert_eq!(c.host.tcp.in_flight(), 5);
    c.host.advance(c.host.tcp.rto());
    let out = c.host.sent();
    retransmits(&out, 100, b"abcde");
    ack(&mut c, 105, 65535);
    assert_eq!(c.host.tcp.in_flight(), 0);
}

/// smoltcp `test_fast_retransmit_after_triple_duplicate_ack`, extended to
/// SACK limited transmit: even Reno MUST NOT send new data on the first
/// two duplicate ACKs without new SACK information (RFC 5681 section 3.2
/// step 1). Adjacent blocks and their union cover the same octets.
#[test]
fn equivalent_sack_coverage_does_not_allow_limited_transmit() {
    let mut c = active(
        Config {
            sack_enabled: true,
            nagle: false,
            ..plain()
        },
        99,
        5000,
        Options {
            mss: Some(1000),
            sack_permitted: true,
            ..Options::absent()
        },
    );
    write(&mut c, &[7; 8000]);
    let mut p = segment(c.peer_next, 100, flags::ACK, 65535, &[]);
    p.options.sack_len = 2;
    p.options.sack[0] = SackBlock {
        left: 1100,
        right: 2100,
    };
    p.options.sack[1] = SackBlock {
        left: 2100,
        right: 3100,
    };
    assert!(c.host.arrive(p.clone()));
    c.host.sent();
    let before = c.host.tcp.unsent();
    p.options.sack_len = 1;
    p.options.sack[0] = SackBlock {
        left: 1100,
        right: 3100,
    };
    assert!(c.host.arrive(p));
    assert!(data(&c.host.sent()).is_empty());
    assert_eq!(c.host.tcp.unsent(), before);
}

/// A connection that offered SACK, with text queued behind a full flight.
fn sack_flight() -> Connected {
    let mut c = active(
        Config {
            sack_enabled: true,
            nagle: false,
            ..plain()
        },
        99,
        5000,
        Options {
            mss: Some(1000),
            sack_permitted: true,
            ..Options::absent()
        },
    );
    write(&mut c, &[7; 8000]);
    assert!(c.host.tcp.unsent() > 0, "text waits behind cwnd");
    c
}

/// A connection with SACK on here, to a peer whose SYN carried no
/// SACK-permitted, with text queued behind a full flight.
fn plain_peer_flight() -> Connected {
    let mut c = active(
        Config {
            sack_enabled: true,
            nagle: false,
            ..plain()
        },
        99,
        5000,
        Options {
            mss: Some(1000),
            ..Options::absent()
        },
    );
    write(&mut c, &[7; 8000]);
    assert!(c.host.tcp.unsent() > 0, "text waits behind cwnd");
    c
}

/// Supervisor R1: the MUST NOT of RFC 5681 section 3.2 step 1 binds a
/// sender using SACK. Against a peer that did not send SACK-permitted, a
/// blockless duplicate ACK sends one new segment (step 1's SHOULD).
#[test]
fn plain_peer_duplicate_ack_sends_one_new_segment() {
    let mut c = plain_peer_flight();
    let before = c.host.tcp.unsent();
    let out = data(&ack(&mut c, 100, 65535));
    assert_eq!(out.len(), 1000, "one full segment of new data");
    assert_eq!(c.host.tcp.unsent(), before - 1000);
}

/// RFC 2018 section 4 lets a peer that did not send SACK-permitted still
/// report blocks (our SYN offered it). Once it does, its duplicate ACKs
/// with no new SACK information send no new data (RFC 5681 section 3.2).
#[test]
fn plain_peer_old_block_sends_nothing() {
    let mut c = plain_peer_flight();
    let mut p = segment(c.peer_next, 100, flags::ACK, 65535, &[]);
    p.options.sack_len = 1;
    p.options.sack[0] = SackBlock {
        left: 1100,
        right: 2100,
    };
    assert!(c.host.arrive(p.clone()));
    c.host.sent();
    let before = c.host.tcp.unsent();
    assert!(c.host.arrive(p));
    assert!(data(&c.host.sent()).is_empty());
    assert_eq!(c.host.tcp.unsent(), before);
}

/// Supervisor R4: once a peer without SACK-permitted has reported a block,
/// it uses SACK, so its later duplicate ACK with no block carries no new
/// SACK information and sends no new data (RFC 5681 section 3.2 step 1).
#[test]
fn plain_peer_that_reported_a_block_sends_nothing_on_a_blockless_duplicate_ack() {
    let mut c = plain_peer_flight();
    let mut p = segment(c.peer_next, 100, flags::ACK, 65535, &[]);
    p.options.sack_len = 1;
    p.options.sack[0] = SackBlock {
        left: 1100,
        right: 2100,
    };
    assert!(c.host.arrive(p));
    assert!(!data(&c.host.sent()).is_empty(), "new SACK information");
    let before = c.host.tcp.unsent();
    assert!(data(&ack(&mut c, 100, 65535)).is_empty());
    assert_eq!(c.host.tcp.unsent(), before);
}

/// Supervisor R4, the other form: a peer without SACK-permitted whose
/// duplicate ACK carries a SACK option with only a block below SND.UNA
/// uses SACK and reports nothing new, so no new data goes out.
#[test]
fn plain_peer_block_below_snd_una_sends_nothing() {
    let mut c = plain_peer_flight();
    let before = c.host.tcp.unsent();
    let mut p = segment(c.peer_next, 100, flags::ACK, 65535, &[]);
    p.options.sack_len = 1;
    p.options.sack[0] = SackBlock {
        left: 40,
        right: 90,
    };
    assert!(c.host.arrive(p));
    assert!(data(&c.host.sent()).is_empty());
    assert_eq!(c.host.tcp.unsent(), before);
}

/// A sender using SACK (it offered SACK-permitted,
/// so the peer may report blocks) MUST NOT send new data on a duplicate ACK
/// that carries no new SACK information (RFC 5681 section 3.2 step 1),
/// also when nothing has been reported yet and the ACK carries no block.
#[test]
fn sack_sender_sends_nothing_on_a_blockless_duplicate_ack() {
    let mut c = sack_flight();
    let before = c.host.tcp.unsent();
    for _ in 0..2 {
        assert!(data(&ack(&mut c, 100, 65535)).is_empty());
        assert_eq!(c.host.tcp.unsent(), before);
    }
}

/// The other side of the same rule: a duplicate ACK whose block is new
/// SACK information lets limited transmit send one segment of new data
/// (RFC 5681 section 3.2 step 1, RFC 3042).
#[test]
fn sack_sender_sends_new_data_on_fresh_sack_information() {
    let mut c = sack_flight();
    let before = c.host.tcp.unsent();
    let mut p = segment(c.peer_next, 100, flags::ACK, 65535, &[]);
    p.options.sack_len = 1;
    p.options.sack[0] = SackBlock {
        left: 1100,
        right: 2100,
    };
    assert!(c.host.arrive(p));
    let out = data(&c.host.sent());
    assert!(!out.is_empty(), "limited transmit sends new data");
    assert!(c.host.tcp.unsent() < before);
}

/// A duplicate ACK of `c`'s flight from 100 that carries one SACK block.
fn sack_ack(c: &mut Connected, left: u32, right: u32) -> Vec<Segment<Buf>> {
    let mut p = segment(c.peer_next, 100, flags::ACK, 65535, &[]);
    p.options.sack_len = 1;
    p.options.sack[0] = SackBlock { left, right };
    assert!(c.host.arrive(p));
    c.host.sent()
}

/// RFC 5681 section 3.2 step 1 (`TcpProtoSpec.CwndBoundOk`): a sender
/// using SACK sends new data only while the latest duplicate ACK carries
/// new SACK information. The first duplicate ACK here does, with nothing
/// to send; the second repeats its block, so text written after it waits
/// for cwnd.
#[test]
fn limited_transmit_ends_with_the_ack_that_allowed_it() {
    let mut c = active(
        Config {
            sack_enabled: true,
            nagle: false,
            ..plain()
        },
        99,
        5000,
        Options {
            mss: Some(1000),
            sack_permitted: true,
            ..Options::absent()
        },
    );
    write(&mut c, &[7; 4000]);
    assert_eq!(c.host.tcp.unsent(), 0);
    assert!(data(&sack_ack(&mut c, 1100, 2100)).is_empty());
    assert!(data(&sack_ack(&mut c, 1100, 2100)).is_empty());
    assert!(data(&write(&mut c, &[8; 1000])).is_empty());
    assert_eq!(c.host.tcp.unsent(), 1000);
}

/// RFC 5681 section 3.2 step 1 (`TcpProtoSpec.newSackInfo`): a peer that
/// sends SACK blocks uses SACK whatever this side offered, so a duplicate
/// ACK that repeats a block it sent before carries no new information and
/// sends no new data, also with SACK off here.
#[test]
fn a_repeated_block_sends_nothing_with_sack_off_here() {
    let mut c = connected(1000, false);
    write(&mut c, &[7; 8000]);
    let _ = sack_ack(&mut c, 1100, 2100);
    let before = c.host.tcp.unsent();
    assert!(data(&sack_ack(&mut c, 1100, 2100)).is_empty());
    assert_eq!(c.host.tcp.unsent(), before);
}
