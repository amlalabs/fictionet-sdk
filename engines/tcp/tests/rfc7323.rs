//! RFC 7323 scenarios. smoltcp_control::syn_received_no_window_scaling,
//! syn_received_window_scaling, syn_sent_syn_ack_no_window_scaling,
//! syn_sent_syn_ack_window_scaling, listen_syn_win_scale_buffers and
//! syn_sent_win_scale_buffers cover bilateral scaling and unscaled SYN
//! windows. Its four tsval_disabled tests cover bilateral timestamps;
//! tsval_established_connection checks timestamp echo and the section 3.2
//! SHOULD to drop a non-RST without TSopt: the engine follows that SHOULD.
//! Missing timestamps in payload segments are exercised here as well.
//! smoltcp_control::tsval_established_connection covers timestamps on data;
//! the control segments and their retransmissions are exercised here.

mod support;

use fictionet_engine_tcp::{
    Config, Options, Report, Segment, State, Timestamps, ToUser, UserCall, flags,
};
use support::*;

fn stamped(seq: u32, ack: u32, bits: u8, value: u32, bytes: &[u8]) -> Segment<Buf> {
    let mut p = segment(seq, ack, bits, 65535, bytes);
    p.options.timestamps = Some(Timestamps { value, echo: 0 });
    p
}

fn timestamps(delay: Option<u64>) -> Connected {
    active(
        Config {
            timestamps_enabled: true,
            ack_delay: delay,
            nagle: false,
            ..plain()
        },
        1000,
        5000,
        Options {
            timestamps: Some(Timestamps {
                value: 100,
                echo: 0,
            }),
            ..Options::absent()
        },
    )
}

/// RFC 7323 section 2.3: "If a Window Scale option is received with
/// a shift.cnt value exceeding 14, the TCP SHOULD log the error but MUST
/// use 14 instead of the specified value." Section 2.2: "The window field
/// in a segment where the SYN bit is set ... MUST NOT be scaled."
#[test]
fn received_scale_above_fourteen_is_clamped() {
    for shift in [15, 255] {
        for passive_open in [false, true] {
            let mut h = Host::new(
                Config {
                    scale_enabled: true,
                    ..plain()
                },
                1000,
            );
            if passive_open {
                assert!(h.command(h.passive_open()));
            } else {
                assert!(h.command(h.active_open()));
                h.sent();
            }
            let mut syn = segment(
                5000,
                if passive_open { 0 } else { 1001 },
                if passive_open {
                    flags::SYN
                } else {
                    flags::SYN | flags::ACK
                },
                42,
                &[],
            );
            syn.options.window_scale = Some(shift);
            assert!(h.arrive(syn));
            assert_eq!(h.tcp.snd_wnd(), 42);
            h.sent();
            assert!(h.arrive(segment(5001, 1001, flags::ACK, 42, &[])));
            assert_eq!(h.tcp.state(), State::Established);
            assert_eq!(h.tcp.snd_wnd(), 42 << 14);
        }
    }
}

/// RFC 7323 sections 2.2 and 2.3: "both sides MUST send Window Scale
/// options in their <SYN> segments to enable window scaling in either direction."
/// A peer's unsolicited scale cannot enable a locally disabled option.
#[test]
fn unsolicited_scale_does_not_enable_scaling() {
    let mut c = active(
        plain(),
        1000,
        5000,
        Options {
            window_scale: Some(7),
            ..Options::absent()
        },
    );
    assert!(
        c.host
            .arrive(segment(c.peer_next, 1001, flags::ACK, 42, &[]))
    );
    assert_eq!(c.host.tcp.snd_wnd(), 42);
    assert_eq!(c.host.tcp.state(), State::Established);
}

/// RFC 7323 section 2.3: "The window field (SEG.WND) of every outgoing
/// segment, with the exception of <SYN> segments, MUST be right-shifted by
/// Rcv.Wind.Shift bits: SEG.WND = RCV.WND >> Rcv.Wind.Shift".
#[test]
fn advertised_window_truncates_after_scaling() {
    let mut h = Host::new(
        with_receive(
            Config {
                scale_enabled: true,
                offered_scale: 3,
                ..plain()
            },
            65,
        ),
        1000,
    );
    assert!(h.command(h.active_open()));
    let syns = h.sent();
    let syn = syns.iter().find(|p| has(p, flags::SYN)).expect("SYN");
    let shift = syn.options.window_scale.expect("offered scaling");
    let mut synack = segment(5000, 1001, flags::SYN | flags::ACK, 42, &[]);
    synack.options.window_scale = Some(1);
    assert!(h.arrive(synack));
    let out = h.sent();
    acknowledges(&out, 1001, 5001);
    h.hold(true);
    h.sent();
    for (seq, bytes) in [(5001, &b"a"[..]), (5002, &b"bc"[..])] {
        assert!(h.arrive(segment(seq, 1001, flags::ACK, 42, bytes)));
        let wnd = h.tcp.rcv_wnd();
        let out = h.sent();
        acknowledges(&out, 1001, seq + bytes.len() as u32);
        for p in out.iter().filter(|p| has(p, flags::ACK)) {
            assert_eq!(u64::from(p.window), wnd >> shift);
            assert!((u64::from(p.window) << shift) <= wnd);
        }
    }
    h.hold(false);
    assert_eq!(h.read(), b"abc");
}

/// RFC 7323 section 3.2: after successful negotiation "the TSopt MUST
/// be sent in every non-<RST> segment for the duration of the connection".
#[test]
fn timestamps_remain_on_ack_fin_and_fin_retransmission() {
    let mut c = timestamps(None);
    let mut out = Vec::new();
    assert!(
        c.host
            .arrive(stamped(c.peer_next, 1001, flags::ACK, 101, b"a"))
    );
    let ack = c.host.sent();
    acknowledges(&ack, 1001, c.peer_next + 1);
    out.extend(ack);
    assert!(c.host.command(UserCall::Close));
    let fin = c.host.sent();
    assert!(fin.iter().any(|p| has(p, flags::FIN)));
    out.extend(fin);
    c.host.advance(c.host.tcp.rto());
    let resent = c.host.sent();
    assert!(resent.iter().any(|p| has(p, flags::FIN) && p.seq == 1001));
    out.extend(resent);
    for p in out.iter().filter(|p| !has(p, flags::RST)) {
        assert!(
            p.options.timestamps.is_some(),
            "missing TSopt on flags={}",
            p.flags
        );
    }
    assert_eq!(c.host.tcp.state(), State::FinWaitOne);
    assert_eq!(c.host.read(), b"a");
}

/// RFC 7323 section 3.2: "If a non-<RST> segment is received without
/// a TSopt, a TCP SHOULD silently drop the segment." This engine follows
/// the SHOULD; an ignored segment cannot inject text or terminate the stream.
#[test]
fn missing_timestamp_text_and_fin_are_silently_dropped() {
    let mut c = timestamps(None);
    assert!(c.host.arrive(segment(
        c.peer_next,
        1001,
        flags::ACK | flags::FIN,
        65535,
        b"injected"
    )));
    assert!(c.host.read().is_empty());
    assert!(c.host.sent().is_empty());
    assert_eq!(c.host.tcp.state(), State::Established);
    assert!(!c.host.was_told(|n| matches!(
        n,
        ToUser::Report(Report::ConnectionClosing) | ToUser::Report(Report::Aborted)
    )));
    assert!(
        c.host
            .arrive(stamped(c.peer_next, 1001, flags::ACK, 101, b"valid"))
    );
    assert_eq!(c.host.read(), b"valid");
}

/// RFC 7323 section 4.3: "If: SEG.TSval >= TS.Recent and
/// SEG.SEQ <= Last.ACK.sent then SEG.TSval is copied to TS.Recent;
/// otherwise, it is ignored." "When a TSopt is sent, its TSecr field
/// is set to the current TS.Recent value."
#[test]
fn out_of_order_timestamp_does_not_replace_recent() {
    let mut c = timestamps(None);
    assert!(
        c.host
            .arrive(stamped(c.peer_next + 3, 1001, flags::ACK, 300, b"def"))
    );
    let out = c.host.sent();
    acknowledges(&out, 1001, c.peer_next);
    for p in out {
        assert_eq!(p.options.timestamps.expect("TSopt").echo, 100);
    }
    assert!(c.host.read().is_empty());
    assert!(
        c.host
            .arrive(stamped(c.peer_next, 1001, flags::ACK, 200, b"abc"))
    );
    assert_eq!(c.host.read(), b"abcdef");
    let out = c.host.sent();
    acknowledges(&out, 1001, c.peer_next + 6);
    for p in out {
        assert_eq!(p.options.timestamps.expect("TSopt").echo, 200);
    }
}

/// RFC 7323 section 4.3: "when delayed ACKs are in use, the receiver
/// SHOULD reply with the timestamp from the earliest unacknowledged segment."
/// Check the echo against the actual last ACK sent, allowing immediate ACKs.
#[test]
fn delayed_ack_echoes_earliest_unacknowledged_timestamp() {
    let mut c = timestamps(Some(100));
    let mut last_ack = c.peer_next;
    let mut recent = 100;
    for (offset, ts) in [(0, 200), (1, 300), (2, 400)] {
        if c.peer_next + offset <= last_ack {
            recent = ts;
        }
        assert!(
            c.host
                .arrive(stamped(c.peer_next + offset, 1001, flags::ACK, ts, b"x"))
        );
        for p in c.host.sent() {
            assert_eq!(p.options.timestamps.expect("TSopt").echo, recent);
            last_ack = p.ack;
        }
    }
    c.host.advance(499);
    for p in c.host.sent() {
        assert_eq!(p.options.timestamps.expect("TSopt").echo, recent);
        last_ack = p.ack;
    }
    assert_eq!(last_ack, c.peer_next + 3);
    assert_eq!(c.host.read(), b"xxx");
}

/// RFC 7323 section 5.3, R1: when "SEG.TSval < TS.Recent" and RST is
/// not set, "Send an acknowledgment in reply ... and drop the segment."
#[test]
fn paws_drops_old_text_and_acknowledges_without_delivery() {
    let mut c = timestamps(None);
    assert!(
        c.host
            .arrive(stamped(c.peer_next, 1001, flags::ACK, 99, b"old"))
    );
    assert!(c.host.read().is_empty());
    let out = c.host.sent();
    acknowledges(&out, 1001, c.peer_next);
    assert!(
        out.iter()
            .all(|p| p.options.timestamps.is_some_and(|ts| ts.echo == 100))
    );
    assert_eq!(c.host.tcp.state(), State::Established);
    assert!(
        c.host
            .arrive(stamped(c.peer_next, 1001, flags::ACK, 101, b"new"))
    );
    assert_eq!(c.host.read(), b"new");
}

/// RFC 7323 section 5.2: "When an <RST> segment is received, it MUST
/// NOT be subjected to the PAWS check by verifying an acceptable value
/// in the TSval field". Section 5.3 R1 explicitly excludes RST.
#[test]
fn paws_does_not_reject_reset_with_old_timestamp() {
    let mut c = timestamps(None);
    assert!(c.host.arrive(stamped(c.peer_next, 0, flags::RST, 99, &[])));
    assert_eq!(c.host.tcp.state(), State::Closed);
    assert!(
        c.host
            .was_told(|n| matches!(n, ToUser::Report(Report::Aborted)))
    );
    assert!(c.host.sent().is_empty());
}
