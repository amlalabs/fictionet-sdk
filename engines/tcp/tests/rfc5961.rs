//! RFC 5961 scenarios. smoltcp_control::established_rst,
//! established_rst_no_ack, established_rst_bad_seq and
//! bad_seq_rst_dropped_silently already cover exact and outside-window
//! RST in ESTABLISHED. smoltcp_control::rx_close_fin_with_hole covers an
//! in-window nonexact RST in ESTABLISHED. bad_seq_syn_with_data_rate_limited
//! covers an outside-window SYN and exhausting one quota. The closing state,
//! remaining SYN positions, ACK bounds and replenishment are exercised here.

mod support;

use fictionet_engine_tcp::{Config, Options, Report, State, ToUser, UserCall, flags};
use support::*;

fn fin_wait_two() -> Connected {
    let mut c = active(
        with_receive(Config { ..plain() }, 64),
        1000,
        5000,
        Options::absent(),
    );
    assert!(c.host.command(UserCall::Close));
    c.host.sent();
    assert!(
        c.host
            .arrive(segment(c.peer_next, 1002, flags::ACK, 65535, &[]))
    );
    c.host.sent();
    assert_eq!(c.host.tcp.state(), State::FinWaitTwo);
    c.host.told();
    c
}

/// RFC 5961 section 3.2: "If the RST bit is set and the sequence
/// number exactly matches the next expected sequence number (RCV.NXT),
/// then TCP MUST reset the connection."
#[test]
fn exact_reset_in_fin_wait_two() {
    let mut c = fin_wait_two();
    assert!(
        c.host
            .arrive(segment(c.peer_next, 0, flags::RST, 65535, &[]))
    );
    assert_eq!(c.host.tcp.state(), State::Closed);
    assert!(
        c.host
            .was_told(|n| matches!(n, ToUser::Report(Report::Aborted)))
    );
    assert!(c.host.sent().is_empty());
}

/// RFC 5961 section 3.2: "yet is within the current receive window
/// (RCV.NXT < SEG.SEQ < RCV.NXT+RCV.WND), TCP MUST send an acknowledgment
/// (challenge ACK): <SEQ=SND.NXT><ACK=RCV.NXT><CTL=ACK>".
#[test]
fn nonexact_reset_in_fin_wait_two_is_challenged() {
    for offset in [1, 63] {
        let mut c = fin_wait_two();
        assert!(c.host.arrive(segment(
            c.peer_next + offset,
            0,
            flags::RST,
            65535,
            b"injected"
        )));
        let out = c.host.sent();
        acknowledges(&out, 1002, c.peer_next);
        assert!(out.iter().all(|p| !has(p, flags::RST)));
        assert_eq!(c.host.tcp.state(), State::FinWaitTwo);
        assert!(c.host.read().is_empty());
        assert!(
            !c.host
                .was_told(|n| matches!(n, ToUser::Report(Report::Aborted)))
        );
    }
}

/// RFC 5961 section 3.2: "If the RST bit is set and the sequence
/// number is outside the current receive window, silently drop the segment."
#[test]
fn outside_reset_in_fin_wait_two_is_silent() {
    for offset in [-1, 64] {
        let mut c = fin_wait_two();
        assert!(c.host.arrive(segment(
            c.peer_next.wrapping_add_signed(offset),
            0,
            flags::RST,
            65535,
            &[]
        )));
        assert!(c.host.sent().is_empty());
        assert_eq!(c.host.tcp.state(), State::FinWaitTwo);
        assert!(
            !c.host
                .was_told(|n| matches!(n, ToUser::Report(Report::Aborted)))
        );
    }
}

/// RFC 5961 section 4.2: "If the SYN bit is set, irrespective of the
/// sequence number, TCP MUST send an ACK ... <SEQ=SND.NXT><ACK=RCV.NXT><CTL=ACK>".
/// "TCP MUST drop the unacceptable segment and stop processing further."
#[test]
fn syn_in_synchronized_states_is_challenged() {
    for closing in [false, true] {
        for offset in [0, 1, 63, 64, -1] {
            let mut c = if closing {
                fin_wait_two()
            } else {
                active(
                    with_receive(Config { ..plain() }, 64),
                    1000,
                    5000,
                    Options::absent(),
                )
            };
            let state = c.host.tcp.state();
            let next = if closing { 1002 } else { 1001 };
            assert!(c.host.arrive(segment(
                c.peer_next.wrapping_add_signed(offset),
                next,
                flags::SYN | flags::ACK,
                1,
                b"injected"
            )));
            let out = c.host.sent();
            acknowledges(&out, next, c.peer_next);
            assert!(out.iter().all(|p| !has(p, flags::RST)));
            assert_eq!(c.host.tcp.state(), state);
            assert_eq!(c.host.tcp.snd_wnd(), 65535);
            assert!(c.host.read().is_empty());
        }
    }
}

/// RFC 5961 section 5.2: for the optional mitigation, "All incoming
/// segments whose ACK value doesn't satisfy the above condition MUST be
/// discarded and an ACK sent back." The condition is
/// "((SND.UNA - MAX.SND.WND) <= SEG.ACK <= SND.NXT)".
/// MAX.SND.WND may legally be hard-coded to 65535 without scaling.
#[test]
fn ack_mitigation_rejects_both_sides_of_the_range() {
    for ack in [1001_u32.wrapping_sub(65536), 1002] {
        let mut c = active(
            Config {
                ack_mitigation: true,
                ..plain()
            },
            1000,
            5000,
            Options::absent(),
        );
        assert!(
            c.host
                .arrive(segment(c.peer_next, ack, flags::ACK, 1, b"injected"))
        );
        acknowledges(&c.host.sent(), 1001, c.peer_next);
        assert!(c.host.read().is_empty());
        assert_eq!(c.host.tcp.snd_wnd(), 65535);
        assert_eq!(c.host.tcp.state(), State::Established);
    }
}

/// RFC 5961 section 5.2: "The ACK value is considered acceptable only
/// if it is in the range of ((SND.UNA - MAX.SND.WND) <= SEG.ACK <= SND.NXT)."
/// Both endpoints are inclusive: old but admissible ACKs cannot discard text.
#[test]
fn ack_mitigation_accepts_inclusive_endpoints() {
    for ack in [1001_u32.wrapping_sub(65535), 1001] {
        let mut c = active(
            Config {
                ack_mitigation: true,
                ..plain()
            },
            1000,
            5000,
            Options::absent(),
        );
        assert!(
            c.host
                .arrive(segment(c.peer_next, ack, flags::ACK, 65535, b"valid"))
        );
        assert_eq!(c.host.read(), b"valid");
        assert_eq!(c.host.tcp.state(), State::Established);
        acknowledges(&c.host.sent(), 1001, c.peer_next + 5);
    }
}

/// RFC 5961 section 7: "The system administrator can configure the
/// number of challenge ACKs that can be sent out in a given interval."
/// "The values for both the time and number of ACKs SHOULD be tunable".
/// Verify each reply's meaning as well as both sides of the configured cap.
#[test]
fn challenge_quota_is_bounded_and_replenished() {
    for limit in [1, 3] {
        let interval = 5000;
        let mut c = active(
            Config {
                challenge_limit: limit,
                challenge_interval: interval,
                ..plain()
            },
            1000,
            5000,
            Options::absent(),
        );
        let mut used = 0;
        for attempt in 0..limit + 2 {
            assert!(
                c.host
                    .arrive(segment(c.peer_next + 1, 0, flags::RST, 65535, &[]))
            );
            let out = c.host.sent();
            for p in &out {
                assert_eq!(p.flags, flags::ACK);
                assert_eq!((p.seq, p.ack), (1001, c.peer_next));
                assert!(p.payload.is_empty());
            }
            used += out.len() as u64;
            assert!(used <= limit);
            if attempt < limit {
                acknowledges(&out, 1001, c.peer_next);
            }
            assert_eq!(c.host.tcp.state(), State::Established);
            assert!(
                !c.host
                    .was_told(|n| matches!(n, ToUser::Report(Report::Aborted)))
            );
        }
        c.host.advance(interval - 1);
        c.host.sent();
        assert!(
            c.host
                .arrive(segment(c.peer_next + 1, 0, flags::RST, 65535, &[]))
        );
        assert!(c.host.sent().is_empty(), "still in the exhausted interval");
        c.host.advance(1);
        c.host.sent();
        assert!(
            c.host
                .arrive(segment(c.peer_next + 1, 0, flags::RST, 65535, &[]))
        );
        acknowledges(&c.host.sent(), 1001, c.peer_next);
        assert_eq!(c.host.tcp.state(), State::Established);
    }
}
