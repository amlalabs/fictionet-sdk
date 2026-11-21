//! RFC 9293 scenarios through the public step API.
//! Existing coverage in smoltcp_control: closed_reject and
//! closed_reject_after_listen cover CLOSED SYN; listen_rst, listen_syn,
//! listen_syn_reject_ack cover LISTEN RST, SYN and SYN-ACK; and
//! syn_sent_syn_received_ack covers simultaneous open completed by ACK.
//! syn_received_fin, fin_wait_1_fin_fin, simultaneous_close_combined_fin_ack,
//! fin_wait_2_fin, time_wait_retransmit and rx_close_fin cover the initial
//! FIN transitions and TIME-WAIT restart. sends_keep_alive covers default off.
//! smoltcp_receive: rx_close_fin covers duplicate FIN in CLOSE-WAIT.
//! smoltcp_send: stale_window_update_is_ignored covers older SEG.SEQ;
//! established_bad_ack covers future ACK without text; peer_mss_bounds_segments
//! and established_options_reduce_payload_when_local_mss_limited cover MSS
//! limits with and without options. These cases are not repeated here.

mod support;

use fictionet_engine_tcp::{Config, Options, Report, State, ToUser, UserCall, flags};
use support::*;

const ISS: u32 = 1000;
const PEER: u32 = 5000;

/// RFC 9293 section 3.10.7.1: "If the ACK bit is on,
/// <SEQ=SEG.ACK><CTL=RST>"; "An incoming segment containing a RST is discarded."
#[test]
fn closed_ack_and_reset_before_open_and_after_close() {
    for closed_again in [false, true] {
        let mut h = Host::new(plain(), ISS);
        if closed_again {
            assert!(h.command(h.passive_open()));
            assert!(h.command(UserCall::Close));
        }
        for bits in [flags::ACK, flags::SYN | flags::ACK, flags::FIN | flags::ACK] {
            assert!(h.arrive(segment(PEER, 8123, bits, 32, b"text")));
            let out = h.sent();
            assert!(out.iter().any(|p| p.flags == flags::RST && p.seq == 8123));
            assert_eq!(h.tcp.state(), State::Closed);
            assert!(h.read().is_empty());
        }
        for bits in [flags::RST, flags::RST | flags::ACK] {
            assert!(h.arrive(segment(PEER, 8123, bits, 32, b"text")));
            assert!(h.sent().is_empty());
            assert_eq!(h.tcp.state(), State::Closed);
        }
    }
}

/// RFC 9293 section 3.10.7.1: "If the ACK bit is off, sequence number
/// zero is used, <SEQ=0><ACK=SEG.SEQ+SEG.LEN><CTL=RST,ACK>".
/// Section 3.4: "SEG.LEN = the number of octets occupied by the data
/// in the segment (counting SYN and FIN)".
#[test]
fn closed_reset_length_includes_text_syn_and_fin() {
    for closed_again in [false, true] {
        for bits in [0, flags::SYN, flags::FIN, flags::SYN | flags::FIN] {
            let mut h = Host::new(plain(), ISS);
            if closed_again {
                assert!(h.command(h.passive_open()));
                assert!(h.command(UserCall::Close));
            }
            assert!(h.arrive(segment(u32::MAX - 1, 0, bits, 32, b"abc")));
            let len = 3 + u32::from(bits & flags::SYN != 0) + u32::from(bits & flags::FIN != 0);
            let out = h.sent();
            assert!(out.iter().any(|p| {
                p.flags == flags::RST | flags::ACK
                    && p.seq == 0
                    && p.ack == (u32::MAX - 1).wrapping_add(len)
            }));
            assert_eq!(h.tcp.state(), State::Closed);
            assert!(h.read().is_empty());
        }
    }
}

/// RFC 9293 section 3.10.7.2: "An acceptable reset segment should be
/// formed for any arriving ACK-bearing segment." "Drop the segment and return."
#[test]
fn listen_bare_ack_and_other_control() {
    let mut h = Host::new(plain(), ISS);
    assert!(h.command(h.passive_open()));
    for bits in [flags::ACK, flags::FIN | flags::ACK] {
        assert!(h.arrive(segment(PEER, 8123, bits, 32, b"text")));
        assert!(
            h.sent()
                .iter()
                .any(|p| p.flags == flags::RST && p.seq == 8123)
        );
        assert_eq!(h.tcp.state(), State::Listen);
    }
    for bits in [0, flags::FIN, flags::PSH] {
        assert!(h.arrive(segment(PEER, 0, bits, 32, b"text")));
        assert!(h.sent().is_empty());
        assert_eq!(h.tcp.state(), State::Listen);
        assert!(h.read().is_empty());
    }
}

/// RFC 9293 section 3.10.7.2: "any other control or text should be
/// queued for processing later." Section 3.10.7.4: "Once in the
/// ESTABLISHED state, it is possible to deliver segment data to user
/// RECEIVE buffers." Discarding unacknowledged SYN text is permitted;
/// acknowledging text requires retaining it for delivery after establishment.
#[test]
fn listen_syn_text_is_not_acknowledged_and_lost() {
    let mut h = Host::new(plain(), ISS);
    assert!(h.command(h.passive_open()));
    assert!(h.arrive(segment(PEER, 0, flags::SYN, 65535, b"abc")));
    assert_eq!(h.tcp.state(), State::SynReceived);
    assert!(h.read().is_empty(), "SYN text waits for establishment");
    let mut out = h.sent();
    assert!(out.iter().any(|p| has(p, flags::SYN | flags::ACK)));
    assert!(h.arrive(segment(PEER + 4, ISS + 1, flags::ACK, 65535, &[])));
    out.extend(h.sent());
    if h.tcp.state() != State::Established {
        assert!(h.arrive(segment(PEER + 1, ISS + 1, flags::ACK, 65535, &[])));
        out.extend(h.sent());
    }
    assert_eq!(h.tcp.state(), State::Established);
    let delivered = h.read();
    assert!(b"abc".starts_with(&delivered));
    for p in out.iter().filter(|p| has(p, flags::ACK)) {
        let covered = p.ack.wrapping_sub(PEER + 1) as usize;
        assert!(covered <= 3);
        assert!(
            covered <= delivered.len(),
            "acknowledged SYN text must be delivered"
        );
    }
}

/// RFC 9293 section 3.10.7.3: "If there are other controls or text
/// in the segment, then continue processing at the sixth step".
#[test]
fn syn_ack_text_is_delivered() {
    let mut h = Host::new(plain(), ISS);
    assert!(h.command(h.active_open()));
    h.sent();
    assert!(h.arrive(segment(
        PEER,
        ISS + 1,
        flags::SYN | flags::ACK,
        65535,
        b"abc"
    )));
    assert_eq!(h.tcp.state(), State::Established);
    assert_eq!(h.read(), b"abc");
    acknowledges(&h.sent(), ISS + 1, PEER + 4);
}

/// RFC 9293 section 3.5: "A TCP implementation MUST support simultaneous
/// open attempts". Section 3.10.7.4 also permits challenging a crossing
/// SYN-ACK: "Otherwise, handle per the directions for synchronized states
/// below." The peer answers that challenge with ACK to complete the open.
#[test]
fn simultaneous_open_completed_by_syn_ack() {
    let mut h = Host::new(plain(), ISS);
    assert!(h.command(h.active_open()));
    h.sent();
    assert!(h.arrive(segment(PEER, 0, flags::SYN, 65535, &[])));
    assert_eq!(h.tcp.state(), State::SynReceived);
    assert!(
        h.sent()
            .iter()
            .any(|p| { has(p, flags::SYN | flags::ACK) && p.seq == ISS && p.ack == PEER + 1 })
    );
    assert!(h.arrive(segment(PEER, ISS + 1, flags::SYN | flags::ACK, 65535, &[])));
    assert!(matches!(
        h.tcp.state(),
        State::SynReceived | State::Established
    ));
    acknowledges(&h.sent(), ISS + 1, PEER + 1);
    assert!(h.arrive(segment(PEER + 1, ISS + 1, flags::ACK, 65535, &[])));
    assert_eq!(
        h.tcp.state(),
        State::Established,
        "crossing SYN-ACK and any challenge exchange complete the handshake"
    );
}

fn receiving(fin_wait: bool, zero_window: bool) -> Connected {
    let mut c = active(
        with_receive(Config { ..plain() }, 8),
        ISS,
        PEER,
        Options::absent(),
    );
    if zero_window {
        c.host.hold(true);
        assert!(c.host.arrive(segment(
            c.peer_next,
            ISS + 1,
            flags::ACK,
            65535,
            b"12345678"
        )));
        // The application reads nothing: the text fills the buffer.
        assert!(c.host.read().is_empty());
        let (first, second) = c.host.tcp.readable();
        assert_eq!([first, second].concat(), b"12345678");
        c.peer_next += 8;
        assert_eq!(c.host.tcp.rcv_wnd(), 0);
    }
    if fin_wait {
        assert!(c.host.command(UserCall::Close));
        assert!(
            c.host
                .arrive(segment(c.peer_next, ISS + 2, flags::ACK, 65535, &[]))
        );
        assert_eq!(c.host.tcp.state(), State::FinWaitTwo);
    }
    c.host.sent();
    c.host.told();
    c
}

/// RFC 9293 section 3.10.7.4, table 6: "SEG.SEQ = RCV.NXT" for
/// zero length and zero window; "RCV.NXT =< SEG.SEQ < RCV.NXT+RCV.WND"
/// for zero length and positive window. "After sending the acknowledgment,
/// drop the unacceptable segment and return." A window change witnesses
/// acceptance of empty segments without imposing an ACK schedule on them.
#[test]
fn empty_segment_acceptability_at_both_window_edges() {
    for closing in [false, true] {
        for zero in [false, true] {
            let width = if zero { 0 } else { 8 };
            for offset in [-1, 0, width - 1, width] {
                let mut c = receiving(closing, zero);
                let seq = c.peer_next.wrapping_add_signed(offset);
                let next = ISS + if closing { 2 } else { 1 };
                let old_window = c.host.tcp.snd_wnd();
                assert!(c.host.arrive(segment(seq, next, flags::ACK, 1234, &[])));
                let acceptable = if zero {
                    offset == 0
                } else {
                    (0..width).contains(&offset)
                };
                if acceptable {
                    assert_eq!(
                        c.host.tcp.snd_wnd(),
                        1234,
                        "accepted empty segment SEQ={seq}"
                    );
                } else {
                    assert_eq!(c.host.tcp.snd_wnd(), old_window);
                    acknowledges(&c.host.sent(), next, c.peer_next);
                }
                assert!(c.host.read().is_empty());
                assert_eq!(
                    c.host.tcp.state(),
                    if closing {
                        State::FinWaitTwo
                    } else {
                        State::Established
                    }
                );
            }
        }
    }
}

/// RFC 9293 section 3.10.7.4, table 6: positive length at zero window
/// is "not acceptable"; at positive window either the first or last
/// sequence number must lie in "RCV.NXT =< ... < RCV.NXT+RCV.WND".
/// "After sending the acknowledgment, drop the unacceptable segment and return."
#[test]
fn text_acceptability_at_both_window_edges() {
    for closing in [false, true] {
        for zero in [false, true] {
            let width = if zero { 0 } else { 8 };
            for (offset, bytes) in [
                (-2, &b"ab"[..]),
                (-1, &b"ab"[..]),
                (0, &b"ab"[..]),
                (width - 1, &b"ab"[..]),
                (width, &b"ab"[..]),
            ] {
                let mut c = receiving(closing, zero);
                let next = ISS + if closing { 2 } else { 1 };
                assert!(c.host.arrive(segment(
                    c.peer_next.wrapping_add_signed(offset),
                    next,
                    flags::ACK,
                    65535,
                    bytes
                )));
                let acceptable =
                    !zero && ((0..width).contains(&offset) || (0..width).contains(&(offset + 1)));
                if !acceptable {
                    assert!(
                        c.host.read().is_empty(),
                        "rejected offset={offset} window={width}"
                    );
                    acknowledges(&c.host.sent(), next, c.peer_next);
                } else {
                    let low = offset.max(0);
                    let high = (offset + 2).min(width);
                    if low == 0 {
                        assert_eq!(
                            c.host.read(),
                            &bytes[(-offset).max(0) as usize..(high - offset) as usize]
                        );
                    } else {
                        assert!(c.host.read().is_empty());
                        let prefix = vec![b'x'; low as usize];
                        assert!(c.host.arrive(segment(
                            c.peer_next,
                            next,
                            flags::ACK,
                            65535,
                            &prefix
                        )));
                        let mut expected = prefix;
                        expected.extend_from_slice(&bytes[..(high - low) as usize]);
                        assert_eq!(
                            c.host.read(),
                            expected,
                            "accepted right-edge suffix must be retained"
                        );
                    }
                }
                assert_eq!(
                    c.host.tcp.state(),
                    if closing {
                        State::FinWaitTwo
                    } else {
                        State::Established
                    }
                );
            }
        }
    }
}

/// RFC 9293 section 3.10.7.4, fifth check: "If the ACK acks something
/// not yet sent (SEG.ACK > SND.NXT), then send an ACK, drop the segment,
/// and return." Include text to detect processing after the invalid ACK.
#[test]
fn future_ack_drops_text_and_window_update() {
    let mut c = active(plain(), ISS, PEER, Options::absent());
    let window = c.host.tcp.snd_wnd();
    assert!(
        c.host
            .arrive(segment(c.peer_next, ISS + 2, flags::ACK, 1, b"injected"))
    );
    assert!(c.host.read().is_empty());
    assert_eq!(c.host.tcp.snd_wnd(), window);
    assert_eq!(c.host.tcp.state(), State::Established);
    acknowledges(&c.host.sent(), ISS + 1, c.peer_next);
}

/// RFC 9293 section 3.10.7.4, fifth check: "If (SND.WL1 < SEG.SEQ or
/// (SND.WL1 = SEG.SEQ and SND.WL2 =< SEG.ACK)), set SND.WND <- SEG.WND".
/// Equal SEQ with an older ACK must not undo a newer window update.
#[test]
fn window_update_uses_ack_order_when_sequence_is_equal() {
    let mut c = active(
        Config {
            nagle: false,
            ..plain()
        },
        ISS,
        PEER,
        Options::absent(),
    );
    assert!(c.host.command(UserCall::Send {
        data: octets(b"ab"),
        urgent: false,
        push: true,
    }));
    c.host.sent();
    for (ack, window, expected) in [
        (ISS + 2, 2000, 2000),
        (ISS + 1, 1000, 2000),
        (ISS + 2, 3000, 3000),
        (ISS + 3, 4000, 4000),
    ] {
        assert!(
            c.host
                .arrive(segment(c.peer_next, ack, flags::ACK, window, &[]))
        );
        c.host.sent();
        assert_eq!(c.host.tcp.snd_wnd(), expected);
    }
}

/// RFC 9293 section 3.10.7.4, eighth check: "Remain in the CLOSING state."
/// "Remain in the LAST-ACK state." A repeated FIN cannot consume sequence
/// space twice or acknowledge our still outstanding FIN.
#[test]
fn duplicate_fin_in_closing_and_last_ack() {
    for last_ack in [false, true] {
        let mut c = active(plain(), ISS, PEER, Options::absent());
        if !last_ack {
            assert!(c.host.command(UserCall::Close));
        }
        assert!(c.host.arrive(segment(
            c.peer_next,
            ISS + 1,
            flags::FIN | flags::ACK,
            65535,
            &[]
        )));
        if last_ack {
            assert!(c.host.command(UserCall::Close));
        }
        let state = if last_ack {
            State::LastAck
        } else {
            State::Closing
        };
        assert_eq!(c.host.tcp.state(), state);
        c.host.sent();
        assert!(c.host.arrive(segment(
            c.peer_next,
            ISS + 1,
            flags::FIN | flags::ACK,
            65535,
            &[]
        )));
        assert_eq!(c.host.tcp.state(), state);
        acknowledges(&c.host.sent(), ISS + 2, c.peer_next + 1);
        assert!(c.host.read().is_empty());
    }
}

/// RFC 9293 section 3.10.7.4, eighth check: "Remain in the CLOSE-WAIT
/// state." "Remain in the CLOSING state." "Remain in the LAST-ACK state."
/// An in-window FIN reaches the eighth check rather than duplicate rejection.
#[test]
fn in_window_fin_preserves_states_that_already_received_fin() {
    for state in [State::CloseWait, State::Closing, State::LastAck] {
        let mut c = active(plain(), ISS, PEER, Options::absent());
        if state == State::Closing {
            assert!(c.host.command(UserCall::Close));
        }
        assert!(c.host.arrive(segment(
            c.peer_next,
            ISS + 1,
            flags::FIN | flags::ACK,
            65535,
            &[]
        )));
        if state == State::LastAck {
            assert!(c.host.command(UserCall::Close));
        }
        assert_eq!(c.host.tcp.state(), state);
        c.host.sent();
        c.host.told();
        assert!(c.host.arrive(segment(
            c.peer_next + 1,
            ISS + 1,
            flags::FIN | flags::ACK,
            65535,
            &[]
        )));
        assert_eq!(c.host.tcp.state(), state);
        assert!(c.host.read().is_empty());
        assert!(
            !c.host
                .was_told(|n| matches!(n, ToUser::Report(Report::Aborted)))
        );
    }
}

/// RFC 9293 section 3.8.3: "The value of R2 SHOULD correspond to at
/// least 100 seconds". Default data retries must survive that horizon.
#[test]
fn default_data_retries_survive_one_hundred_seconds() {
    let mut c = active(Config::default(), ISS, PEER, Options::absent());
    assert!(c.host.command(UserCall::Send {
        data: octets(b"lost"),
        urgent: false,
        push: true,
    }));
    assert!(
        c.host
            .sent()
            .iter()
            .any(|p| p.seq == ISS + 1 && !p.payload.is_empty())
    );
    let mut retransmitted = false;
    while c.host.now < 99999 {
        c.host.advance(1000.min(99999 - c.host.now));
        for p in c.host.sent().iter().filter(|p| !p.payload.is_empty()) {
            assert_eq!(p.seq, ISS + 1);
            assert!(b"lost".starts_with(&text(&p.payload)));
            retransmitted = true;
        }
        assert_eq!(
            c.host.tcp.state(),
            State::Established,
            "clock={}",
            c.host.now
        );
    }
    assert!(retransmitted);
}

/// RFC 9293 section 3.8.3: "R2 for a SYN segment MUST be set large
/// enough to provide retransmission of the segment for at least 3 minutes".
#[test]
fn default_syn_retries_survive_three_minutes() {
    let mut h = Host::new(Config::default(), ISS);
    assert!(h.command(h.active_open()));
    h.sent();
    let mut retransmitted = false;
    while h.now < 179999 {
        h.advance(1000.min(179999 - h.now));
        for p in h.sent() {
            assert!(has(&p, flags::SYN) && !has(&p, flags::RST));
            assert_eq!(p.seq, ISS);
            retransmitted = true;
        }
        assert_eq!(h.tcp.state(), State::SynSent, "clock={}", h.now);
    }
    assert!(retransmitted);
}

/// RFC 9293 section 3.8.4: "This interval MUST be configurable ... and
/// MUST default to no less than two hours". Enable with the default idle
/// setting and check the wire up to the lower bound, then at that setting.
#[test]
fn enabled_keep_alive_default_idle_is_at_least_two_hours() {
    let config = Config::default();
    assert!(config.keep_idle >= 7200000);
    let mut c = active(
        Config {
            keep_alive: true,
            ..config
        },
        ISS,
        PEER,
        Options::absent(),
    );
    c.host.advance(7200000 - 1);
    assert!(
        c.host
            .sent()
            .iter()
            .all(|p| !has(p, flags::ACK) || p.seq != ISS),
        "no idle probe before two hours"
    );
    assert_eq!(c.host.tcp.state(), State::Established);
    c.host.advance(config.keep_idle - c.host.now);
    assert!(
        c.host
            .sent()
            .iter()
            .any(|p| has(p, flags::ACK) && p.seq == ISS && p.ack == c.peer_next)
    );
}

/// RFC 9293 section 3.7.1: "TCP implementations SHOULD send an MSS
/// Option in every SYN segment when its receive MSS differs from the
/// default 536 for IPv4 or 1220 for IPv6".
#[test]
fn default_active_and_passive_syn_advertise_mss() {
    for passive_open in [false, true] {
        let mut h = Host::new(Config::default(), ISS);
        if passive_open {
            assert!(h.command(h.passive_open()));
            assert!(h.arrive(segment(PEER, 0, flags::SYN, 65535, &[])));
        } else {
            assert!(h.command(h.active_open()));
        }
        let out = h.sent();
        assert!(out.iter().any(|p| has(p, flags::SYN)));
        assert!(
            out.iter()
                .filter(|p| has(p, flags::SYN))
                .all(|p| p.options.mss.is_some_and(|m| m > 0))
        );
    }
}

/// RFC 9293 section 3.8.5: "then the TCP implementation must tell the
/// user to go into \"urgent mode\"". The public Urgent notice reports pending urgent
/// sequence space; it need not wait for all the urgent text to arrive.
#[test]
fn urgent_pointer_notifies_application_before_text_arrives() {
    let mut c = active(plain(), ISS, PEER, Options::absent());
    let mut p = segment(c.peer_next, ISS + 1, flags::ACK | flags::URG, 65535, b"a");
    p.urgent = 7;
    assert!(c.host.arrive(p));
    assert!(
        c.host
            .was_told(|n| matches!(n, ToUser::Report(Report::Urgent(pending)) if *pending > 0))
    );
    assert_eq!(c.host.read(), b"a");
    assert_eq!(c.host.tcp.state(), State::Established);
}
