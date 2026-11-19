//! Control scenarios ported from smoltcp 0.14's TCP socket tests.
//! Assertions follow RFC behavior rather than smoltcp's packet layout or timers.

mod support;

use fictionet_engine_tcp::{
    Command, Config, Error, Notice, Options, Segment, State, Timestamps, flags,
};
use support::*;

const ISS: u32 = 1000;
const PEER: u32 = 5000;

fn packet(host: &mut Host, bits: u8, seq: u32, ack: u32) -> Segment<Buf> {
    host.sent()
        .into_iter()
        .find(|p| {
            p.flags & (flags::SYN | flags::FIN | flags::RST | flags::ACK) == bits
                && p.seq == seq
                && (bits & flags::ACK == 0 || p.ack == ack)
        })
        .expect("the required segment must be sent")
}

fn stream(packets: &[Segment<Buf>], start: u32, ack: u32, expected: &[u8]) {
    let mut next = start;
    let mut bytes = Vec::new();
    for p in packets.iter().filter(|p| !p.payload.is_empty()) {
        assert_eq!(p.seq, next);
        assert!(has(p, flags::ACK));
        assert_eq!(p.ack, ack);
        assert_eq!(p.flags & (flags::SYN | flags::RST), 0);
        next += p.payload.len() as u32;
        bytes.extend(text(&p.payload));
    }
    assert_eq!(bytes, expected);
}

fn listening(config: Config) -> Host {
    let mut h = Host::new(config, ISS);
    assert!(h.command(Command::PassiveOpen));
    assert_eq!(h.tcp.state(), State::Listen);
    h.sent();
    h
}

fn syn_sent(config: Config) -> Host {
    let mut h = Host::new(config, ISS);
    assert!(h.command(Command::ActiveOpen {
        broadcast_remote: false
    }));
    assert_eq!(h.tcp.state(), State::SynSent);
    let syn = packet(&mut h, flags::SYN, ISS, 0);
    assert_eq!(syn.options.window_scale.is_some(), config.scale_enabled);
    h
}

fn syn_received(config: Config) -> Host {
    let mut h = listening(config);
    assert!(h.arrive(segment(PEER, 0, flags::SYN, 65535, &[])));
    assert_eq!(h.tcp.state(), State::SynReceived);
    packet(&mut h, flags::SYN | flags::ACK, ISS, PEER + 1);
    h
}

fn established(config: Config) -> Host {
    active(config, ISS, PEER, Options::absent()).host
}

fn fin_wait_one(config: Config) -> Host {
    let mut h = established(config);
    assert!(h.command(Command::Close));
    assert_eq!(h.tcp.state(), State::FinWaitOne);
    packet(&mut h, flags::FIN | flags::ACK, ISS + 1, PEER + 1);
    h
}

fn fin_wait_two(config: Config) -> Host {
    let mut h = fin_wait_one(config);
    assert!(h.arrive(segment(PEER + 1, ISS + 2, flags::ACK, 65535, &[])));
    assert_eq!(h.tcp.state(), State::FinWaitTwo);
    h.sent();
    h
}

fn close_wait(config: Config) -> Host {
    let mut h = established(config);
    assert!(h.arrive(segment(
        PEER + 1,
        ISS + 1,
        flags::FIN | flags::ACK,
        65535,
        &[]
    )));
    assert_eq!(h.tcp.state(), State::CloseWait);
    packet(&mut h, flags::ACK, ISS + 1, PEER + 2);
    h
}

fn last_ack(config: Config) -> Host {
    let mut h = close_wait(config);
    assert!(h.command(Command::Close));
    assert_eq!(h.tcp.state(), State::LastAck);
    packet(&mut h, flags::FIN | flags::ACK, ISS + 1, PEER + 2);
    h
}

fn closing(config: Config) -> Host {
    let mut h = fin_wait_one(config);
    assert!(h.arrive(segment(
        PEER + 1,
        ISS + 1,
        flags::FIN | flags::ACK,
        65535,
        &[]
    )));
    assert_eq!(h.tcp.state(), State::Closing);
    packet(&mut h, flags::ACK, ISS + 2, PEER + 2);
    h
}

fn time_wait(config: Config) -> Host {
    let mut h = fin_wait_two(config);
    assert!(h.arrive(segment(
        PEER + 1,
        ISS + 2,
        flags::FIN | flags::ACK,
        65535,
        &[]
    )));
    assert_eq!(h.tcp.state(), State::TimeWait);
    packet(&mut h, flags::ACK, ISS + 2, PEER + 2);
    h
}

fn write(h: &mut Host, bytes: &[u8]) {
    assert!(h.command(Command::Write {
        data: octets(bytes),
        urgent: false
    }));
}

fn no_change_on_close(mut h: Host, state: State) {
    assert!(h.command(Command::Close));
    assert_eq!(h.tcp.state(), state);
    h.sent();
}

/// smoltcp `test_closed_reject`; RFC 9293 section 3.10.7.1.
#[test]
fn closed_reject() {
    let mut h = Host::new(plain(), ISS);
    assert!(h.arrive(segment(PEER, 0, flags::SYN, 65535, &[])));
    packet(&mut h, flags::RST | flags::ACK, 0, PEER + 1);
    assert_eq!(h.tcp.state(), State::Closed);
}

/// smoltcp `test_closed_reject_after_listen`; RFC 9293 section 3.10.7.1.
#[test]
fn closed_reject_after_listen() {
    let mut h = listening(plain());
    assert!(h.command(Command::Close));
    assert!(h.arrive(segment(PEER, 0, flags::SYN, 65535, &[])));
    packet(&mut h, flags::RST | flags::ACK, 0, PEER + 1);
    assert_eq!(h.tcp.state(), State::Closed);
}

/// smoltcp `test_closed_close`; RFC 9293 section 3.10.4.
#[test]
fn closed_close() {
    no_change_on_close(Host::new(plain(), ISS), State::Closed);
}

/// smoltcp `test_listen_syn_tiny_mss_is_clamped`; RFC 9293 section 3.7.1.
#[test]
fn listen_syn_tiny_mss_is_clamped() {
    let mut h = listening(plain());
    let mut syn = segment(PEER, 0, flags::SYN, 65535, &[]);
    syn.options.mss = Some(10);
    assert!(h.arrive(syn));
    packet(&mut h, flags::SYN | flags::ACK, ISS, PEER + 1);
    assert!(h.arrive(segment(PEER + 1, ISS + 1, flags::ACK, 65535, &[])));
    write(&mut h, b"abcdefghijklmnopqrst");
    let out = h.sent();
    assert!(!out.is_empty());
    assert!(out.iter().any(|p| !p.payload.is_empty()));
    assert!(out.iter().all(|p| p.payload.len() <= 10));
    assert_eq!(h.tcp.state(), State::Established);
}

/// smoltcp `test_listen_syn_zero_mss_is_ignored`; RFC 9293 section 3.10.7.2.
#[test]
fn listen_syn_zero_mss_is_ignored() {
    let mut h = listening(plain());
    let mut syn = segment(PEER, 0, flags::SYN, 65535, &[]);
    syn.options.mss = Some(0);
    assert!(h.arrive(syn));
    packet(&mut h, flags::SYN | flags::ACK, ISS, PEER + 1);
    assert!(h.arrive(segment(PEER + 1, ISS + 1, flags::ACK, 65535, &[])));
    assert_eq!(h.tcp.state(), State::Established);
    h.sent();
}

/// smoltcp `test_listen_sanity`; RFC 9293 section 3.10.1.
#[test]
fn listen_sanity() {
    assert_eq!(listening(plain()).tcp.state(), State::Listen);
}

/// smoltcp `test_listen_twice`; RFC 9293 section 3.10.1.
#[test]
fn listen_twice() {
    let mut h = listening(plain());
    assert!(h.command(Command::PassiveOpen));
    assert_eq!(h.tcp.state(), State::Listen);
    h.sent();
    assert!(h.arrive(segment(PEER, 0, flags::SYN, 65535, &[])));
    packet(&mut h, flags::SYN | flags::ACK, ISS, PEER + 1);
    h.told();
    assert!(h.command(Command::PassiveOpen));
    assert_eq!(h.tcp.state(), State::SynReceived);
    assert!(h.was_told(|n| matches!(n, Notice::Error(Error::Exists))));
}

/// smoltcp `test_listen_syn`; RFC 9293 section 3.10.7.2.
#[test]
fn listen_syn() {
    assert_eq!(syn_received(plain()).tcp.state(), State::SynReceived);
}

/// smoltcp `test_listen_syn_reject_ack`; RFC 9293 section 3.10.7.2.
#[test]
fn listen_syn_reject_ack() {
    let mut h = listening(plain());
    assert!(h.arrive(segment(PEER, ISS, flags::SYN | flags::ACK, 65535, &[])));
    packet(&mut h, flags::RST, ISS, 0);
    assert_eq!(h.tcp.state(), State::Listen);
}

/// smoltcp `test_listen_rst`; RFC 9293 section 3.10.7.2.
#[test]
fn listen_rst() {
    let mut h = listening(plain());
    assert!(h.arrive(segment(PEER, 0, flags::RST, 65535, &[])));
    assert_eq!(h.tcp.state(), State::Listen);
    assert!(h.sent().is_empty());
}

/// smoltcp `test_listen_close`; RFC 9293 section 3.10.4.
#[test]
fn listen_close() {
    no_change_on_close(listening(plain()), State::Closed);
}

/// smoltcp `test_syn_received_ack`; RFC 9293 section 3.10.7.4.
#[test]
fn syn_received_ack() {
    let mut h = syn_received(plain());
    assert!(h.arrive(segment(PEER + 1, ISS + 1, flags::ACK, 65535, &[])));
    assert_eq!(h.tcp.state(), State::Established);
    assert_eq!(h.tcp.in_flight(), 0);
    h.sent();
}

fn invalid_syn_received_ack(ack: u32) {
    let mut h = syn_received(plain());
    assert!(h.arrive(segment(PEER + 1, ack, flags::ACK, 65535, &[])));
    packet(&mut h, flags::RST, ack, 0);
    assert_eq!(h.tcp.state(), State::SynReceived);
}

/// smoltcp `test_syn_received_ack_too_low`; RFC 9293 section 3.10.7.4.
#[test]
fn syn_received_ack_too_low() {
    invalid_syn_received_ack(ISS);
}

/// smoltcp `test_syn_received_ack_too_high`; RFC 9293 section 3.10.7.4.
#[test]
fn syn_received_ack_too_high() {
    invalid_syn_received_ack(ISS + 2);
}

/// smoltcp `test_syn_received_fin`; RFC 9293 section 3.10.7.4.
#[test]
fn syn_received_fin() {
    let mut h = syn_received(plain());
    assert!(h.arrive(segment(
        PEER + 1,
        ISS + 1,
        flags::FIN | flags::ACK,
        65535,
        b"abcdef"
    )));
    assert_eq!(h.tcp.state(), State::CloseWait);
    packet(&mut h, flags::ACK, ISS + 1, PEER + 8);
    assert_eq!(h.read(), b"abcdef");
    assert!(h.was_told(|n| matches!(n, Notice::EndOfStream)));
}

/// smoltcp `test_syn_received_rst`; RFC 9293 section 3.10.7.4.
#[test]
fn syn_received_rst() {
    let mut h = syn_received(plain());
    assert!(h.arrive(segment(PEER + 1, ISS, flags::RST | flags::ACK, 65535, &[])));
    assert_eq!(h.tcp.state(), State::Listen);
    assert!(h.sent().is_empty());
}

/// smoltcp `test_syn_received_no_window_scaling`; RFC 7323 section 2.2.
#[test]
fn syn_received_no_window_scaling() {
    let mut config = plain();
    config.scale_enabled = true;
    let mut h = listening(config);
    assert!(h.arrive(segment(PEER, 0, flags::SYN, 65535, &[])));
    let synack = packet(&mut h, flags::SYN | flags::ACK, ISS, PEER + 1);
    assert!(synack.options.window_scale.is_none());
    assert!(h.arrive(segment(PEER + 1, ISS + 1, flags::ACK, 42, &[])));
    assert_eq!(h.tcp.snd_wnd(), 42);
}

/// smoltcp `test_syn_received_window_scaling`; RFC 7323 section 2.2.
#[test]
fn syn_received_window_scaling() {
    for scale in 0..=14 {
        let mut config = plain();
        config.scale_enabled = true;
        let mut h = listening(config);
        let mut syn = segment(PEER, 0, flags::SYN, 42, &[]);
        syn.options.window_scale = Some(scale);
        assert!(h.arrive(syn));
        let synack = packet(&mut h, flags::SYN | flags::ACK, ISS, PEER + 1);
        assert!(synack.options.window_scale.is_some());
        assert_eq!(h.tcp.snd_wnd(), 42, "SYN windows are not scaled");
        assert!(h.arrive(segment(PEER + 1, ISS + 1, flags::ACK, 42, &[])));
        assert_eq!(h.tcp.state(), State::Established);
        assert_eq!(h.tcp.snd_wnd(), 42 << scale);
    }
}

/// smoltcp `test_syn_received_close`; RFC 9293 section 3.10.4.
#[test]
fn syn_received_close() {
    let mut h = syn_received(plain());
    assert!(h.command(Command::Close));
    assert_eq!(h.tcp.state(), State::FinWaitOne);
    packet(&mut h, flags::FIN | flags::ACK, ISS + 1, PEER + 1);
}

/// smoltcp `test_connect`; RFC 9293 section 3.10.7.3.
#[test]
fn connect() {
    let h = established(plain());
    assert_eq!(h.tcp.state(), State::Established);
    assert_eq!(h.tcp.in_flight(), 0);
}

/// smoltcp `test_connect_twice`; RFC 9293 section 3.10.1.
#[test]
fn connect_twice() {
    let mut h = syn_sent(plain());
    h.told();
    assert!(h.command(Command::ActiveOpen {
        broadcast_remote: false
    }));
    assert_eq!(h.tcp.state(), State::SynSent);
    h.sent();
    assert!(h.was_told(|n| matches!(n, Notice::Error(Error::Exists))));
}

/// smoltcp `test_syn_sent_sanity`; RFC 9293 section 3.10.1.
#[test]
fn syn_sent_sanity() {
    assert_eq!(syn_sent(plain()).tcp.state(), State::SynSent);
}

/// smoltcp `test_syn_sent_syn_ack`; RFC 9293 section 3.10.7.3.
#[test]
fn syn_sent_syn_ack() {
    let mut h = established(plain());
    h.advance(h.tcp.rto());
    assert_eq!(h.tcp.state(), State::Established);
    assert!(
        h.sent().iter().all(|p| !has(p, flags::SYN)),
        "the acknowledged SYN is not retransmitted"
    );
}

/// smoltcp `test_syn_sent_syn_received_ack`; RFC 9293 section 3.10.7.3.
#[test]
fn syn_sent_syn_received_ack() {
    let mut h = syn_sent(plain());
    assert!(h.arrive(segment(PEER, 0, flags::SYN, 65535, &[])));
    assert_eq!(h.tcp.state(), State::SynReceived);
    packet(&mut h, flags::SYN | flags::ACK, ISS, PEER + 1);
    h.advance(h.tcp.rto());
    packet(&mut h, flags::SYN | flags::ACK, ISS, PEER + 1);
    assert!(h.arrive(segment(PEER + 1, ISS + 1, flags::ACK, 65535, &[])));
    assert_eq!(h.tcp.state(), State::Established);
    h.sent();
}

/// smoltcp `test_syn_sent_syn_ack_not_incremented`; RFC 9293 section 3.10.7.3.
#[test]
fn syn_sent_syn_ack_not_incremented() {
    let mut h = syn_sent(plain());
    assert!(h.arrive(segment(PEER, ISS, flags::SYN | flags::ACK, 65535, &[])));
    packet(&mut h, flags::RST, ISS, 0);
    assert_eq!(h.tcp.state(), State::SynSent);
}

/// smoltcp `test_syn_sent_syn_received_rst`; RFC 9293 section 3.10.7.4.
#[test]
fn syn_sent_syn_received_rst() {
    let mut h = syn_sent(plain());
    assert!(h.arrive(segment(PEER, 0, flags::SYN, 65535, &[])));
    packet(&mut h, flags::SYN | flags::ACK, ISS, PEER + 1);
    assert!(h.arrive(segment(PEER + 1, ISS, flags::RST | flags::ACK, 65535, &[])));
    assert_eq!(h.tcp.state(), State::Closed);
    assert!(h.sent().is_empty());
}

/// smoltcp `test_syn_sent_rst`: in SYN-SENT an RST is acceptable if its
/// ACK acknowledges the SYN (RFC 9293 section 3.5.3, RFC 5961 section 3.2);
/// RCV.NXT has no value before a SYN arrives, so SEG.SEQ is not checked.
/// Then "enter CLOSED state" and signal a reset (RFC 9293 section 3.10.7.3).
#[test]
#[ignore = "difftest finding 1, see board"]
fn syn_sent_rst() {
    let mut h = syn_sent(plain());
    assert!(h.arrive(segment(PEER, ISS + 1, flags::RST | flags::ACK, 65535, &[])));
    assert_eq!(h.tcp.state(), State::Closed);
    assert!(h.was_told(|n| matches!(n, Notice::Reset)));
    assert!(h.sent().is_empty());
}

/// smoltcp `test_syn_sent_rst_no_ack`; RFC 9293 section 3.10.7.3.
#[test]
fn syn_sent_rst_no_ack() {
    let mut h = syn_sent(plain());
    assert!(h.arrive(segment(0, 0, flags::RST, 65535, &[])));
    assert_eq!(h.tcp.state(), State::SynSent);
    assert!(h.sent().is_empty());
}

/// smoltcp `test_syn_sent_rst_bad_ack`; RFC 9293 section 3.10.7.3.
#[test]
fn syn_sent_rst_bad_ack() {
    let mut h = syn_sent(plain());
    assert!(h.arrive(segment(0, ISS + 234, flags::RST | flags::ACK, 65535, &[])));
    assert_eq!(h.tcp.state(), State::SynSent);
    assert!(h.sent().is_empty());
}

/// smoltcp `test_syn_sent_bad_ack`; RFC 9293 section 3.10.7.3.
#[test]
fn syn_sent_bad_ack() {
    let mut h = syn_sent(plain());
    assert!(h.arrive(segment(PEER, ISS + 1, flags::ACK, 65535, &[])));
    assert_eq!(h.tcp.state(), State::SynSent);
    assert!(h.sent().is_empty());
}

fn invalid_syn_sent_ack(ack: u32) {
    let mut h = syn_sent(plain());
    assert!(h.arrive(segment(PEER, ack, flags::ACK, 65535, &[])));
    packet(&mut h, flags::RST, ack, 0);
    assert_eq!(h.tcp.state(), State::SynSent);
}

/// smoltcp `test_syn_sent_bad_ack_seq_1`; RFC 9293 section 3.10.7.3.
#[test]
fn syn_sent_bad_ack_seq_1() {
    invalid_syn_sent_ack(ISS);
}

/// smoltcp `test_syn_sent_bad_ack_seq_2`; RFC 9293 section 3.10.7.3.
#[test]
fn syn_sent_bad_ack_seq_2() {
    invalid_syn_sent_ack(ISS + 123456);
}

/// smoltcp `test_syn_sent_close`; RFC 9293 section 3.10.4.
#[test]
fn syn_sent_close() {
    no_change_on_close(syn_sent(plain()), State::Closed);
}

/// smoltcp `test_syn_sent_syn_ack_no_window_scaling`; RFC 7323 section 2.2.
#[test]
fn syn_sent_syn_ack_no_window_scaling() {
    let mut config = plain();
    config.scale_enabled = true;
    let mut h = syn_sent(config);
    assert!(h.arrive(segment(PEER, ISS + 1, flags::SYN | flags::ACK, 42, &[])));
    packet(&mut h, flags::ACK, ISS + 1, PEER + 1);
    assert!(h.arrive(segment(PEER + 1, ISS + 1, flags::ACK, 42, &[])));
    assert_eq!(h.tcp.snd_wnd(), 42);
}

/// smoltcp `test_syn_sent_syn_ack_window_scaling`; RFC 7323 section 2.2.
#[test]
fn syn_sent_syn_ack_window_scaling() {
    let mut config = plain();
    config.scale_enabled = true;
    let mut h = syn_sent(config);
    let mut synack = segment(PEER, ISS + 1, flags::SYN | flags::ACK, 42, &[]);
    synack.options.window_scale = Some(7);
    assert!(h.arrive(synack));
    packet(&mut h, flags::ACK, ISS + 1, PEER + 1);
    assert_eq!(h.tcp.snd_wnd(), 42, "SYN windows are not scaled");
    assert!(h.arrive(segment(PEER + 1, ISS + 1, flags::ACK, 42, &[])));
    assert_eq!(h.tcp.snd_wnd(), 42 << 7);
}

/// smoltcp `test_established_rst`; RFC 5961 section 3.2.
#[test]
fn established_rst() {
    let mut h = established(plain());
    assert!(h.arrive(segment(
        PEER + 1,
        ISS + 1,
        flags::RST | flags::ACK,
        65535,
        &[]
    )));
    assert_eq!(h.tcp.state(), State::Closed);
    assert!(h.sent().is_empty());
    assert!(h.was_told(|n| matches!(n, Notice::Reset)));
}

/// smoltcp `test_established_rst_no_ack`; RFC 5961 section 3.2.
#[test]
fn established_rst_no_ack() {
    let mut h = established(plain());
    assert!(h.arrive(segment(PEER + 1, 0, flags::RST, 65535, &[])));
    assert_eq!(h.tcp.state(), State::Closed);
    assert!(h.sent().is_empty());
}

/// smoltcp `test_established_rst_bad_seq`; RFC 5961 section 3.2.
#[test]
fn established_rst_bad_seq() {
    let mut h = established(plain());
    assert!(h.arrive(segment(PEER, 0, flags::RST, 65535, &[])));
    assert_eq!(h.tcp.state(), State::Established);
    assert!(h.sent().is_empty());
    assert!(h.arrive(segment(PEER + 1, 0, flags::RST, 65535, &[])));
    assert_eq!(h.tcp.state(), State::Closed);
}

/// smoltcp `test_bad_seq_rst_dropped_silently`; RFC 5961 section 3.2.
#[test]
fn bad_seq_rst_dropped_silently() {
    let mut config = plain();
    config.receive_capacity = 64;
    let mut h = established(config);
    for bytes in [&b""[..], &b"abcdef"[..]] {
        assert!(h.arrive(segment(
            PEER + 257,
            ISS + 1,
            flags::RST | flags::ACK,
            65535,
            bytes
        )));
        assert_eq!(h.tcp.state(), State::Established);
        assert!(h.sent().is_empty());
    }
}

/// smoltcp `test_established_bad_seq_challenge_ack_updated`; RFC 9293 section 3.10.7.4.
#[test]
fn established_bad_seq_challenge_ack_updated() {
    let mut config = plain();
    config.ack_delay = Some(100);
    let mut h = established(config);
    assert!(h.arrive(segment(PEER, ISS + 1, flags::ACK, 65535, &[])));
    packet(&mut h, flags::ACK, ISS + 1, PEER + 1);
    assert!(h.arrive(segment(PEER + 1, ISS + 1, flags::ACK, 65535, b"a")));
    h.sent();
    assert!(h.arrive(segment(PEER, ISS + 1, flags::ACK, 65535, &[])));
    packet(&mut h, flags::ACK, ISS + 1, PEER + 2);
    assert_eq!(h.tcp.state(), State::Established);
}

/// smoltcp `test_established_close`; RFC 9293 section 3.10.4.
#[test]
fn established_close() {
    assert_eq!(fin_wait_one(plain()).tcp.state(), State::FinWaitOne);
}

/// smoltcp `test_established_abort`; RFC 9293 section 3.10.5.
#[test]
fn established_abort() {
    let mut h = established(plain());
    assert!(h.command(Command::Abort));
    assert_eq!(h.tcp.state(), State::Closed);
    let out = h.sent();
    assert_eq!(out.len(), 1);
    assert!(has(&out[0], flags::RST));
    assert_eq!(out[0].seq, ISS + 1);
}

/// smoltcp `test_fin_wait_1_fin_ack`; RFC 9293 section 3.10.7.4.
#[test]
fn fin_wait_1_fin_ack() {
    assert_eq!(fin_wait_two(plain()).tcp.state(), State::FinWaitTwo);
}

/// smoltcp `test_fin_wait_1_fin_fin`; RFC 9293 section 3.10.7.4.
#[test]
fn fin_wait_1_fin_fin() {
    assert_eq!(closing(plain()).tcp.state(), State::Closing);
}

/// smoltcp `test_fin_wait_1_fin_with_data_queued`; RFC 9293 sections 3.6 and 3.10.4.
#[test]
fn fin_wait_1_fin_with_data_queued() {
    let mut h = syn_sent(plain());
    assert!(h.arrive(segment(PEER, ISS + 1, flags::SYN | flags::ACK, 6, &[])));
    packet(&mut h, flags::ACK, ISS + 1, PEER + 1);
    write(&mut h, b"abcdef123456");
    assert!(h.command(Command::Close));
    let out = h.sent();
    assert!(!out.is_empty());
    assert!(out.iter().all(|p| !has(p, flags::FIN)));
    for p in out.iter().filter(|p| !p.payload.is_empty()) {
        let offset = p.seq.wrapping_sub(ISS + 1) as usize;
        assert!(
            offset + p.payload.len() <= 6,
            "text stays inside the peer window"
        );
        assert_eq!(
            text(&p.payload),
            b"abcdef"[offset..offset + p.payload.len()]
        );
    }
    let sent_end = out
        .iter()
        .filter(|p| !p.payload.is_empty())
        .map(|p| p.seq + p.payload.len() as u32)
        .max()
        .unwrap_or(ISS + 1);
    assert!(h.arrive(segment(PEER + 1, sent_end, flags::ACK, 6, &[])));
    assert_eq!(h.tcp.state(), State::FinWaitOne);
}

/// smoltcp `test_fin_wait_1_close`; RFC 9293 section 3.10.4.
#[test]
fn fin_wait_1_close() {
    no_change_on_close(fin_wait_one(plain()), State::FinWaitOne);
}

/// smoltcp `test_fin_wait_2_fin`; RFC 9293 section 3.10.7.4.
#[test]
fn fin_wait_2_fin() {
    assert_eq!(time_wait(plain()).tcp.state(), State::TimeWait);
}

/// smoltcp `test_fin_wait_2_close`; RFC 9293 section 3.10.4.
#[test]
fn fin_wait_2_close() {
    no_change_on_close(fin_wait_two(plain()), State::FinWaitTwo);
}

/// smoltcp `test_closing_ack_fin`; RFC 9293 section 3.10.7.4.
#[test]
fn closing_ack_fin() {
    let mut h = closing(plain());
    assert!(h.arrive(segment(PEER + 2, ISS + 2, flags::ACK, 65535, &[])));
    assert_eq!(h.tcp.state(), State::TimeWait);
    h.sent();
}

/// smoltcp `test_closing_close`; RFC 9293 section 3.10.4.
#[test]
fn closing_close() {
    no_change_on_close(closing(plain()), State::Closing);
}

/// smoltcp `test_time_wait_from_fin_wait_2_ack`; RFC 9293 section 3.10.7.4.
#[test]
fn time_wait_from_fin_wait_2_ack() {
    assert_eq!(time_wait(plain()).tcp.state(), State::TimeWait);
}

/// smoltcp `test_time_wait_from_closing_no_ack`; RFC 9293 section 3.10.7.4.
#[test]
fn time_wait_from_closing_no_ack() {
    let mut h = closing(plain());
    assert!(h.arrive(segment(PEER + 2, ISS + 2, flags::ACK, 65535, &[])));
    assert_eq!(h.tcp.state(), State::TimeWait);
    h.sent();
}

/// smoltcp `test_time_wait_close`; RFC 9293 section 3.10.4.
#[test]
fn time_wait_close() {
    no_change_on_close(time_wait(plain()), State::TimeWait);
}

/// smoltcp `test_time_wait_retransmit`; RFC 9293 sections 3.10.7.4 and 3.10.8.
#[test]
fn time_wait_retransmit() {
    let mut h = time_wait(plain());
    let deadline = h.tcp.wake_at().expect("TIME-WAIT deadline").0;
    h.advance(deadline / 2);
    h.sent();
    assert!(h.arrive(segment(
        PEER + 1,
        ISS + 2,
        flags::FIN | flags::ACK,
        65535,
        &[]
    )));
    packet(&mut h, flags::ACK, ISS + 2, PEER + 2);
    let restarted = h.tcp.wake_at().expect("restarted TIME-WAIT deadline").0;
    assert!(
        restarted >= h.now + deadline,
        "a full TIME-WAIT interval restarts"
    );
    h.advance(deadline - h.now);
    assert_eq!(h.tcp.state(), State::TimeWait);
    h.advance(restarted - h.now - 1);
    assert_eq!(h.tcp.state(), State::TimeWait);
    h.advance(1);
    assert_eq!(h.tcp.state(), State::Closed);
}

/// smoltcp `test_time_wait_timeout`; RFC 9293 sections 3.4.1 and 3.10.8.
#[test]
fn time_wait_timeout() {
    let mut h = time_wait(plain());
    let deadline = h.tcp.wake_at().expect("TIME-WAIT deadline").0;
    assert!(deadline > h.now);
    h.advance(deadline - 1);
    assert_eq!(h.tcp.state(), State::TimeWait);
    h.sent();
    h.advance(1);
    assert_eq!(h.tcp.state(), State::Closed);
    h.sent();
}

/// smoltcp `test_time_wait_no_window_update`; RFC 9293 section 3.10.7.4.
#[test]
fn time_wait_no_window_update() {
    let mut config = plain();
    config.receive_capacity = 8;
    let mut h = fin_wait_two(config);
    assert!(h.arrive(segment(
        PEER + 1,
        ISS + 2,
        flags::FIN | flags::ACK,
        65535,
        &[1, 2, 3, 4]
    )));
    assert_eq!(h.tcp.state(), State::TimeWait);
    let acknowledgments = h.sent();
    assert!(!acknowledgments.is_empty());
    for p in acknowledgments {
        assert_eq!(
            p.flags & (flags::ACK | flags::SYN | flags::FIN | flags::RST),
            flags::ACK
        );
        assert_eq!((p.seq, p.ack), (ISS + 2, PEER + 6));
    }
    assert_eq!(h.read(), &[1, 2, 3, 4]);
    assert!(h.arrive(segment(PEER + 6, ISS + 2, flags::ACK, 65535, b"later")));
    for p in h.sent() {
        assert_eq!(
            p.flags & (flags::ACK | flags::SYN | flags::FIN | flags::RST),
            flags::ACK
        );
        assert_eq!((p.seq, p.ack), (ISS + 2, PEER + 6));
    }
    assert_eq!(h.read(), &[1, 2, 3, 4], "no text is accepted beyond FIN");
    h.advance(0);
    assert!(h.sent().iter().all(|p| p.payload.is_empty()));
}

/// smoltcp `test_close_wait_ack`; RFC 9293 sections 3.6 and 3.10.7.4.
#[test]
fn close_wait_ack() {
    let mut h = close_wait(plain());
    write(&mut h, b"abcdef");
    stream(&h.sent(), ISS + 1, PEER + 2, b"abcdef");
    assert!(h.arrive(segment(PEER + 2, ISS + 7, flags::ACK, 65535, &[])));
    assert_eq!(h.tcp.in_flight(), 0);
    assert_eq!(h.tcp.state(), State::CloseWait);
    h.sent();
}

/// smoltcp `test_close_wait_close`; RFC 9293 section 3.10.4.
#[test]
fn close_wait_close() {
    assert_eq!(last_ack(plain()).tcp.state(), State::LastAck);
}

/// smoltcp `test_last_ack_fin_ack`; RFC 9293 section 3.10.7.4.
#[test]
fn last_ack_fin_ack() {
    let mut h = last_ack(plain());
    assert!(h.arrive(segment(PEER + 2, ISS + 2, flags::ACK, 65535, &[])));
    assert_eq!(h.tcp.state(), State::Closed);
    h.sent();
}

/// smoltcp `test_last_ack_ack_not_of_fin`; RFC 9293 section 3.10.7.4.
#[test]
fn last_ack_ack_not_of_fin() {
    let mut h = last_ack(plain());
    assert!(h.arrive(segment(PEER + 2, ISS + 1, flags::ACK, 65535, &[])));
    assert_eq!(h.tcp.state(), State::LastAck);
    assert_eq!(h.tcp.in_flight(), 1);
    assert!(h.arrive(segment(PEER + 2, ISS + 2, flags::ACK, 65535, &[])));
    assert_eq!(h.tcp.state(), State::Closed);
}

/// smoltcp `test_last_ack_duplicate_ack_challenge_ack`; RFC 9293 section 3.10.7.4.
#[test]
fn last_ack_duplicate_ack_challenge_ack() {
    let mut h = last_ack(plain());
    assert!(h.arrive(segment(PEER + 2, ISS + 1, flags::ACK, 65535, &[])));
    assert_eq!(h.tcp.state(), State::LastAck);
    assert_eq!(h.tcp.in_flight(), 1);
    for p in h.sent() {
        assert_eq!(
            p.flags & (flags::ACK | flags::SYN | flags::FIN | flags::RST),
            flags::ACK
        );
        assert_eq!((p.seq, p.ack), (ISS + 2, PEER + 2));
    }
    h.advance(h.tcp.rto());
    packet(&mut h, flags::FIN | flags::ACK, ISS + 1, PEER + 2);
    assert!(h.arrive(segment(PEER + 2, ISS + 2, flags::ACK, 65535, &[])));
    assert_eq!(h.tcp.state(), State::Closed);
}

/// smoltcp `test_last_ack_partial_ack_no_challenge_ack`; RFC 9293 section 3.10.7.4.
#[test]
fn last_ack_partial_ack_no_challenge_ack() {
    let mut h = close_wait(plain());
    write(&mut h, b"x");
    packet(&mut h, flags::ACK, ISS + 1, PEER + 2);
    assert!(h.command(Command::Close));
    packet(&mut h, flags::FIN | flags::ACK, ISS + 2, PEER + 2);
    assert!(h.arrive(segment(PEER + 2, ISS + 2, flags::ACK, 65535, &[])));
    assert_eq!(h.tcp.state(), State::LastAck);
    assert_eq!(h.tcp.in_flight(), 1);
    // An ACK inside SND.UNA..SND.NXT is acceptable: RFC 5961 section 5.2
    // sends a challenge ACK only for one outside that range, and this test
    // checks that none is sent.
    assert!(h.sent().is_empty());
}

/// smoltcp `test_last_ack_close`; RFC 9293 section 3.10.4.
#[test]
fn last_ack_close() {
    no_change_on_close(last_ack(plain()), State::LastAck);
}

/// smoltcp `test_remote_close`; RFC 9293 section 3.6.
#[test]
fn remote_close() {
    let mut h = last_ack(plain());
    assert!(h.arrive(segment(PEER + 2, ISS + 2, flags::ACK, 65535, &[])));
    assert_eq!(h.tcp.state(), State::Closed);
    h.sent();
}

/// smoltcp `test_local_close`; RFC 9293 section 3.6.
#[test]
fn local_close() {
    assert_eq!(time_wait(plain()).tcp.state(), State::TimeWait);
}

/// smoltcp `test_simultaneous_close`; RFC 9293 section 3.6.
#[test]
fn simultaneous_close() {
    let mut h = closing(plain());
    assert!(h.arrive(segment(PEER + 2, ISS + 2, flags::ACK, 65535, &[])));
    assert_eq!(h.tcp.state(), State::TimeWait);
    h.sent();
}

/// smoltcp `test_simultaneous_close_combined_fin_ack`; RFC 9293 section 3.6.
#[test]
fn simultaneous_close_combined_fin_ack() {
    let mut h = fin_wait_one(plain());
    assert!(h.arrive(segment(
        PEER + 1,
        ISS + 2,
        flags::FIN | flags::ACK,
        65535,
        &[]
    )));
    assert_eq!(h.tcp.state(), State::TimeWait);
    packet(&mut h, flags::ACK, ISS + 2, PEER + 2);
}

fn raced_close(bytes: &[u8]) {
    let mut h = established(plain());
    assert!(h.arrive(segment(PEER + 1, ISS + 1, flags::ACK, 0, &[])));
    if !bytes.is_empty() {
        write(&mut h, bytes);
    }
    assert!(h.command(Command::Close));
    assert_eq!(h.tcp.state(), State::FinWaitOne);
    assert!(
        h.sent().iter().all(|p| !has(p, flags::FIN)),
        "peer FIN must arrive before our FIN is sent"
    );
    assert!(h.arrive(segment(
        PEER + 1,
        ISS + 1,
        flags::FIN | flags::ACK,
        65535,
        &[]
    )));
    let out = h.sent();
    stream(&out, ISS + 1, PEER + 2, bytes);
    let fin_seq = ISS + 1 + bytes.len() as u32;
    assert!(
        out.iter()
            .any(|p| has(p, flags::FIN) && p.seq + p.payload.len() as u32 == fin_seq)
    );
    assert!(out.iter().any(|p| has(p, flags::ACK) && p.ack == PEER + 2));
    assert_eq!(h.tcp.state(), State::Closing);
    assert!(h.arrive(segment(PEER + 2, fin_seq + 1, flags::ACK, 65535, &[])));
    assert_eq!(h.tcp.state(), State::TimeWait);
    h.sent();
}

/// smoltcp `test_simultaneous_close_raced`; RFC 9293 section 3.6.
#[test]
fn simultaneous_close_raced() {
    raced_close(&[]);
}

/// smoltcp `test_simultaneous_close_raced_with_data`; RFC 9293 section 3.6.
#[test]
fn simultaneous_close_raced_with_data() {
    raced_close(b"abcdef");
}

fn user_timeout(mut h: Host, state: State) {
    let duration = 2000;
    assert!(h.command(Command::SetUserTimeout(duration)));
    h.told();
    h.advance(duration - 1);
    assert_eq!(h.tcp.state(), state);
    h.sent();
    h.advance(1);
    assert_eq!(h.tcp.state(), State::Closed);
    assert!(h.was_told(|n| matches!(n, Notice::Error(Error::Timeout))));
    assert_eq!(h.tcp.unsent(), 0);
    for p in h.sent() {
        assert_eq!(p.flags & (flags::SYN | flags::FIN | flags::RST), flags::RST);
        assert!(p.payload.is_empty());
        let local_next = match state {
            State::SynSent => Some(ISS + 1),
            State::Established => Some(ISS + 7),
            State::FinWaitOne | State::LastAck => Some(ISS + 2),
            _ => None,
        };
        if let Some(next) = local_next {
            assert_eq!(p.seq, next);
        }
    }
    assert!(
        h.tcp.wake_at().is_none(),
        "timeout cancels every protocol timer"
    );
    h.advance(duration * 2);
    assert!(
        h.sent().is_empty(),
        "discarded data and control bits are never retransmitted"
    );
}

/// smoltcp `test_listen_timeout`; RFC 9293 section 3.10.8.
#[test]
fn listen_timeout() {
    user_timeout(listening(plain()), State::Listen);
}

/// smoltcp `test_connect_timeout`; RFC 9293 section 3.10.8.
#[test]
fn connect_timeout() {
    user_timeout(syn_sent(plain()), State::SynSent);
}

/// smoltcp `test_established_timeout`; RFC 9293 section 3.10.8.
#[test]
fn established_timeout() {
    let mut h = established(plain());
    write(&mut h, b"abcdef");
    packet(&mut h, flags::ACK, ISS + 1, PEER + 1);
    h.advance(h.tcp.rto());
    let retransmission = packet(&mut h, flags::ACK, ISS + 1, PEER + 1);
    assert!(!retransmission.payload.is_empty());
    user_timeout(h, State::Established);
}

/// smoltcp `test_established_keep_alive_timeout`; RFC 9293 sections 3.8.4 and 3.10.8.
#[test]
fn established_keep_alive_timeout() {
    let mut h = established(plain());
    let idle = 1000;
    let interval = 700;
    let duration = idle * 3;
    assert!(h.command(Command::SetKeepAlive {
        on: true,
        idle,
        interval,
        limit: 2
    }));
    assert!(h.command(Command::SetUserTimeout(duration)));
    h.advance(idle);
    packet(&mut h, flags::ACK, ISS, PEER + 1);
    assert!(h.arrive(segment(PEER + 1, ISS + 1, flags::ACK, 65535, &[])));
    h.advance(idle - 1);
    assert!(h.sent().is_empty());
    h.advance(1);
    packet(&mut h, flags::ACK, ISS, PEER + 1);
    h.advance(duration - h.now);
    assert_eq!(h.tcp.state(), State::Closed);
    assert!(h.was_told(|n| matches!(n, Notice::Error(Error::Timeout))));
}

/// smoltcp `test_fin_wait_1_timeout`; RFC 9293 section 3.10.8.
#[test]
fn fin_wait_1_timeout() {
    user_timeout(fin_wait_one(plain()), State::FinWaitOne);
}

/// smoltcp `test_last_ack_timeout`; RFC 9293 section 3.10.8.
#[test]
fn last_ack_timeout() {
    user_timeout(last_ack(plain()), State::LastAck);
}

/// smoltcp `test_closed_timeout`; RFC 9293 sections 3.10.5 and 3.10.8.
#[test]
fn closed_timeout() {
    let mut h = established(plain());
    assert!(h.command(Command::SetUserTimeout(2000)));
    assert!(h.command(Command::Abort));
    let out = h.sent();
    assert_eq!(out.len(), 1);
    assert!(has(&out[0], flags::RST));
    h.told();
    h.advance(2000);
    assert_eq!(h.tcp.state(), State::Closed);
    assert!(h.sent().is_empty());
    assert!(!h.was_told(|n| matches!(n, Notice::Error(Error::Timeout))));
}

/// smoltcp `test_responds_to_keep_alive`; RFC 9293 sections 3.8.4 and 3.10.7.4.
#[test]
fn responds_to_keep_alive() {
    let mut h = established(plain());
    assert!(h.arrive(segment(PEER, ISS + 1, flags::ACK, 65535, &[])));
    packet(&mut h, flags::ACK, ISS + 1, PEER + 1);
    assert_eq!(h.tcp.state(), State::Established);
}

/// smoltcp `test_sends_keep_alive`; RFC 9293 section 3.8.4.
#[test]
fn sends_keep_alive() {
    let mut h = established(plain());
    h.advance(7200000);
    assert!(h.sent().is_empty(), "keep-alive defaults off");
    assert!(h.arrive(segment(PEER + 1, ISS + 1, flags::ACK, 65535, &[])));
    let idle = 1000;
    let interval = 600;
    assert!(h.command(Command::SetKeepAlive {
        on: true,
        idle,
        interval,
        limit: 2
    }));
    h.advance(idle - 1);
    assert!(h.sent().is_empty());
    h.advance(1);
    packet(&mut h, flags::ACK, ISS, PEER + 1);
    assert_eq!(
        h.tcp.in_flight(),
        0,
        "keep-alive consumes no new sequence space"
    );
    h.advance(interval / 2);
    assert!(h.sent().is_empty());
    assert!(h.arrive(segment(PEER + 1, ISS + 1, flags::ACK, 65535, &[])));
    h.advance(idle - 1);
    assert!(h.sent().is_empty());
    h.advance(1);
    packet(&mut h, flags::ACK, ISS, PEER + 1);
    h.advance(interval);
    packet(&mut h, flags::ACK, ISS, PEER + 1);
    assert_eq!(
        h.tcp.state(),
        State::Established,
        "one lost probe cannot kill the connection"
    );
    h.advance(interval);
    assert_eq!(h.tcp.state(), State::Closed);
    assert!(h.was_told(|n| matches!(n, Notice::Error(Error::Timeout))));
}

/// smoltcp `test_timer_retransmit`; RFC 6298 section 5.
#[test]
fn timer_retransmit() {
    let config = plain();
    let mut h = syn_sent(config);
    let rto = h.tcp.rto();
    assert!(rto >= config.initial_rto && rto >= 1000);
    h.advance(rto - 1);
    assert!(h.sent().is_empty());
    h.advance(1);
    packet(&mut h, flags::SYN, ISS, 0);
    assert!(h.arrive(segment(PEER, ISS + 1, flags::SYN | flags::ACK, 65535, &[])));
    packet(&mut h, flags::ACK, ISS + 1, PEER + 1);
    h.advance(h.tcp.rto());
    assert!(h.sent().is_empty(), "ACK cancels retransmission");
}

/// smoltcp `test_retransmit_exponential_backoff`; RFC 6298 sections 5.4 and 5.5.
#[test]
fn retransmit_exponential_backoff() {
    let mut h = established(plain());
    write(&mut h, b"abcdef");
    let initial = packet(&mut h, flags::ACK, ISS + 1, PEER + 1);
    assert!(!initial.payload.is_empty());
    let rto = h.tcp.rto();
    h.advance(rto - 1);
    assert!(h.sent().is_empty());
    h.advance(1);
    let first = packet(&mut h, flags::ACK, ISS + 1, PEER + 1);
    assert!(!first.payload.is_empty());
    assert!(text(&initial.payload).starts_with(&text(&first.payload)));
    assert_eq!(h.tcp.rto(), rto * 2);
    h.advance(2 * rto - 1);
    assert!(h.sent().is_empty());
    h.advance(1);
    let second = packet(&mut h, flags::ACK, ISS + 1, PEER + 1);
    assert!(!second.payload.is_empty());
    assert!(text(&initial.payload).starts_with(&text(&second.payload)));
    assert_eq!(h.tcp.rto(), rto * 4);
}

/// smoltcp `test_retransmit_fin`; RFC 6298 section 5 and RFC 9293 section 3.6.
#[test]
fn retransmit_fin() {
    let mut h = fin_wait_one(plain());
    let rto = h.tcp.rto();
    h.advance(rto - 1);
    assert!(h.sent().is_empty());
    h.advance(1);
    packet(&mut h, flags::FIN | flags::ACK, ISS + 1, PEER + 1);
    assert_eq!(h.tcp.state(), State::FinWaitOne);
}

/// smoltcp `test_retransmit_fin_wait`; RFC 6298 section 5 and RFC 9293 section 3.6.
#[test]
fn retransmit_fin_wait() {
    let mut h = closing(plain());
    let rto = h.tcp.rto();
    h.advance(rto - 1);
    assert!(h.sent().is_empty());
    h.advance(1);
    packet(&mut h, flags::FIN | flags::ACK, ISS + 1, PEER + 2);
    h.advance(2 * rto - 1);
    assert!(h.sent().is_empty());
    h.advance(1);
    packet(&mut h, flags::FIN | flags::ACK, ISS + 1, PEER + 2);
    assert_eq!(h.tcp.state(), State::Closing);
}

/// smoltcp `test_fin_wait_1_retransmit_reset_after_ack`; RFC 6298 section 5.3.
#[test]
fn fin_wait_1_retransmit_reset_after_ack() {
    let mut h = syn_sent(plain());
    assert!(h.arrive(segment(PEER, ISS + 1, flags::SYN | flags::ACK, 6, &[])));
    packet(&mut h, flags::ACK, ISS + 1, PEER + 1);
    write(&mut h, b"abcdef123456ABCDEF");
    assert!(h.command(Command::Close));
    stream(&h.sent(), ISS + 1, PEER + 1, b"abcdef");
    h.advance(10);
    assert!(h.arrive(segment(PEER + 1, ISS + 7, flags::ACK, 6, &[])));
    stream(&h.sent(), ISS + 7, PEER + 1, b"123456");
    h.advance(10);
    assert!(h.arrive(segment(PEER + 1, ISS + 13, flags::ACK, 7, &[])));
    let out = h.sent();
    stream(&out, ISS + 13, PEER + 1, b"ABCDEF");
    assert!(
        out.iter()
            .any(|p| has(p, flags::FIN) && p.seq + p.payload.len() as u32 == ISS + 19)
    );
    let rto = h.tcp.rto();
    h.advance(rto - 10);
    assert!(
        h.sent().is_empty(),
        "the earlier segment's retransmission deadline was cancelled"
    );
    assert_eq!(h.tcp.state(), State::FinWaitOne);
    h.advance(10);
    let out = h.sent();
    let retransmission = out
        .iter()
        .find(|p| !p.payload.is_empty())
        .expect("retransmit text");
    assert_eq!(
        (retransmission.seq, retransmission.ack),
        (ISS + 13, PEER + 1)
    );
    assert!(!retransmission.payload.is_empty());
    assert!(b"ABCDEF".starts_with(&text(&retransmission.payload)));
    for p in out {
        assert_eq!(p.flags & (flags::ACK | flags::SYN | flags::RST), flags::ACK);
        assert_eq!(p.ack, PEER + 1);
        if has(&p, flags::FIN) {
            assert_eq!(p.seq + p.payload.len() as u32, ISS + 19);
        }
    }
}

fn fin_delivery(mut h: Host, ack: u32, state: State) {
    assert!(h.arrive(segment(
        PEER + 1,
        ack,
        flags::FIN | flags::ACK,
        65535,
        b"abc"
    )));
    assert_eq!(h.tcp.state(), state);
    let local_next = if state == State::CloseWait {
        ISS + 1
    } else {
        ISS + 2
    };
    packet(&mut h, flags::ACK, local_next, PEER + 5);
    assert_eq!(h.read(), b"abc");
    let data = h
        .notices
        .iter()
        .position(|n| matches!(n, Notice::Data(_)))
        .expect("data delivered");
    let end = h
        .notices
        .iter()
        .position(|n| matches!(n, Notice::EndOfStream))
        .expect("end delivered");
    assert!(data < end, "FIN follows all preceding text");
}

/// smoltcp `test_rx_close_fin`; RFC 9293 sections 3.6 and 3.10.7.4.
#[test]
fn rx_close_fin() {
    fin_delivery(established(plain()), ISS + 1, State::CloseWait);
}

/// smoltcp `test_rx_close_fin_in_fin_wait_1`; RFC 9293 sections 3.6 and 3.10.7.4.
#[test]
fn rx_close_fin_in_fin_wait_1() {
    fin_delivery(fin_wait_one(plain()), ISS + 1, State::Closing);
}

/// smoltcp `test_rx_close_fin_in_fin_wait_2`; RFC 9293 sections 3.6 and 3.10.7.4.
#[test]
fn rx_close_fin_in_fin_wait_2() {
    fin_delivery(fin_wait_two(plain()), ISS + 2, State::TimeWait);
}

fn reset_with_hole(fin: bool) {
    let mut h = established(plain());
    assert!(h.arrive(segment(PEER + 1, ISS + 1, flags::ACK, 65535, b"abc")));
    packet(&mut h, flags::ACK, ISS + 1, PEER + 4);
    let bits = if fin {
        flags::ACK | flags::FIN
    } else {
        flags::ACK
    };
    assert!(h.arrive(segment(PEER + 7, ISS + 1, bits, 65535, b"ghi")));
    packet(&mut h, flags::ACK, ISS + 1, PEER + 4);
    assert_eq!(h.read(), b"abc");
    assert_eq!(h.tcp.state(), State::Established);
    assert!(!h.was_told(|n| matches!(n, Notice::EndOfStream)));
    assert!(h.arrive(segment(
        PEER + 10,
        ISS + 1,
        flags::RST | flags::ACK,
        65535,
        &[]
    )));
    packet(&mut h, flags::ACK, ISS + 1, PEER + 4);
    assert_eq!(
        h.tcp.state(),
        State::Established,
        "a reset above the hole is challenged"
    );
    assert!(h.arrive(segment(
        PEER + 4,
        ISS + 1,
        flags::RST | flags::ACK,
        65535,
        &[]
    )));
    assert_eq!(h.tcp.state(), State::Closed);
    assert!(h.sent().is_empty());
    assert!(h.was_told(|n| matches!(n, Notice::Reset)));
    assert!(!h.was_told(|n| matches!(n, Notice::EndOfStream)));
    assert_eq!(h.read(), b"abc", "text above the hole is never delivered");
}

/// smoltcp `test_rx_close_fin_with_hole`; RFC 9293 section 3.10.7.4 and RFC 5961 section 3.2.
#[test]
fn rx_close_fin_with_hole() {
    reset_with_hole(true);
}

/// smoltcp `test_rx_close_rst`; RFC 9293 section 3.10.7.4 and RFC 5961 section 3.2.
#[test]
fn rx_close_rst() {
    let mut h = established(plain());
    assert!(h.arrive(segment(PEER + 1, ISS + 1, flags::ACK, 65535, b"abc")));
    packet(&mut h, flags::ACK, ISS + 1, PEER + 4);
    assert!(h.arrive(segment(
        PEER + 4,
        ISS + 1,
        flags::RST | flags::ACK,
        65535,
        &[]
    )));
    assert_eq!(h.tcp.state(), State::Closed);
    assert!(h.sent().is_empty());
    assert_eq!(h.read(), b"abc");
    assert!(h.was_told(|n| matches!(n, Notice::Reset)));
    assert!(!h.was_told(|n| matches!(n, Notice::EndOfStream)));
}

/// smoltcp `test_rx_close_rst_with_hole`; RFC 9293 section 3.10.7.4 and RFC 5961 section 3.2.
#[test]
fn rx_close_rst_with_hole() {
    reset_with_hole(false);
}

fn delayed_config() -> Config {
    let mut config = plain();
    config.ack_delay = Some(100);
    config.timer_slack = 0;
    config.local_mss = 100;
    config
}

fn delayed_data() -> Host {
    let mut h = established(delayed_config());
    assert!(h.arrive(segment(PEER + 1, ISS + 1, flags::ACK, 65535, b"abc")));
    h
}

fn delayed_deadline(h: &mut Host, ack: u32) {
    let mut out = h.sent();
    h.advance(499);
    out.extend(h.sent());
    assert!(out.iter().any(|p| has(p, flags::ACK) && p.ack == ack));
    assert!(out.iter().all(|p| !has(p, flags::RST) && p.ack <= ack));
}

/// smoltcp `test_delayed_ack`; RFC 9293 section 3.8.6.3.
#[test]
fn delayed_ack() {
    let mut h = delayed_data();
    delayed_deadline(&mut h, PEER + 4);
}

/// smoltcp `test_delayed_ack_win`; RFC 9293 section 3.8.6.3.
#[test]
fn delayed_ack_win() {
    let mut h = delayed_data();
    assert_eq!(h.read(), b"abc");
    assert_eq!(h.tcp.ready(), 0, "the application received the queued text");
    delayed_deadline(&mut h, PEER + 4);
}

/// smoltcp `test_delayed_ack_reply`; RFC 9293 section 3.8.6.3.
#[test]
fn delayed_ack_reply() {
    let mut h = delayed_data();
    write(&mut h, b"xyz");
    let mut out = h.sent();
    h.advance(499);
    out.extend(h.sent());
    stream(&out, ISS + 1, PEER + 4, b"xyz");
    assert!(out.iter().any(|p| has(p, flags::ACK) && p.ack == PEER + 4));
}

fn delayed_fragments(chunks: &[usize]) {
    let config = delayed_config();
    let mut h = established(config);
    let mut received = 0;
    let mut acknowledged = 0;
    for len in chunks {
        let bytes = vec![0; *len];
        assert!(h.arrive(segment(
            PEER + 1 + received,
            ISS + 1,
            flags::ACK,
            65535,
            &bytes
        )));
        received += *len as u32;
        for p in h.sent() {
            assert_eq!(
                p.flags & (flags::ACK | flags::SYN | flags::FIN | flags::RST),
                flags::ACK
            );
            assert_eq!(p.seq, ISS + 1);
            assert!(p.ack >= PEER + 1 + acknowledged && p.ack <= PEER + 1 + received);
            acknowledged = p.ack - PEER - 1;
        }
        assert!(
            received - acknowledged < 2 * config.local_mss as u32,
            "ACK at least every two receiver MSS worth of data"
        );
    }
    if acknowledged < received {
        delayed_deadline(&mut h, PEER + 1 + received);
    }
    assert_eq!(h.read(), vec![0; received as usize]);
}

/// smoltcp `test_delayed_ack_every_rmss`; RFC 9293 section 3.8.6.3.
#[test]
fn delayed_ack_every_rmss() {
    let rmss = delayed_config().local_mss as usize;
    delayed_fragments(&[rmss - 1, 1, 1, rmss - 1]);
}

/// smoltcp `test_delayed_ack_every_rmss_or_more`; RFC 9293 section 3.8.6.3.
#[test]
fn delayed_ack_every_rmss_or_more() {
    let rmss = delayed_config().local_mss as usize;
    delayed_fragments(&[rmss, rmss, 1, 1]);
}

/// smoltcp `test_tsval_established_connection`; RFC 7323 sections 3.2 and 4.3.
#[test]
fn tsval_established_connection() {
    let mut config = plain();
    config.timestamps_enabled = true;
    let mut options = Options::absent();
    options.timestamps = Some(Timestamps {
        value: 100,
        echo: 0,
    });
    let mut h = active(config, ISS, PEER, options).host;
    h.advance(1);
    write(&mut h, b"abcdef");
    let first = packet(&mut h, flags::ACK, ISS + 1, PEER + 1);
    let first_ts = first.options.timestamps.expect("negotiated timestamps");
    assert_eq!(first_ts.echo, 100);
    let mut ack = segment(PEER + 1, ISS + 7, flags::ACK, 65535, &[]);
    ack.options.timestamps = Some(Timestamps {
        value: 500,
        echo: first_ts.value,
    });
    assert!(h.arrive(ack));
    assert_eq!(h.tcp.in_flight(), 0);
    h.advance(1);
    write(&mut h, b"foobar");
    let second = packet(&mut h, flags::ACK, ISS + 7, PEER + 1);
    let second_ts = second
        .options
        .timestamps
        .expect("timestamps remain negotiated");
    assert_eq!(second_ts.echo, 500);
    assert!(second_ts.value >= first_ts.value);
    assert!(h.arrive(segment(PEER + 1, ISS + 13, flags::ACK, 65535, &[])));
    assert_eq!(
        h.tcp.in_flight(),
        6,
        "a segment lacking negotiated timestamps is discarded"
    );
    let mut ack = segment(PEER + 1, ISS + 13, flags::ACK, 65535, &[]);
    ack.options.timestamps = Some(Timestamps {
        value: 600,
        echo: second_ts.value,
    });
    assert!(h.arrive(ack));
    assert_eq!(h.tcp.in_flight(), 0);
    assert_eq!(h.tcp.state(), State::Established);
    h.sent();
}

/// smoltcp `test_syn_sent_rst`: a closed peer's reset of our SYN has
/// SEQ zero and ACK ISS+1 (RFC 9293 sections 3.10.7.1 and 3.10.7.3).
#[test]
fn syn_sent_rst_ack_seq_zero() {
    let mut h = syn_sent(plain());
    assert!(h.arrive(segment(0, ISS + 1, flags::RST | flags::ACK, 0, &[])));
    assert_eq!(h.tcp.state(), State::Closed);
    assert!(h.was_told(|n| matches!(n, Notice::Reset)));
    assert!(h.sent().is_empty());
}

/// smoltcp `test_listen_sack_option`: SACK permission is directional;
/// reports require the peer's permission (RFC 2018 sections 2 and 4).
#[test]
fn listen_sack_option() {
    for offered in [false, true] {
        let mut h = listening(Config {
            sack_enabled: true,
            ..plain()
        });
        let mut syn = segment(PEER, 0, flags::SYN, 65535, &[]);
        syn.options.sack_permitted = offered;
        assert!(h.arrive(syn));
        packet(&mut h, flags::SYN | flags::ACK, ISS, PEER + 1);
        assert!(h.arrive(segment(PEER + 1, ISS + 1, flags::ACK, 65535, &[])));
        assert!(h.arrive(segment(PEER + 4, ISS + 1, flags::ACK, 65535, b"def")));
        let replies = h.sent();
        assert!(
            replies
                .iter()
                .any(|p| p.ack == PEER + 1 && has(p, flags::ACK))
        );
        assert!(replies.iter().all(|p| !p.options.sack_permitted));
        if !offered {
            assert!(replies.iter().all(|p| p.options.sack_len == 0));
        } else {
            assert!(replies.iter().any(|p| p.options.sack_len > 0));
        }
        assert!(h.read().is_empty());
    }
}

/// smoltcp `test_syn_sent_sack_option`: active-open SACK negotiation must
/// prohibit SACK reports when permission is absent (RFC 2018 section 2).
#[test]
fn syn_sent_sack_option() {
    for offered in [false, true] {
        let config = Config {
            sack_enabled: true,
            ..plain()
        };
        let mut h = Host::new(config, ISS);
        assert!(h.command(Command::ActiveOpen {
            broadcast_remote: false
        }));
        assert!(packet(&mut h, flags::SYN, ISS, 0).options.sack_permitted);
        let mut reply = segment(PEER, ISS + 1, flags::SYN | flags::ACK, 65535, &[]);
        reply.options.sack_permitted = offered;
        assert!(h.arrive(reply));
        assert_eq!(h.tcp.state(), State::Established);
        h.sent();
        assert!(h.arrive(segment(PEER + 4, ISS + 1, flags::ACK, 65535, b"def")));
        let replies = h.sent();
        assert!(
            replies
                .iter()
                .any(|p| p.ack == PEER + 1 && has(p, flags::ACK))
        );
        assert!(replies.iter().all(|p| !p.options.sack_permitted));
        if !offered {
            assert!(replies.iter().all(|p| p.options.sack_len == 0));
        } else {
            assert!(replies.iter().any(|p| p.options.sack_len > 0));
        }
        assert!(h.read().is_empty());
    }
}

fn syn_window_buffers(passive_open: bool) {
    for capacity in [64, 128, 1024, 65535, 65536] {
        let config = Config {
            receive_capacity: capacity,
            scale_enabled: true,
            offered_scale: 1,
            ..plain()
        };
        let mut h = Host::new(config, ISS);
        if passive_open {
            assert!(h.command(Command::PassiveOpen));
            let mut syn = segment(PEER, 0, flags::SYN, 12345, &[]);
            syn.options.window_scale = Some(2);
            assert!(h.arrive(syn));
        } else {
            assert!(h.command(Command::ActiveOpen {
                broadcast_remote: false
            }));
        }
        let syn = h.sent();
        let syn = syn.iter().find(|p| has(p, flags::SYN)).expect("SYN sent");
        assert_eq!(syn.seq, ISS);
        assert!(u64::from(syn.window) <= capacity);
        assert!(syn.window > 0);
        assert!(syn.options.window_scale.is_some_and(|s| s <= 14));
        if !passive_open {
            let mut reply = segment(PEER, ISS + 1, flags::SYN | flags::ACK, 12345, &[]);
            reply.options.window_scale = Some(2);
            assert!(h.arrive(reply));
            assert_eq!(h.tcp.snd_wnd(), 12345, "SYN window is unscaled");
        } else {
            assert!(h.arrive(segment(PEER + 1, ISS + 1, flags::ACK, 12345, &[])));
        }
        assert_eq!(h.tcp.state(), State::Established);
        h.sent();
        assert!(h.arrive(segment(PEER + 1, ISS + 1, flags::ACK, 1000, &[])));
        assert_eq!(h.tcp.snd_wnd(), 4000);
    }
}

/// smoltcp `test_listen_syn_win_scale_buffers`: buffer sizes do not scale
/// SYN windows; later windows use the negotiated shift (RFC 7323 section 2.2).
#[test]
fn listen_syn_win_scale_buffers() {
    syn_window_buffers(true);
}

/// smoltcp `test_syn_sent_win_scale_buffers`: active SYN windows are
/// unscaled at each supported buffer size (RFC 7323 section 2.2).
#[test]
fn syn_sent_win_scale_buffers() {
    syn_window_buffers(false);
}

/// smoltcp `test_connect_synack_tiny_mss_is_clamped`: honor even a tiny
/// peer MSS, without requiring smoltcp's clamp (RFC 9293 section 3.7.1).
#[test]
fn connect_synack_tiny_mss_is_clamped() {
    let mut h = active(
        Config {
            nagle: false,
            ..plain()
        },
        ISS,
        PEER,
        Options {
            mss: Some(10),
            ..Options::absent()
        },
    )
    .host;
    write(&mut h, b"abcdefghijklmnopqrst");
    let out = h.sent();
    assert!(out.iter().all(|p| p.payload.len() <= 10));
    assert_eq!(
        out.iter()
            .flat_map(|p| text(&p.payload))
            .collect::<Vec<_>>(),
        b"abcdefghijklmnopqrst"
    );
    assert_eq!(h.tcp.state(), State::Established);
}

/// smoltcp `test_connect_synack_zero_mss_is_ignored`: an anomalous MSS
/// option does not invalidate the SYN-ACK (RFC 9293 section 3.10.7.3).
#[test]
fn connect_synack_zero_mss_is_ignored() {
    let c = active(
        plain(),
        ISS,
        PEER,
        Options {
            mss: Some(0),
            ..Options::absent()
        },
    );
    assert_eq!(c.host.tcp.state(), State::Established);
    assert!(!c.host.was_told(|n| matches!(n, Notice::Reset)));
}

/// smoltcp `test_listen`: passive open reaches LISTEN (RFC 9293 section 3.10.1).
#[test]
fn listen() {
    let h = listening(plain());
    assert_eq!(h.tcp.state(), State::Listen);
    assert!(!h.was_told(|n| matches!(n, Notice::Established)));
}

/// smoltcp `test_three_way_handshake`: link two public engines through
/// the three-way handshake (RFC 9293 section 3.4).
#[test]
fn three_way_handshake() {
    let mut a = Host::new(plain(), ISS);
    let mut b = Host::new(plain(), PEER);
    assert!(b.command(Command::PassiveOpen));
    assert!(a.command(Command::ActiveOpen {
        broadcast_remote: false
    }));
    for p in a.sent() {
        assert!(b.arrive(p));
    }
    assert_eq!(b.tcp.state(), State::SynReceived);
    for p in b.sent() {
        assert!(a.arrive(p));
    }
    for p in a.sent() {
        assert!(b.arrive(p));
    }
    for h in [&a, &b] {
        assert_eq!(h.tcp.state(), State::Established);
        assert!(h.was_told(|n| matches!(n, Notice::Established)));
    }
}

fn mutual_close_with_data(combined: bool) {
    let mut h = established(Config {
        nagle: false,
        ..plain()
    });
    write(&mut h, b"abcdef");
    assert!(h.command(Command::Close));
    let out = h.sent();
    assert_eq!(
        out.iter()
            .flat_map(|p| text(&p.payload))
            .collect::<Vec<_>>(),
        b"abcdef"
    );
    assert!(
        out.iter()
            .any(|p| has(p, flags::FIN) && p.seq + p.payload.len() as u32 == ISS + 7)
    );
    if !combined {
        assert!(h.arrive(segment(PEER + 1, ISS + 8, flags::ACK, 65535, &[])));
        assert_eq!(h.tcp.state(), State::FinWaitTwo);
    }
    assert!(h.arrive(segment(
        PEER + 1,
        ISS + 8,
        flags::ACK | flags::FIN,
        65535,
        &[]
    )));
    assert_eq!(h.tcp.state(), State::TimeWait);
    assert!(h.was_told(|n| matches!(n, Notice::EndOfStream)));
    assert!(
        h.sent()
            .iter()
            .any(|p| has(p, flags::ACK) && p.ack == PEER + 2)
    );
}

/// smoltcp `test_mutual_close_with_data_1`: combined FIN-ACK closes after
/// the queued data's sequence space (RFC 9293 section 3.10.7.4).
#[test]
fn mutual_close_with_data_1() {
    mutual_close_with_data(true);
}

/// smoltcp `test_mutual_close_with_data_2`: separate ACK and FIN retain
/// the queued data's sequence space (RFC 9293 section 3.10.7.4).
#[test]
fn mutual_close_with_data_2() {
    mutual_close_with_data(false);
}

/// smoltcp `test_set_hop_limit`: configured and changed TTL reach IP
/// on the outgoing segments (RFC 9293 section 3.9.1.10).
#[test]
fn set_hop_limit() {
    let mut h = Host::new(Config { ttl: 42, ..plain() }, ISS);
    assert!(h.command(Command::ActiveOpen {
        broadcast_remote: false
    }));
    let syn = h.outgoing();
    assert!(
        syn.iter()
            .any(|p| has(&p.segment, flags::SYN) && p.ttl == 42)
    );
    assert!(syn.iter().all(|p| p.ttl == 42));
    assert!(h.command(Command::SetTtl(51)));
    h.advance(h.tcp.rto());
    let retransmit = h.outgoing();
    assert!(retransmit.iter().any(|p| has(&p.segment, flags::SYN)));
    assert!(retransmit.iter().all(|p| p.ttl == 51));
    assert!(h.command(Command::Abort));
    h.outgoing();
    assert_eq!(h.tcp.state(), State::Closed);
    assert!(h.command(Command::ActiveOpen {
        broadcast_remote: false
    }));
    let reopened = h.outgoing();
    assert!(reopened.iter().any(|p| has(&p.segment, flags::SYN)));
    assert!(reopened.iter().all(|p| p.ttl == 51));
}

fn timestamps_disabled(passive_open: bool, local: bool, remote: bool) {
    let config = Config {
        timestamps_enabled: local,
        nagle: false,
        ..plain()
    };
    let options = Options {
        timestamps: remote.then_some(Timestamps {
            value: 100,
            echo: 0,
        }),
        ..Options::absent()
    };
    let mut h = Host::new(config, ISS);
    if passive_open {
        assert!(h.command(Command::PassiveOpen));
        let mut syn = segment(PEER, 0, flags::SYN, 65535, &[]);
        syn.options = options;
        assert!(h.arrive(syn));
        assert!(h.sent().iter().all(|p| p.options.timestamps.is_none()));
        assert!(h.arrive(segment(PEER + 1, ISS + 1, flags::ACK, 65535, &[])));
    } else {
        assert!(h.command(Command::ActiveOpen {
            broadcast_remote: false
        }));
        assert!(
            h.sent()
                .iter()
                .all(|p| p.options.timestamps.is_some() == local)
        );
        let mut synack = segment(PEER, ISS + 1, flags::SYN | flags::ACK, 65535, &[]);
        synack.options = options;
        assert!(h.arrive(synack));
    }
    assert_eq!(h.tcp.state(), State::Established);
    let mut out = h.sent();
    write(&mut h, b"abcdef");
    out.extend(h.sent());
    assert!(out.iter().all(|p| p.options.timestamps.is_none()));
    assert_eq!(
        out.iter()
            .flat_map(|p| text(&p.payload))
            .collect::<Vec<_>>(),
        b"abcdef"
    );
    assert!(h.arrive(segment(PEER + 1, ISS + 7, flags::ACK, 65535, b"peer")));
    assert_eq!(h.tcp.in_flight(), 0);
    assert_eq!(h.read(), b"peer");
}

/// smoltcp `test_tsval_disabled_in_remote_client`: a SYN without TS
/// disables timestamps at the server (RFC 7323 section 3.2).
#[test]
fn tsval_disabled_in_remote_client() {
    timestamps_disabled(true, true, false);
}

/// smoltcp `test_tsval_disabled_in_local_server`: a disabled server does
/// not negotiate the client's TS offer (RFC 7323 section 3.2).
#[test]
fn tsval_disabled_in_local_server() {
    timestamps_disabled(true, false, true);
}

/// smoltcp `test_tsval_disabled_in_remote_server`: absence of TS in
/// SYN-ACK disables the client's timestamps (RFC 7323 section 3.2).
#[test]
fn tsval_disabled_in_remote_server() {
    timestamps_disabled(false, true, false);
}

/// smoltcp `test_tsval_disabled_in_local_client`: a client which did not
/// offer TS does not use unsolicited TS (RFC 7323 section 3.2).
#[test]
fn tsval_disabled_in_local_client() {
    timestamps_disabled(false, false, true);
}

/// smoltcp `test_rtt_estimator`: first and subsequent measured round trips
/// follow RFC 6298 section 2, with a one-second floor and configured ceiling;
/// expiration doubles the resulting RTO (section 5.5).
#[test]
fn rtt_estimator() {
    for (sample, granularity, initial) in [
        (200, 1, 1000),
        (2000, 1, 10000),
        (24000, 1, 60000),
        (2000, 8000, 10000),
    ] {
        let mut h = Host::new(
            Config {
                initial_rto: initial,
                granularity,
                nagle: false,
                ..plain()
            },
            ISS,
        );
        assert!(h.command(Command::ActiveOpen {
            broadcast_remote: false
        }));
        h.sent();
        h.advance(sample);
        assert!(h.arrive(segment(PEER, ISS + 1, flags::SYN | flags::ACK, 65535, &[])));
        h.sent();
        assert_eq!(
            h.tcp.rto(),
            (sample + granularity.max(2 * sample)).clamp(1000, 60000)
        );
        let mut variation_numerator = 2 * sample;
        let mut denominator = 1;
        for i in 0..4 {
            write(&mut h, b"abcdefgh");
            h.sent();
            h.advance(sample);
            // With identical samples, SRTT stays R and 4*RTTVAR is
            // exactly 2*R*(3/4)^n. Round only the final duration to ms.
            variation_numerator *= 3;
            denominator *= 4;
            assert!(h.arrive(segment(
                PEER + 1,
                ISS + 1 + (i + 1) * 8,
                flags::ACK,
                65535,
                &[]
            )));
            // RFC 6298 fixes the formula, not the arithmetic's rounding:
            // allow the exact value rounded either way to the millisecond.
            let low =
                (sample + granularity.max(variation_numerator / denominator)).clamp(1000, 60000);
            let high = (sample + granularity.max(variation_numerator.div_ceil(denominator)))
                .clamp(1000, 60000);
            assert!((low..=high).contains(&h.tcp.rto()));
        }
        write(&mut h, b"timeout");
        h.sent();
        let before = h.tcp.rto();
        h.advance(before);
        assert!(h.sent().iter().any(|p| !p.payload.is_empty()));
        assert_eq!(h.tcp.rto(), (2 * before).min(60000));
    }
}

/// smoltcp `test_bad_seq_syn_with_data_rate_limited`: an unexpected SYN
/// carrying text cannot inject data or reset the established connection;
/// challenge ACKs obey the configured quota (RFC 5961 sections 4.2 and 7).
#[test]
fn bad_seq_syn_with_data_rate_limited() {
    let mut h = established(Config {
        receive_capacity: 64,
        challenge_limit: 1,
        ..plain()
    });
    let syn = segment(
        PEER + 257,
        ISS + 1,
        flags::SYN | flags::ACK,
        65535,
        b"abcdef",
    );
    assert!(h.arrive(syn.clone()));
    let first = h.sent();
    assert!(
        first
            .iter()
            .any(|p| has(p, flags::ACK) && p.seq == ISS + 1 && p.ack == PEER + 1)
    );
    assert!(first.iter().all(|p| !has(p, flags::RST)));
    assert!(h.arrive(syn));
    assert!(h.sent().is_empty(), "challenge quota is exhausted");
    assert!(h.read().is_empty());
    assert_eq!(h.tcp.state(), State::Established);
    assert!(!h.was_told(|n| matches!(n, Notice::Reset)));
}

/// smoltcp `test_syn_paused_ack`: defer the SYN-ACK until application
/// acceptance, then finish the handshake (RFC 9293 sections 3.9.1.1 and
/// 3.10.7.2). Request/Accept exposes this engine's pending-open state;
/// ack_delay applies to data acknowledgments rather than this decision.
#[test]
fn syn_paused_ack() {
    let mut h = Host::new(plain(), ISS);
    assert!(h.command(Command::Request {
        syn: arrival(segment(PEER, 0, flags::SYN, 65535, &[]), false),
        wait: 1000,
    }));
    assert_eq!(h.tcp.state(), State::Pending);
    assert!(h.was_told(|n| matches!(n, Notice::Request)));
    assert!(h.sent().is_empty());
    h.advance(250);
    assert_eq!(h.tcp.state(), State::Pending);
    assert!(h.sent().is_empty());
    assert!(h.command(Command::Accept));
    assert_eq!(h.tcp.state(), State::SynReceived);
    let replies = h.sent();
    assert!(
        replies
            .iter()
            .any(|p| has(p, flags::SYN | flags::ACK) && p.seq == ISS && p.ack == PEER + 1)
    );
    assert!(replies.iter().all(|p| !has(p, flags::RST)));
    assert!(h.arrive(segment(PEER + 1, ISS + 1, flags::ACK, 65535, &[])));
    assert_eq!(h.tcp.state(), State::Established);
    assert!(h.was_told(|n| matches!(n, Notice::Established)));
}
