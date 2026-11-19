//! Send scenarios from smoltcp 0.14.0's socket tests. Checks concern RFC
//! behavior rather than smoltcp's packetization or initial window choices.

mod support;

use fictionet_engine_tcp::{
    Command, Config, Error, Notice, Options, SackBlock, Segment, State, flags,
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
    assert!(c.host.command(Command::Write {
        data: octets(bytes),
        urgent: false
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
    assert_eq!(data(&out), b"abcdef");
    assert_eq!(out[0].seq, 100);
}

/// smoltcp `test_retransmit_exponential_backoff`: timeout retransmits the
/// head and doubles RTO (RFC 6298 sections 5.4 through 5.6).
#[test]
fn retransmission_backs_off() {
    let mut c = connected(1460, false);
    write(&mut c, b"abcdef");
    let rto = c.host.tcp.rto();
    c.host.advance(rto);
    assert_eq!(data(&c.host.sent()), b"abcdef");
    assert_eq!(c.host.tcp.rto(), 2 * rto);
    c.host.advance(2 * rto - 1);
    assert!(data(&c.host.sent()).is_empty());
    c.host.advance(1);
    assert_eq!(data(&c.host.sent()), b"abcdef");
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
    assert_eq!(out[0].seq, 106);
    assert_eq!(data(&out), b"012345");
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
    assert_eq!(out[0].seq, 106);
    assert_eq!(data(&out), b"012345");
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

/// The same run with equation (3) (`byte_counting: false`, the default):
/// RFC 5681 section 3.1 lets a TCP use equation (3) on every ACK of new
/// data ("Another common formula that a TCP MAY use"), and under ACK
/// division it grows more than one SMSS per window. The section's "MUST NOT
/// be increased by more than SMSS bytes per RTT" is stated for the byte
/// counting method; section 5 RECOMMENDS byte counting against ACK division.
#[test]
#[ignore = "(c) RFC 5681 section 3.1 permits equation (3) (MAY), which exceeds one SMSS per window under ACK division; byte_counting: true gives the RECOMMENDED bound (byte_counting_bounds_growth_per_window)"]
fn equation_three_bounds_growth_per_window() {
    let (window, after) = divided_acks(false);
    assert!(
        after <= window + 1000,
        "cwnd grew from {window} to {after} within one window of divided ACKs"
    );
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

/// smoltcp `test_fast_retransmit_after_triple_duplicate_ack`, extended to
/// NewReno partial ACKs (RFC 6582 section 3 step 3). The engine implements
/// Reno's full recovery exit on any new ACK; RFC 5681 permits that choice.
#[test]
#[ignore = "(c) a smoltcp choice the RFC permits: Reno exits on a partial ACK; NewReno is an alternative, RFC 5681 section 3.2 and RFC 6582 section 3"]
fn newreno_partial_ack_retransmits_next_hole() {
    let mut c = connected(1000, false);
    write(&mut c, &[7; 4000]);
    for _ in 0..3 {
        ack(&mut c, 100, 65535);
    }
    let out = ack(&mut c, 1100, 65535);
    assert!(out.iter().any(|p| p.seq == 1100 && !p.payload.is_empty()));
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
        Config {
            send_capacity: 1000,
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
    for i in 0..20 {
        let bytes: Vec<u8> = (0..1000).map(|j| ((i + j) % 251) as u8).collect();
        assert_eq!(data(&write(&mut c, &bytes)), bytes);
        ack(&mut c, 100 + (i + 1) * 1000, 65535);
        assert_eq!(c.host.tcp.in_flight(), 0);
    }
    assert!(
        !c.host
            .was_told(|n| matches!(n, Notice::Error(Error::Resources)))
    );
}

/// smoltcp `test_zero_window_ack` and `test_zero_window_ack_on_window_growth`:
/// actual probes and their ACKs must keep the connection open past R2
/// (RFC 9293 section 3.8.6.1). This engine chooses one-octet probes at
/// SND.NXT; the RFC permits larger probes. Count only post-write traffic.
#[test]
fn zero_window_probes_survive_retry_horizon_then_deliver() {
    let mut a = Host::new(plain(), 99);
    let mut b = Host::new(
        Config {
            hold_window: true,
            ..plain()
        },
        5000,
    );
    assert!(b.command(Command::PassiveOpen));
    assert!(a.command(Command::ActiveOpen {
        broadcast_remote: false
    }));
    for p in a.sent() {
        assert!(b.arrive(p));
    }
    let syn_ack = b.sent();
    let syn_ack = syn_ack
        .iter()
        .find(|p| has(p, flags::SYN | flags::ACK))
        .unwrap();
    assert_eq!(syn_ack.window, 0);
    let seq = syn_ack.ack;
    assert!(a.arrive(syn_ack.clone()));
    for p in a.sent() {
        assert!(b.arrive(p));
    }
    assert_eq!(a.tcp.snd_wnd(), 0);
    assert_eq!(a.tcp.state(), State::Established);
    assert_eq!(b.tcp.state(), State::Established);
    a.told();
    b.told();
    b.sent();
    let bytes: Vec<u8> = (0..3000).map(|i| (i % 251) as u8).collect();
    assert!(a.command(Command::Write {
        data: octets(&bytes),
        urgent: false
    }));
    let mut probes = 0;
    let mut answers = 0;
    for _ in 0..600 {
        a.advance(1000);
        b.advance(1000);
        for p in a.sent() {
            if p.seq == seq && text(&p.payload) == bytes[..1] {
                probes += 1;
            }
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
        "the first unsent octet is probed and retransmitted"
    );
    assert!(answers >= 2, "the closed receiver answers the probes");
    assert!(b.read().is_empty());
    assert_eq!(a.tcp.state(), State::Established);
    assert_eq!(b.tcp.state(), State::Established);
    assert!(b.command(Command::HoldWindow(false)));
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

/// smoltcp `test_fast_retransmit_after_triple_duplicate_ack`, with incoming
/// SACK (RFC 2018 section 5; RFC 6675 section 2). Two adjacent blocks and
/// their union carry identical coverage. A SACK-based loss detector must
/// not count the union as fresh information. This engine keeps a scoreboard
/// for limited transmit but still uses RFC 5681 section 2's ordinary ACK
/// counting for Reno; that RFC permits this alternative. Its retransmitter
/// does not skip SACKed octets, so no skip assertion is made (RFC 2018
/// section 5 allows other retransmission strategies and reneging on RTO).
#[test]
#[ignore = "(c) a smoltcp choice the RFC permits: ordinary Reno duplicate ACK counting is permitted by RFC 5681 section 2; RFC 6675 section 2 defines a different SACK recovery algorithm"]
fn equivalent_sack_coverage_is_not_a_fresh_loss_event() {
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
    assert_eq!(data(&write(&mut c, b"abcde")), b"abcde");
    let mut report = |blocks: &[(u32, u32)]| {
        let mut p = segment(c.peer_next, 100, flags::ACK, 65535, &[]);
        for (i, &(left, right)) in blocks.iter().enumerate() {
            p.options.sack[i] = SackBlock { left, right };
        }
        p.options.sack_len = blocks.len() as u8;
        assert!(c.host.arrive(p));
        c.host.sent()
    };
    assert!(data(&report(&[(101, 102)])).is_empty());
    assert!(data(&report(&[(101, 103), (103, 105)])).is_empty());
    // Only two ACKs carried previously un-SACKed octets. The union report
    // itself must not turn those two fresh reports into a third loss event.
    assert!(data(&report(&[(101, 105)])).is_empty());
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
    assert_eq!(out[0].seq, 100);
    assert_eq!(data(&out), b"abcde");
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

/// Astra 21:07 must-fix 3: a sender using SACK (it offered SACK-permitted,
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
