//! Receive scenarios ported from smoltcp 0.14's socket tests in
//! src/socket/tcp.rs. The application reads received text in place; one
//! that reads nothing (`Host::hold`) leaves it in the receive buffer, which
//! closes the window as it fills, and reading again makes receive space
//! available. Packet counts, notice boundaries,
//! exact positive windows and implementation-specific ACK schedules are omitted.

mod support;

use fictionet_engine_tcp::{Config, Options, Report, Segment, State, ToUser, UserCall, flags};
use support::*;

fn connected() -> Connected {
    active(plain(), 1000, 5000, Options::absent())
}

fn receive(c: &mut Connected, offset: u32, bits: u8, bytes: &[u8]) {
    assert!(c.host.arrive(segment(
        c.peer_next.wrapping_add(offset),
        c.iss.wrapping_add(1),
        flags::ACK | bits,
        65535,
        bytes,
    )));
}

/// The text received and not yet read, read where it lies.
fn unread(c: &Connected) -> Vec<u8> {
    let (first, second) = c.host.tcp.readable();
    [first, second].concat()
}

fn acked(packets: &[Segment<Buf>], seq: u32, ack: u32) {
    for p in packets.iter().filter(|p| has(p, flags::ACK)) {
        assert!(
            ack.wrapping_sub(p.ack) < (1 << 31),
            "an ACK must not advance beyond accepted contiguous sequence space"
        );
    }
    assert!(
        packets
            .iter()
            .any(|p| { has(p, flags::ACK) && !has(p, flags::RST) && p.seq == seq && p.ack == ack }),
        "an ACK must identify the next expected sequence number"
    );
}

fn acknowledged(c: &mut Connected, offset: u32, local_offset: u32) {
    acked(
        &c.host.sent(),
        c.iss.wrapping_add(local_offset),
        c.peer_next.wrapping_add(offset),
    );
}

fn zero_ack(c: &mut Connected) {
    let packets = c.host.sent();
    acked(&packets, c.iss + 1, c.peer_next);
    assert!(packets.iter().any(|p| {
        has(p, flags::ACK)
            && !has(p, flags::RST)
            && p.seq == c.iss + 1
            && p.ack == c.peer_next
            && p.window == 0
    }));
}

fn no_end(c: &Connected) {
    assert!(
        !c.host
            .was_told(|n| matches!(n, ToUser::Report(Report::ConnectionClosing)))
    );
}

fn ended(c: &Connected, bytes: &[u8], state: State) {
    assert_eq!(c.host.read(), bytes);
    assert_eq!(c.host.tcp.state(), state);
    assert_eq!(
        c.host.end_after,
        Some(bytes.len()),
        "text must precede end of stream"
    );
    let mut end = false;
    for notice in &c.host.notices {
        match notice {
            ToUser::Report(Report::ConnectionClosing) => {
                assert!(!end, "end of stream is delivered once");
                end = true;
            }
            ToUser::Report(Report::Aborted) => panic!("graceful close must not reset"),
            _ => {}
        }
    }
    assert!(end, "the FIN must signal end of stream");
}

fn right_edges(packets: &[Segment<Buf>], mut right: u32, shift: u8) -> u32 {
    for p in packets.iter().filter(|p| has(p, flags::ACK)) {
        let next = p.ack.wrapping_add((p.window as u32) << shift);
        assert!(
            next.wrapping_sub(right) < (1 << 31),
            "advertised right edge must not shrink"
        );
        right = next;
    }
    right
}

fn held() -> Connected {
    let mut config = plain();
    config.challenge_limit = 1;
    let mut c = active(with_receive(config, 6), 1000, 5000, Options::absent());
    c.host.hold(true);
    c.host.sent();
    receive(&mut c, 0, 0, b"abcdef");
    assert!(c.host.read().is_empty(), "the application reads nothing");
    assert_eq!(unread(&c), b"abcdef");
    c.peer_next = c.peer_next.wrapping_add(6);
    zero_ack(&mut c);
    assert_eq!(c.host.tcp.rcv_wnd(), 0, "accepted text exhausts the window");
    c.host.told();
    c
}

fn fin_wait(two: bool) -> Connected {
    let mut c = connected();
    assert!(c.host.command(UserCall::Close));
    assert_eq!(c.host.tcp.state(), State::FinWaitOne);
    assert!(c.host.sent().iter().any(|p| has(p, flags::FIN)));
    if two {
        assert!(
            c.host
                .arrive(segment(c.peer_next, c.iss + 2, flags::ACK, 65535, &[]))
        );
        assert_eq!(c.host.tcp.state(), State::FinWaitTwo);
        c.host.sent();
    }
    c.host.told();
    c
}

/// Receiving-peer counterpart of smoltcp `test_fin_with_data`: two octets
/// precede EOS and FIN consumes sequence space (RFC 9293 section 3.10.7.4,
/// seventh and eighth steps). The original tests transmission; its exact
/// packet construction and receive notice boundaries are not required.
#[test]
fn fin_with_data() {
    let mut c = connected();
    receive(&mut c, 0, flags::FIN, b"ab");
    ended(&c, b"ab", State::CloseWait);
    acknowledged(&mut c, 3, 1);
}

/// smoltcp `test_established_fin`: in-sequence FIN enters CLOSE-WAIT and
/// is acknowledged (RFC 9293 section 3.10.7.4, eighth step). Exact window
/// values and internal socket equality are implementation choices.
#[test]
fn established_fin() {
    let mut c = connected();
    receive(&mut c, 0, flags::FIN, &[]);
    ended(&c, b"", State::CloseWait);
    acknowledged(&mut c, 1, 1);
}

/// smoltcp `test_established_fin_after_missing`: hold FIN above a hole,
/// then process it after the missing text (RFC 9293 section 3.10.7.4,
/// seventh and eighth steps). Unlike the source's discarded FIN, the
/// retained segment completes graceful close; exact windows are omitted.
#[test]
fn established_fin_after_missing() {
    let mut c = connected();
    receive(&mut c, 6, flags::FIN, b"123456");
    assert_eq!(c.host.tcp.state(), State::Established);
    assert!(c.host.read().is_empty());
    no_end(&c);
    acknowledged(&mut c, 0, 1);
    receive(&mut c, 0, 0, b"abcdef");
    ended(&c, b"abcdef123456", State::CloseWait);
    acknowledged(&mut c, 13, 1);
}

/// smoltcp `test_established_recv`: accepted text is delivered in order
/// and cumulatively acknowledged (RFC 9293 section 3.10.7.4, seventh
/// step). Reading at once replaces dequeue; window size is free.
#[test]
fn established_recv() {
    let mut c = connected();
    receive(&mut c, 0, 0, b"abcdef");
    assert_eq!(c.host.read(), b"abcdef");
    no_end(&c);
    assert_eq!(c.host.tcp.state(), State::Established);
    acknowledged(&mut c, 6, 1);
}

/// smoltcp `test_established_sliding_window_recv`: scaled windows retain
/// a nonshrinking right edge while delivering text (RFC 7323 sections
/// 2.3 and 2.4; RFC 9293 section 3.10.7.4). The source's larger storage
/// and exact shifted window are unnecessary; scaling is negotiated here.
/// Four-byte-aligned text avoids the permitted rounding of a scaled edge.
#[test]
fn established_sliding_window_recv() {
    let mut config = plain();
    config.scale_enabled = true;
    config.offered_scale = 2;
    let mut options = Options::absent();
    options.window_scale = Some(0);
    let mut c = active(with_receive(config, 65536), 1000, 5000, options);
    c.host.hold(true);
    c.host.sent();
    let mut right = c.peer_next.wrapping_add(c.host.tcp.rcv_wnd() as u32);
    let bytes = b"abcdefghijklmn".repeat(100);
    for i in 0..3 {
        receive(&mut c, i * 1400, 0, &bytes);
        let packets = c.host.sent();
        acked(&packets, c.iss + 1, c.peer_next + (i + 1) * 1400);
        for p in packets.iter().filter(|p| has(p, flags::ACK)) {
            assert_eq!(p.window as u64, c.host.tcp.rcv_wnd() >> 2);
        }
        right = right_edges(&packets, right, 2);
    }
    assert_eq!(unread(&c), bytes.repeat(3));
    c.host.hold(false);
    assert_eq!(c.host.read(), bytes.repeat(3));
    no_end(&c);
}

/// smoltcp `test_psh_receive`: PSH does not change stream octets or
/// sequence accounting (RFC 9293 sections 3.9.1.2 and 3.10.7.4).
/// Delivery chunking, exact window and ACK packet count are unspecified.
#[test]
fn psh_receive() {
    let mut c = connected();
    receive(&mut c, 0, flags::PSH, b"abcdef");
    assert_eq!(c.host.read(), b"abcdef");
    acknowledged(&mut c, 6, 1);
    no_end(&c);
}

/// smoltcp `test_out_of_order`: a hole blocks delivery; overlapping
/// retransmission fills it without duplicate octets (RFC 9293 section
/// 3.10.7.4, first and seventh steps). Exact window values are omitted.
#[test]
fn out_of_order() {
    let mut c = connected();
    receive(&mut c, 3, 0, b"def");
    assert!(c.host.read().is_empty());
    acknowledged(&mut c, 0, 1);
    receive(&mut c, 0, 0, b"abcdef");
    assert_eq!(c.host.read(), b"abcdef");
    acknowledged(&mut c, 6, 1);
    no_end(&c);
}

/// smoltcp `test_buffer_wraparound_rx`: text spanning physical receive
/// storage wraps is delivered unchanged (RFC 9293 section 3.10.7.4,
/// seventh step). This engine indexes its 65536-byte ring by sequence;
/// the peer ISS puts the second write across that boundary. Exact
/// contiguous slices and the source's six-byte ring are omitted.
#[test]
fn buffer_wraparound_rx() {
    let mut c = active(plain(), 1000, 65529, Options::absent());
    receive(&mut c, 0, 0, b"abc");
    assert_eq!(c.host.read(), b"abc");
    acknowledged(&mut c, 3, 1);
    receive(&mut c, 3, 0, b"defghi");
    assert_eq!(c.host.read(), b"abcdefghi");
    acknowledged(&mut c, 9, 1);
    receive(&mut c, 3, 0, b"defghi");
    assert_eq!(c.host.read(), b"abcdefghi");
    acknowledged(&mut c, 9, 1);
}

/// smoltcp `test_established_sack_no_overflow_on_near_max_seqnumber`:
/// negotiated SACK handles a hole across sequence wrap (RFC 2018
/// sections 3 and 4; RFC 9293 section 3.4). With SACK negotiated and room
/// for the option, this engine reports the one out-of-order run in the
/// ACK the segment draws: the first block contains the run. Run twice: both
/// edges past the wrap, then a block that straddles zero (left > right on
/// the wire).
#[test]
fn established_sack_no_overflow_on_near_max_seqnumber() {
    sack_across_wrap(u32::MAX - 4);
    sack_across_wrap(u32::MAX - 15);
}

fn sack_across_wrap(peer_iss: u32) {
    let mut config = plain();
    config.sack_enabled = true;
    let mut options = Options::absent();
    options.sack_permitted = true;
    let mut c = active(config, 1000, peer_iss, options);
    receive(&mut c, 10, 0, b"AAAAAAAAAA");
    assert!(c.host.read().is_empty());
    let packets = c.host.sent();
    acked(&packets, c.iss + 1, c.peer_next);
    let reply = packets
        .iter()
        .find(|p| has(p, flags::ACK) && p.options.sack_len > 0)
        .expect("the out-of-order range must be reported");
    let block = reply.options.sack[0];
    let start = c.peer_next.wrapping_add(10);
    assert_eq!((block.left, block.right), (start, start.wrapping_add(10)));
    for block in &reply.options.sack[..reply.options.sack_len as usize] {
        let left = block.left.wrapping_sub(start);
        let right = block.right.wrapping_sub(start);
        assert!(
            left < right && right <= 10,
            "every reported octet was received above the hole"
        );
    }
    receive(&mut c, 0, 0, b"0123456789");
    assert_eq!(c.host.read(), b"0123456789AAAAAAAAAA");
    acknowledged(&mut c, 20, 1);
}

/// smoltcp `test_established_receive_partially_outside_window`: trim a
/// retransmitted prefix and deliver only new text (RFC 9293 section
/// 3.10.7.4, first and seventh steps). Owned delivery replaces recv;
/// exact notice boundaries and windows are omitted.
#[test]
fn established_receive_partially_outside_window() {
    let mut c = connected();
    receive(&mut c, 0, 0, b"abc");
    acknowledged(&mut c, 3, 1);
    receive(&mut c, 0, 0, b"abcdef");
    assert_eq!(c.host.read(), b"abcdef");
    acknowledged(&mut c, 6, 1);
    no_end(&c);
}

/// smoltcp `test_established_receive_partially_outside_window_fin`:
/// trimming an old prefix preserves the trailing FIN (RFC 9293 section
/// 3.10.7.4, first, seventh and eighth steps). Exact window and recv
/// chunk sizes are omitted; no octet may be delivered twice.
#[test]
fn established_receive_partially_outside_window_fin() {
    let mut c = connected();
    receive(&mut c, 0, 0, b"abc");
    acknowledged(&mut c, 3, 1);
    receive(&mut c, 0, flags::FIN, b"abcdef");
    ended(&c, b"abcdef", State::CloseWait);
    acknowledged(&mut c, 7, 1);
}

/// smoltcp `test_recv_out_of_recv_win`: clip text to the advertised
/// right edge (RFC 9293 section 3.10.7.4, first and seventh steps).
/// The application reads nothing, so the edge stays fixed;
/// the source's delayed ACK threshold and exact window are omitted.
#[test]
fn recv_out_of_recv_win() {
    let config = plain();
    let mut c = active(with_receive(config, 64), 1000, 5000, Options::absent());
    c.host.hold(true);
    c.host.sent();
    receive(&mut c, 0, flags::PSH, &[1; 32]);
    acknowledged(&mut c, 32, 1);
    receive(&mut c, 32, flags::PSH, &[2]);
    acknowledged(&mut c, 33, 1);
    receive(&mut c, 33, flags::PSH, &[3; 32]);
    let mut expected = vec![1; 32];
    expected.push(2);
    expected.extend_from_slice(&[3; 31]);
    assert_eq!(unread(&c), expected);
    acknowledged(&mut c, 64, 1);
    receive(&mut c, 64, 0, &[3]);
    assert_eq!(unread(&c), expected);
    acknowledged(&mut c, 64, 1);
    c.host.hold(false);
    assert_eq!(c.host.read(), expected);
}

/// smoltcp `test_established_bad_seq`: wholly unacceptable sequence
/// numbers do not advance the stream and draw an ACK (RFC 9293 section
/// 3.10.7.4, first step). The source's challenge rate-limit timing is
/// not required for ordinary out-of-window ACKs.
#[test]
fn established_bad_seq() {
    let config = plain();
    let mut c = active(with_receive(config, 64), 1000, 5000, Options::absent());
    receive(&mut c, 256, 0, &[]);
    assert_eq!(c.host.tcp.state(), State::Established);
    assert!(c.host.read().is_empty());
    acknowledged(&mut c, 0, 1);
    receive(&mut c, 0, 0, b"abc");
    assert_eq!(c.host.read(), b"abc");
    acknowledged(&mut c, 3, 1);
}

/// smoltcp `test_duplicate_seq_ack`: retransmitted text is acknowledged
/// without duplicate delivery (RFC 9293 section 3.10.7.4, first step).
/// Exact receive-buffer occupancy and window encoding are omitted.
#[test]
fn duplicate_seq_ack() {
    let mut c = connected();
    receive(&mut c, 0, 0, b"abcdef");
    acknowledged(&mut c, 6, 1);
    receive(&mut c, 0, 0, b"abcdef");
    assert_eq!(c.host.read(), b"abcdef");
    acknowledged(&mut c, 6, 1);
}

/// smoltcp `test_old_data_ack_not_rate_limited`: repeated old data draws
/// cumulative ACKs even at the same clock (RFC 9293 section 3.10.7.4,
/// first step). The source's chosen 100ms spacing and exact windows
/// are omitted; these ACKs are not challenge ACKs under RFC 5961.
#[test]
fn old_data_ack_not_rate_limited() {
    let mut config = plain();
    config.challenge_limit = 1;
    let mut c = active(config, 1000, 5000, Options::absent());
    receive(&mut c, 0, 0, b"abcdef");
    acknowledged(&mut c, 6, 1);
    for _ in 0..3 {
        receive(&mut c, 0, 0, b"abcdef");
        acknowledged(&mut c, 6, 1);
        assert_eq!(c.host.read(), b"abcdef");
    }
}

/// smoltcp `test_rx_close_fin`: receive text before reporting graceful
/// EOF (RFC 9293 sections 3.10.3 and 3.10.7.4, eighth step). Owned
/// notices replace recv return codes; exact notice splitting is omitted.
#[test]
fn rx_close_fin() {
    let mut c = connected();
    receive(&mut c, 0, flags::FIN, b"abc");
    ended(&c, b"abc", State::CloseWait);
    acknowledged(&mut c, 4, 1);
    receive(&mut c, 0, flags::FIN, b"abc");
    ended(&c, b"abc", State::CloseWait);
    acknowledged(&mut c, 4, 1);
}

/// smoltcp `test_rx_close_fin_with_hole`: FIN cannot signal EOF above
/// missing text (RFC 9293 section 3.10.7.4). The source's in-window
/// nonexact RST must challenge under RFC 5961 section 3.2, rather than
/// reset. Fill the hole afterward to check ordered graceful completion;
/// source-specific recv errors and exact windows are omitted.
#[test]
fn rx_close_fin_with_hole() {
    let mut c = connected();
    receive(&mut c, 0, 0, b"abc");
    acknowledged(&mut c, 3, 1);
    receive(&mut c, 6, flags::FIN, b"ghi");
    assert_eq!(c.host.read(), b"abc");
    assert_eq!(c.host.tcp.state(), State::Established);
    no_end(&c);
    acknowledged(&mut c, 3, 1);
    receive(&mut c, 9, flags::RST, &[]);
    assert_eq!(c.host.tcp.state(), State::Established);
    assert!(
        !c.host
            .was_told(|n| matches!(n, ToUser::Report(Report::Aborted)))
    );
    no_end(&c);
    acknowledged(&mut c, 3, 1);
    receive(&mut c, 3, 0, b"def");
    ended(&c, b"abcdefghi", State::CloseWait);
    acknowledged(&mut c, 10, 1);
}

/// smoltcp `test_rx_close_fin_in_fin_wait_1`: peer text and FIN remain
/// receivable after local close, entering CLOSING (RFC 9293 section
/// 3.10.7.4, seventh and eighth steps). Exact recv errors and window
/// values are omitted; EOS must follow the text.
#[test]
fn rx_close_fin_in_fin_wait_1() {
    let mut c = fin_wait(false);
    receive(&mut c, 0, flags::FIN, b"abc");
    ended(&c, b"abc", State::Closing);
    acknowledged(&mut c, 4, 2);
}

/// smoltcp `test_rx_close_fin_in_fin_wait_2`: a peer FIN after local FIN
/// acknowledgment enters TIME-WAIT after delivering text (RFC 9293
/// section 3.10.7.4). Exact recv boundaries and windows are omitted.
#[test]
fn rx_close_fin_in_fin_wait_2() {
    let mut c = fin_wait(true);
    assert!(c.host.arrive(segment(
        c.peer_next,
        c.iss + 2,
        flags::ACK | flags::FIN,
        65535,
        b"abc"
    )));
    ended(&c, b"abc", State::TimeWait);
    acknowledged(&mut c, 4, 2);
}

/// smoltcp `test_fin_wait_1_recv`: local FIN does not close reception
/// (RFC 9293 section 3.10.7.4, seventh step). Exact recv call boundaries
/// and ACK scheduling are omitted; cumulative progress is required.
#[test]
fn fin_wait_1_recv() {
    let mut c = fin_wait(false);
    receive(&mut c, 0, 0, b"abc");
    assert_eq!(c.host.tcp.state(), State::FinWaitOne);
    assert_eq!(c.host.read(), b"abc");
    no_end(&c);
    acknowledged(&mut c, 3, 2);
}

/// smoltcp `test_fin_wait_2_recv`: data remains receivable after local
/// FIN is acknowledged (RFC 9293 section 3.10.7.4, seventh step).
/// Exact receive slices and advertised window values are omitted.
#[test]
fn fin_wait_2_recv() {
    let mut c = fin_wait(true);
    assert!(
        c.host
            .arrive(segment(c.peer_next, c.iss + 2, flags::ACK, 65535, b"abc"))
    );
    assert_eq!(c.host.tcp.state(), State::FinWaitTwo);
    assert_eq!(c.host.read(), b"abc");
    no_end(&c);
    acknowledged(&mut c, 3, 2);
}

/// smoltcp `test_zero_window_ack`: data in a zero window is rejected
/// and ACKed (RFC 9293 sections 3.8.6.1 and 3.10.7.4, first step).
/// The application reads nothing, so six accepted octets consume
/// the window; exact ACK count is omitted.
#[test]
fn zero_window_ack() {
    let mut c = held();
    receive(&mut c, 0, 0, b"123456");
    assert!(c.host.read().is_empty());
    assert_eq!(c.host.tcp.state(), State::Established);
    zero_ack(&mut c);
    no_end(&c);
}

/// smoltcp `test_zero_window_ack_not_rate_limited`: zero-window probes
/// receive ACKs independent of the challenge quota (RFC 9293 sections
/// 3.8.6.1 and 3.10.7.4). The application reads nothing, so the receive
/// window does not grow; exact ACK timing and count are omitted.
#[test]
fn zero_window_ack_not_rate_limited() {
    let mut c = held();
    for _ in 0..3 {
        receive(&mut c, 0, 0, b"123456");
        zero_ack(&mut c);
        assert!(c.host.read().is_empty());
    }
    no_end(&c);
}

/// smoltcp `test_zero_window_fin`: RFC 9293 section 3.10.7.4's first
/// step rejects nonzero SEG.LEN at zero RCV.WND, including FIN. This
/// corrects the source's acceptance of FIN outside the window. Read the
/// text and retransmit to require eventual graceful close; exact
/// positive window values and packet counts are omitted.
#[test]
fn zero_window_fin() {
    let mut c = held();
    receive(&mut c, 0, flags::FIN, &[]);
    assert_eq!(c.host.tcp.state(), State::Established);
    no_end(&c);
    zero_ack(&mut c);
    c.host.hold(false);
    assert_eq!(c.host.read(), b"abcdef");
    c.host.told();
    c.host.sent();
    receive(&mut c, 0, flags::FIN, &[]);
    ended(&c, b"", State::CloseWait);
    acknowledged(&mut c, 1, 1);
}

/// smoltcp `test_zero_window_ack_on_window_growth`: making receive
/// space available advertises a usable window and allows progress
/// (RFC 9293 sections 3.8.6.1 and 3.8.6.2.2). Reading
/// the text makes the space; exact partial-read window increments
/// and the number of updates are implementation choices.
#[test]
fn zero_window_ack_on_window_growth() {
    let mut c = held();
    receive(&mut c, 0, 0, b"abcdef");
    zero_ack(&mut c);
    assert!(c.host.read().is_empty());
    c.host.hold(false);
    let packets = c.host.sent();
    acked(&packets, c.iss + 1, c.peer_next);
    assert!(packets.iter().any(|p| {
        has(p, flags::ACK) && p.seq == c.iss + 1 && p.ack == c.peer_next && p.window > 0
    }));
    right_edges(&packets, c.peer_next, 0);
    receive(&mut c, 0, 0, b"abcdef");
    assert_eq!(c.host.read(), b"abcdefabcdef");
    acknowledged(&mut c, 6, 1);
}

/// smoltcp `test_announce_window_after_read`: consuming text can grow
/// the window without shrinking its right edge (RFC 9293 sections
/// 3.8.6.2.2 and 3.10.7.4). The application first reads nothing,
/// then reads. Exact window increments and
/// internal last-window fields are omitted.
#[test]
fn announce_window_after_read() {
    let config = plain();
    let mut c = active(with_receive(config, 6), 1000, 5000, Options::absent());
    c.host.hold(true);
    c.host.sent();
    let mut right = c.peer_next + 6;
    receive(&mut c, 0, 0, b"abc");
    let packets = c.host.sent();
    acked(&packets, c.iss + 1, c.peer_next + 3);
    right = right_edges(&packets, right, 0);
    assert!(c.host.read().is_empty());
    assert_eq!(unread(&c), b"abc");
    c.host.hold(false);
    assert_eq!(c.host.read(), b"abc");
    let packets = c.host.sent();
    acked(&packets, c.iss + 1, c.peer_next + 3);
    let before_release = right;
    right = right_edges(&packets, right, 0);
    assert!(right.wrapping_sub(before_release) > 0);
    receive(&mut c, 6, 0, b"def");
    let packets = c.host.sent();
    acked(&packets, c.iss + 1, c.peer_next + 3);
    right = right_edges(&packets, right, 0);
    assert_eq!(c.host.read(), b"abc");
    receive(&mut c, 3, 0, b"abc");
    let packets = c.host.sent();
    acked(&packets, c.iss + 1, c.peer_next + 9);
    right_edges(&packets, right, 0);
    assert_eq!(c.host.read(), b"abcabcdef");
}

/// smoltcp `test_window_update_with_delay_ack`: receive-space release
/// and delayed ACK coexist without lost progress or a shrinking right
/// edge (RFC 9293 sections 3.8.6.2.2 and 3.8.6.3). Not reading, then
/// reading, replaces partial reads. Exact 5ms dispatch and partial
/// window-update thresholds are implementation choices and omitted.
#[test]
fn window_update_with_delay_ack() {
    let mut config = plain();
    config.ack_delay = Some(10);
    let mut c = active(with_receive(config, 6), 1000, 5000, Options::absent());
    c.host.hold(true);
    c.host.sent();
    receive(&mut c, 0, 0, b"abcdef");
    assert_eq!(unread(&c), b"abcdef");
    let mut packets = c.host.sent();
    c.host.hold(false);
    assert_eq!(c.host.read(), b"abcdef");
    packets.extend(c.host.sent());
    c.host.advance(499);
    packets.extend(c.host.sent());
    acked(&packets, c.iss + 1, c.peer_next + 6);
    let right = right_edges(&packets, c.peer_next + 6, 0);
    assert!(packets.iter().any(|p| {
        has(p, flags::ACK)
            && !has(p, flags::RST)
            && p.seq == c.iss + 1
            && p.ack == c.peer_next + 6
            && p.window > 0
    }));
    receive(&mut c, 6, 0, b"gh");
    let mut packets = c.host.sent();
    c.host.advance(499);
    packets.extend(c.host.sent());
    acked(&packets, c.iss + 1, c.peer_next + 8);
    right_edges(&packets, right, 0);
    assert_eq!(c.host.read(), b"abcdefgh");
}

/// smoltcp `test_close_wait_no_window_update`: after FIN, consuming text
/// cannot create more stream data or another EOS (RFC 9293 sections
/// 3.10.3 and 3.10.7.4). RFCs do not forbid window-only updates in
/// CLOSE-WAIT, so the source's zero-packet assertion is omitted; any
/// update must preserve cumulative ACK and the advertised right edge.
#[test]
fn close_wait_no_window_update() {
    let config: Config = plain();
    let mut c = active(with_receive(config, 8), 1000, 5000, Options::absent());
    c.host.hold(true);
    c.host.sent();
    receive(&mut c, 0, flags::FIN, &[1, 2, 3, 4]);
    assert_eq!(c.host.tcp.state(), State::CloseWait);
    assert_eq!(unread(&c), [1, 2, 3, 4]);
    no_end(&c);
    let packets = c.host.sent();
    acked(&packets, c.iss + 1, c.peer_next + 5);
    let mut right = right_edges(&packets, c.peer_next + 8, 0);
    c.host.hold(false);
    ended(&c, &[1, 2, 3, 4], State::CloseWait);
    let packets = c.host.sent();
    for p in &packets {
        if has(p, flags::ACK) {
            assert_eq!(p.ack, c.peer_next + 5);
        }
    }
    right = right_edges(&packets, right, 0);
    receive(&mut c, 5, 0, b"extra");
    ended(&c, &[1, 2, 3, 4], State::CloseWait);
    let packets = c.host.sent();
    for p in &packets {
        if has(p, flags::ACK) {
            assert_eq!(p.ack, c.peer_next + 5);
        }
    }
    right_edges(&packets, right, 0);
}

/// smoltcp `test_established_rfc2018_cases`: RFC 2018 sections 3, 4 and
/// 7's first-segment loss example. The first SACK block contains the
/// triggering segment and reports the growing contiguous queued run;
/// filling the hole delivers all octets in order.
#[test]
fn established_rfc2018_cases() {
    let mut c = active(
        with_receive(
            Config {
                sack_enabled: true,
                ..plain()
            },
            8000,
        ),
        1000,
        4999,
        Options {
            sack_permitted: true,
            ..Options::absent()
        },
    );
    let bytes: Vec<u8> = (0..4000).map(|i| (i % 251) as u8).collect();
    for offset in (500..4000).step_by(500) {
        receive(&mut c, offset as u32, 0, &bytes[offset..offset + 500]);
        assert!(c.host.read().is_empty());
        let packets = c.host.sent();
        acked(&packets, c.iss + 1, 5000);
        let sacks: Vec<_> = packets.iter().filter(|p| p.options.sack_len > 0).collect();
        assert!(!sacks.is_empty(), "report the received run above the hole");
        for p in sacks {
            let first = p.options.sack[0];
            assert_eq!(
                (first.left, first.right),
                (5500, 5000 + offset as u32 + 500)
            );
            for block in &p.options.sack[..p.options.sack_len as usize] {
                assert!(block.left >= 5500 && block.left < block.right);
                assert!(block.right <= 5000 + offset as u32 + 500);
            }
        }
    }
    receive(&mut c, 0, 0, &bytes[..500]);
    assert_eq!(c.host.read(), bytes);
    acknowledged(&mut c, 4000, 1);
    no_end(&c);
}
