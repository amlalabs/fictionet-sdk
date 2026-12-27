//! Subflow coordinates (RFC 8684 §3.3.1: the subflow sequence number is
//! "relative to the start of the subflow") from TCP's arrivals and
//! counters, against RFC 9293 sequence arithmetic and RFC 7323 window
//! scaling, across the 32-bit wrap.

use crate::support;

use fictionet_engine_mptcp::subflow::{Counters, Frame, progress, project};
use fictionet_proto_tcp::tcp::flags;
use support::{Rng, tcp_header, tcp_header_bytes};

const CYCLE: u64 = 1 << 32;
const HALF: u64 = 1 << 31;

/// A lifted frame: initial numbers anywhere, shifted by whole cycles.
fn frame(irs: u64, iss: u64, received: u64, sent: u64, scale: u8) -> Frame {
    Frame {
        irs,
        iss,
        receive_next: irs + received,
        send_next: iss + sent,
        send_scale: scale,
    }
}

/// RFC 9293 §3.4: an accepted segment's sequence number lies within the
/// window around RCV.NXT, and its acknowledgment around SND.NXT, both well
/// inside half the sequence space. Its relative position is then the unique
/// value with those low 32 bits nearest the expected one.
#[test]
fn accepted_arrivals_project_to_their_relative_positions() {
    let mut rng = Rng::new(9293);
    for round in 0..200_000u32 {
        // Initial numbers near the wire wrap in a third of the rounds.
        let near_wrap = |rng: &mut Rng| {
            let cycles = rng.below(4) * CYCLE;
            cycles + CYCLE - 1 - rng.below(1 << 16)
        };
        let irs = if round % 3 == 0 {
            near_wrap(&mut rng)
        } else {
            rng.below(1 << 40)
        };
        let iss = if round % 3 == 1 {
            near_wrap(&mut rng)
        } else {
            rng.below(1 << 40)
        };
        let received = rng.range(1, 1 << 34);
        let sent = rng.range(1, 1 << 34);
        let scale = rng.below(16) as u8;
        let frame = frame(irs, iss, received, sent, scale);
        // Within (RCV.NXT - 2^30, RCV.NXT + 2^30), and not before the SYN.
        let reach = 1u64 << 30;
        let seq_rel = (received + rng.below(2 * reach)).saturating_sub(reach);
        let ack_rel = (sent + rng.below(2 * reach)).saturating_sub(reach);
        let urgent = rng.flip();
        let raw_window = rng.next() as u16;
        let urgent_pointer = rng.next() as u16;
        let mut bytes = tcp_header_bytes(
            (irs + seq_rel) as u32,
            (iss + ack_rel) as u32,
            flags::ACK | if urgent { flags::URG } else { 0 },
            raw_window,
        );
        bytes[18..20].copy_from_slice(&urgent_pointer.to_be_bytes());
        let out = project(&frame, &tcp_header(&bytes));
        assert_eq!(out.seq, u128::from(seq_rel), "round {round}");
        assert_eq!(out.sub_ack, u128::from(ack_rel), "round {round}");
        // RFC 7323 §2.3: the shift is capped at 14 ("MUST use 14 instead
        // of the specified value"), and a non-SYN window is shifted.
        assert_eq!(out.window, u32::from(raw_window) << scale.min(14));
        // RFC 9293 §3.1: the urgent pointer is an offset from the segment's
        // sequence number to the octet after the urgent data.
        let want_urgent = urgent.then(|| u128::from(seq_rel) + u128::from(urgent_pointer));
        assert_eq!(out.urgent, want_urgent);
    }
}

/// RFC 7323 §2.2: "The window field in a segment where the SYN bit is set
/// ... MUST NOT be scaled." The opening SYN sits at relative position 0,
/// whatever the frame's receive point says (it is the SYN's own number).
#[test]
fn syn_is_unscaled_and_at_the_origin() {
    let mut rng = Rng::new(7323);
    for _ in 0..50_000 {
        let irs = rng.below(1 << 40);
        let iss = rng.below(1 << 40);
        let scale = rng.below(15) as u8;
        let frame = Frame {
            irs,
            iss,
            receive_next: irs,
            send_next: iss + 1,
            send_scale: scale,
        };
        let window = rng.next() as u16;
        let bytes = tcp_header_bytes(
            irs as u32,
            (iss + 1) as u32,
            flags::SYN | flags::ACK,
            window,
        );
        let out = project(&frame, &tcp_header(&bytes));
        assert_eq!(out.seq, 0);
        assert_eq!(out.sub_ack, 1);
        assert_eq!(out.window, u32::from(window));
    }
}

/// mptcp_connect.sh moves several megabytes per subflow; with initial
/// numbers near the wrap every transfer crosses it. A long in-order
/// transfer projects each segment to its offset, and the counters after
/// each one project to the bytes received and acknowledged.
#[test]
fn long_transfer_across_several_wraps() {
    let mut rng = Rng::new(8684);
    let irs = CYCLE - 700;
    let iss = 3 * CYCLE - 1300;
    let mut received = 1u64;
    let mut sent = 1u64;
    let mut acked = 1u64;
    let end = 3 * CYCLE + 12_345;
    while received < end {
        let len = rng.range(1, 65_535);
        let frame = Frame {
            irs,
            iss,
            receive_next: irs + received,
            send_next: iss + sent,
            send_scale: 7,
        };
        sent += rng.below(1 << 20);
        acked = (acked + rng.below(1 << 20)).min(sent);
        let bytes = tcp_header_bytes(
            (irs + received) as u32,
            (iss + acked) as u32,
            flags::ACK,
            512,
        );
        let out = project(&frame, &tcp_header(&bytes));
        assert_eq!(out.seq, u128::from(received));
        assert_eq!(out.sub_ack, u128::from(acked));
        received += len;
        let after = progress(
            irs,
            &Counters {
                iss,
                send_una: iss + acked,
                receive_next: irs + received,
                send_window: 512 << 7,
            },
        );
        assert_eq!(after.acknowledged, acked);
        assert_eq!(after.receive_next, received);
        assert_eq!(after.send_window, 512 << 7);
        // Skip ahead, as if many segments arrived, so the run crosses the
        // wire wrap three times in a few thousand steps.
        received += rng.below(1 << 24);
    }
}

/// A retransmitted (old) segment and one ahead of the receive point, each
/// within half a cycle, land on their own positions, not a cycle away.
#[test]
fn old_and_early_segments_keep_their_epoch() {
    let mut rng = Rng::new(1982);
    for _ in 0..100_000 {
        let irs = rng.below(1 << 40);
        let received = rng.range(HALF, 1 << 36);
        let back = rng.below(HALF - 1);
        let ahead = rng.below(HALF - 1);
        for rel in [received - back, received + ahead] {
            let frame = Frame {
                irs,
                iss: 0,
                receive_next: irs + received,
                send_next: 1,
                send_scale: 0,
            };
            let bytes = tcp_header_bytes((irs + rel) as u32, 1, flags::ACK, 1);
            assert_eq!(project(&frame, &tcp_header(&bytes)).seq, u128::from(rel));
        }
    }
}
