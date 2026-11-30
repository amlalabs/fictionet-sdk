//! Urgent data more than 2^31 octets ahead of a segment (RFC 9293 3.8.5
//! MUST-31, RFC 7323 Appendix A): the row sends URG with the urgent field
//! 65535, while SND.UP - SEG.SEQ (mod 2^32) is at least 2^31, so SND.UP read
//! as a 32-bit sequence number is not ahead of SEG.SEQ (`lt32` is false).
//!
//! This is the run that shows the row emit's old local view false as typed:
//! `emitSendLocal` set `loc.sndUp` to SND.UP mod 2^32, and
//! `RowEmitMinimalStep.hurg_active` (`SendUrgentOk` for the segment) asks for
//! an `up` with `lt32 SEG.SEQ up` once the urgent end is 2^31 or more ahead.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

mod witness_common;

use witness_common::*;

#[test]
fn urgent_end_far_ahead_sets_urg_with_a_clamped_pointer() {
    // A send buffer that holds 2^31 + 4096 octets; the pages are never
    // touched (the octets are committed, not written).
    let bytes = (1usize << 31) + 4096;
    let o = Opts {
        bytes,
        ..Opts::PLAIN
    };
    let (mut a, _b) = pair(o, 11);
    let una = a.rows[0].incarnation.send.una;
    let count = (1usize << 31) + 100;
    a.rows[0].send_written_urgent(count, true).unwrap();
    let up = a.rows[0].incarnation.send_cold.urgent;
    assert!(a.rows[0].incarnation.send_cold.urgent_active);
    assert_eq!(up, una + count as u64, "SND.UP is the end of the queue");
    let got = drain(&mut a, 2);
    let first = got.first().expect("a text segment goes");
    let seq = seq_of(first);
    assert_eq!(
        seq as u64,
        una % (1 << 32),
        "the first segment starts at SND.UNA"
    );
    assert!(flags_of(first) & F_URG != 0, "URG is set");
    let urgent_field = u16::from_be_bytes([first[18], first[19]]);
    assert_eq!(
        urgent_field, 65535,
        "the pointer is clamped (RFC 7323 Appendix A)"
    );
    let ahead = (up as u32).wrapping_sub(seq);
    assert!(
        ahead >= 1 << 31,
        "SND.UP mod 2^32 is not ahead of SEG.SEQ in 32-bit serial order"
    );
}
