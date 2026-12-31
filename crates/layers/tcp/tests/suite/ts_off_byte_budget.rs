//! An active open offers Timestamps on its SYN; the peer's SYN,ACK has none,
//! so the agreement turns them off (RFC 7323 section 3.2). With Timestamps
//! off the row keeps no per-millisecond byte budget, so 2^31 or more payload
//! octets can go in one millisecond while the log already holds a sent
//! segment with a TSopt (the SYN).
//!
//! This is the run for `RowEmitMinimalStep.hts_clock`: its premise reads every
//! sent segment of the log (the SYN's TSopt makes it true), and `TsClockOk`
//! asks `bytesSent 0 < 2^31` (here everything goes at time 0).
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use crate::common;
use crate::common::Opens;

use common::*;
use fictionet_layer_tcp::{Bound, Ends, Stamps, State, Syns};

#[test]
fn ts_off_after_ts_syn_sends_past_the_byte_budget_in_one_ms() {
    let bytes = 1usize << 22;
    let mut a = made(bytes, 3);
    let mut b = made(bytes, 4);
    b.listen(0, 80, Bound::Any).unwrap();
    b.rows[0].set_timestamps(false);
    let ends = Ends {
        network: A_TO_B,
        local_port: 10000,
        remote_port: 80,
    };
    a.connect(0, ends, 0).unwrap();
    a.rows[0].set_timestamps(true);
    // The SYN carries a Timestamps option (kind 8).
    let syn = drain(&mut a, 0);
    assert_eq!(syn.len(), 1);
    let s = &syn[0];
    assert!(flags_of(s) & F_SYN != 0);
    let opts = &s[20..header_len(s)];
    let mut i = 0;
    let mut has_ts = false;
    while i < opts.len() {
        match opts[i] {
            0 => break,
            1 => i += 1,
            k => {
                if k == 8 {
                    has_ts = true;
                }
                i += opts[i + 1] as usize;
            }
        }
    }
    assert!(has_ts, "the SYN offers Timestamps");
    let _ = b.take(&A_TO_B, s, Syns::Taken, 0, 0, 0);
    settle(&mut a, &mut b, 0);
    assert_eq!(a.rows[0].incarnation.state, State::Established);
    assert!(matches!(a.rows[0].incarnation.agreed.stamps, Stamps::Off));
    a.rows[0].set_nagle(false);
    // Everything at time 0: push 2^31 + 2^20 octets through.
    let goal: u64 = (1u64 << 31) + (1 << 20);
    let start = a.rows[0].incarnation.send.una;
    let mut out = vec![0u8; 70000];
    let mut queued: u64 = 0;
    let mut payload: u64 = 0;
    while a.rows[0].incarnation.send.una - start < goal {
        let room = a.rows[0].send_buffer.room() as u64;
        let n = room.min(goal - queued);
        if n > 0 {
            row_send_written(&mut a, 0, n as usize).unwrap();
            queued += n;
        }
        while let Some((w, _)) = pull(&mut a, &mut out, 0) {
            payload += text_len(&out[..w]) as u64;
            let _ = b.take(&A_TO_B, &out[..w], Syns::Taken, 0, 0, 0);
        }
        let have = b.rows[0].recv_buffer.len;
        if have > 0 {
            row_receive(&mut b, 0, have).unwrap();
        }
        while let Some((w, _)) = pull(&mut b, &mut out, 0) {
            let _ = a.take(&B_TO_A, &out[..w], Syns::Taken, 0, 0, 0);
        }
    }
    assert!(
        payload >= 1u64 << 31,
        "2^31 or more payload octets went at time 0 with Timestamps off: {payload}"
    );
}
