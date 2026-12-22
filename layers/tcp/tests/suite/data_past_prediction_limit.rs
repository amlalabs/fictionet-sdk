//! Check for the data-arrival lemma's general branch: on an ESTABLISHED row with
//! RCV.NXT at or above 2^61, header prediction in `take` declines a segment with text
//! at RCV.NXT, and the general path takes it. The row it writes back must agree with
//! the row a twin host (RCV.NXT below 2^61, header prediction) writes back, field by
//! field, RCV.NXT, RCV.WND's edge and SND.WL1 shifted by the same distance in both.
//! Both window arms: SND.WL1 below RCV.NXT (the segment's window is newer) and SND.WL1
//! past it (it is not).
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use crate::common;

use common::*;
use fictionet_layer_tcp::{State, Syns, wire};
use fictionet_proto_tcp::segment::{self, Outgoing, Summary};

const TEXT: &[u8] = b"abcd";

/// A's row at RCV.NXT `next`, SND.WL1 at `next` + `wl1_from_next`, the edge
/// 4096 past RCV.NXT; then a segment from B with `TEXT` at RCV.NXT acknowledging
/// SND.UNA. Answers A after it.
fn run(next: u64, wl1_from_next: i64) -> Host {
    let (mut a, _b) = pair(Opts::PLAIN, 11);
    let r = &mut a.rows[0].incarnation;
    r.recv.next = next;
    r.recv.edge = next + 4096;
    r.send.wl1 = (next as i64 + wl1_from_next) as u64;
    let r = &a.rows[0].incarnation;
    assert_eq!(r.state, State::Established);
    let header = segment::encode(
        &B_TO_A,
        &Outgoing {
            source_port: r.ends.remote_port,
            destination_port: r.ends.local_port,
            sequence: wire(r.recv.next),
            acknowledgment: wire(r.send.una),
            flags: F_ACK | F_PSH,
            window: 1000,
            urgent: 0,
            options: Summary::absent(),
        },
        &[],
    )
    .expect("fits");
    let bare = header.bytes[..header.len as usize].to_vec();
    let seg = text_at(&B_TO_A, &bare, wire(r.recv.next), TEXT);
    let now = a.rows[0].now + 1;
    let _ = a.take(&B_TO_A, &seg, Syns::Taken, now);
    a
}

/// The row's fields with RCV.NXT, the edge and SND.WL1 taken from `base`.
fn shown(h: &Host, base: u64) -> String {
    let c = &h.rows[0];
    let mut i = c.incarnation;
    i.recv.next -= base;
    i.recv.edge -= base;
    i.send.wl1 = i.send.wl1.wrapping_sub(base);
    format!(
        "{:?} {:?} {:?} {:?} {:?} {:?} {:?} {:?} {:?} {:?} {:?} {:?} {:?} {:?} {:?} {:?} {:?} {:?} {:?} \
         {:?} {:?} {:?} {:?} {:?} {:?} {:?} {:?} {:?} {:?} {:?} {:?} {:?} {:?} {:?} {:?} {:?} {:?} {:?}",
        i.state,
        i.ack_owed,
        i.idle,
        i.resend,
        i.keep_alive_owed,
        i.ts_recent,
        i.cold_mask,
        i.has_rx_ack_window,
        i.last_rx_ack_window,
        i.last_ack_sent,
        i.last_send,
        i.timers,
        i.send,
        i.recv,
        i.congestion,
        i.min_rtt_sample,
        i.tw_at_far,
        i.last_heard,
        i.keep_alive_from,
        i.last_keep_alive,
        i.outstanding_since,
        i.keep_alive_at,
        i.user_timeout_at,
        i.probes_unanswered,
        i.isn_chosen_at,
        i.rtt.rto(),
        i.rtt.smoothed_rtt(),
        c.recovery_exit,
        c.owes,
        c.changed,
        c.now,
        c.reports,
        c.early.len,
        c.send_buffer.len,
        c.sacked.len,
        c.recv_buffer.len,
        received(h),
        i.tx_base_sum,
    )
}

#[test]
fn data_past_two_pow_61_takes_as_predicted() {
    let general = 1u64 << 61;
    let predicted = 1u64 << 40;
    for wl1_from_next in [-10i64, 10] {
        let x = run(general, wl1_from_next);
        let y = run(predicted, wl1_from_next);
        assert_eq!(x.rows[0].incarnation.recv.next, general + TEXT.len() as u64);
        assert_eq!(&received(&x)[received(&x).len() - TEXT.len()..], TEXT);
        assert_eq!(x.rows[0].incarnation.state, State::Established);
        assert_eq!(
            shown(&x, general),
            shown(&y, predicted),
            "arm wl1 {wl1_from_next}"
        );
        if wl1_from_next < 0 {
            assert_eq!(
                x.rows[0].incarnation.send.wl1, general,
                "newer: SND.WL1 is RCV.NXT"
            );
            assert_eq!(
                x.rows[0].incarnation.send.window,
                1000 << x.rows[0].incarnation.agreed.send_shift
            );
        } else {
            assert_eq!(
                x.rows[0].incarnation.send.wl1,
                general + 10,
                "older: SND.WL1 kept"
            );
        }
    }
}
