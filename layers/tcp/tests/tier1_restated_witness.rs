//! Witnesses for two statements of `TcpLayerTier1` that the native code makes
//! false as they were typed (each run on a row whose fields the statement
//! leaves free):
//!
//! * `r1_r2_thresholds_rfc` said a retransmission timeout leaves the state as
//!   it was when an answered zero-window probe holds the closed window. The
//!   timeout's backoff now runs `keep_alive_due`, which deletes a row whose
//!   keep-alives went unanswered (`delete_timed_out`), so the row can end
//!   CLOSED there.
//! * `agree_parts` said `agree` clears the Karn marker when Timestamps are
//!   agreed. Karn's timing now runs with or without Timestamps, so `agree`
//!   keeps it.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use fictionet_layer_tcp::{Answered, CloseReport, Conn, FAR, Idle, Run, State};
use fictionet_proto_tcp::segment::Permitted;

fn row() -> Conn<Vec<u8>, Vec<Run>> {
    Conn::closed(
        vec![0; 1024],
        vec![0; 1024],
        vec![Run::EMPTY; 8],
        vec![Run::EMPTY; 8],
    )
}

#[test]
fn answered_zero_window_timeout_can_delete_the_row_for_unanswered_keep_alives() {
    let mut c = row();
    c.incarnation.state = State::Established;
    c.incarnation.send.iss = 0;
    c.incarnation.send.una = 1000;
    c.incarnation.send.next = 1000;
    c.incarnation.send.max = 1000;
    c.incarnation.send.window = 0;
    c.incarnation.probe_answered = Answered::Yes;
    // No probe timing running: the R1 and R2 checks are skipped.
    c.incarnation.retrans.probe_since = FAR;
    c.incarnation.timers.retransmit = 0;
    c.incarnation.timers.wake = 0;
    c.incarnation.timers.idle = FAR;
    c.incarnation.timers.time_wait = FAR;
    c.incarnation.timers.ack = FAR;
    c.incarnation.user_timeout_at = FAR;
    c.incarnation.keep_alive_at = FAR;
    c.incarnation.idle = Idle::On;
    c.settings.keep_alive_ms = 1000;
    c.settings.keep_alive_intvl_ms = 1000;
    c.settings.keep_alive_probes = 1;
    c.settings.user_timeout_ms = FAR;
    c.incarnation.probes_unanswered = 5;
    c.incarnation.last_heard = 0;
    c.incarnation.keep_alive_from = 0;
    // The premise `zwpAnswered`: closed window, answered probe, SYN acknowledged.
    assert_eq!(c.incarnation.send.window, 0);
    assert!(matches!(c.incarnation.probe_answered, Answered::Yes));
    assert_ne!(c.incarnation.send.una, c.incarnation.send.iss);
    c.tick(1_000_000);
    assert!(
        matches!(c.incarnation.state, State::Closed),
        "state {:?}",
        c.incarnation.state
    );
    assert!(matches!(c.reports.close, CloseReport::Aborted));
    assert!(c.reports.pending);
}

#[test]
fn agree_with_timestamps_keeps_the_karn_marker() {
    let mut c = row();
    c.incarnation.state = State::SynSent;
    c.settings.offer_timestamps = true;
    c.incarnation.karn.active = true;
    c.agree(Some(1460), None, Some((7, 0)), Permitted::No, 0);
    assert!(c.incarnation.karn.active);
}
