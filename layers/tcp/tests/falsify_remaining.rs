//! Runtime checks of the statements still open before their proofs
//! (2026-11-30): the `RowEmitMinimalStep` fields `send_ceiling`,
//! `unacked_rx_le`, `hfirst_syn_ack_ts`, `hntw`, `hsend`, `hka`, `hwu`,
//! `hstream_obl`; the `EmitTouchedResidual` fields `cong_sync`,
//! `retrans_sync`, `karn_sync`; `RowRecovery.KarnUnsampled` and the
//! `limited_sync` clause `DupIdle` (dupAcks = 0 when SND.UNA = SND.MAX);
//! the open pieces of `peerFin` `other_fin` and of `dataQuiet` `other_go`.
//!
//! The checker reads traces of the clause checker's recorder (feature
//! `trace`): every trace in `FALSIFY_TRACES` is replayed through this
//! crate's host (`trace::replay::replay_observed`) and the statements are
//! evaluated on the rows before and after every line. The spec side of each
//! statement is modelled from the run's own events beside its check: the
//! log of sends and arrivals of each incarnation, the reads (the receive
//! buffer emptied by a call), RTT samples (the estimator moved by an
//! arrival), loss detections (fast recovery entered) and retransmission
//! timer expiries. `FALSIFY_OUT` names the report written; a statement
//! found false is printed with its trace, line and the clause that fails.
#![cfg(feature = "trace")]
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

use std::path::Path;

use fictionet_layer_tcp::trace::falsify::{Report, check_dir};

/// Every trace under `FALSIFY_TRACES`, the report to `FALSIFY_CORPUS_OUT`.
#[test]
fn corpus() {
    let Some(dir) = std::env::var_os("FALSIFY_TRACES") else {
        eprintln!("FALSIFY_TRACES not set: nothing to check");
        return;
    };
    let mut report = Report::default();
    check_dir(Path::new(&dir), &mut report);
    let text = report.text();
    println!("{text}");
    if let Some(out) = std::env::var_os("FALSIFY_CORPUS_OUT") {
        std::fs::write(out, &text).expect("write the report");
    }
}
