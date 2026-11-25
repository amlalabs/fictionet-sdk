//! A row's result is the row's own: the same, and in the same order,
//! however the runs are split over threads, and so on any machine.
#![allow(missing_docs)]

use std::path::PathBuf;

use fictionet_difftest::configs;
use fictionet_difftest::suite::{Options, Pairing};

fn options(only: &str) -> Options {
    Options {
        linux: None,
        sim: true,
        only: Some(only.into()),
        out: PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("determinism"),
        seed: 1,
        seeds: 2,
        tick_us: None,
        one_frame_per_poll: false,
        parts: vec!["configs".into()],
    }
}

#[test]
fn settings_rows_do_not_depend_on_the_thread_count() {
    // Eight rows (keep-alive, hop limit, IPv4 and IPv6), every pairing.
    let options = options("cfg:duplex-gap-in buf1024 ts1 nagle0 ack200 reno ");
    let show = |threads| {
        let cells = configs::run_sim(&options, threads);
        assert_eq!(
            cells.len(),
            8 * Pairing::config_sim().len(),
            "every row ran"
        );
        format!("{cells:#?}")
    };
    let one = show(1);
    for threads in [3, 5, 24] {
        assert_eq!(one, show(threads), "{threads} threads");
    }
}
