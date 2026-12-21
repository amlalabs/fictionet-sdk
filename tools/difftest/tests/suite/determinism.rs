//! A row's result is the row's own: the same, and in the same order,
//! however the runs are split over threads, and so on any machine.
#![allow(missing_docs)]

use std::path::PathBuf;

use fictionet_difftest::configs;
use fictionet_difftest::suite::{Options, Pairing, Turns};

fn options(only: &str) -> Options {
    Options {
        linux: None,
        threads: 1,
        linux_jobs: 1,
        every_setting: false,
        sim: true,
        only: Some(only.into()),
        out: PathBuf::from(env!("CARGO_TARGET_TMPDIR")).join("determinism"),
        seed: 1,
        seeds: 2,
        tick_us: None,
        one_frame_per_poll: false,
        parts: vec!["configs".into()],
        turns: Turns::default(),
    }
}

#[test]
fn settings_rows_do_not_depend_on_the_thread_count() {
    super::alone(
        module_path!(),
        "settings_rows_do_not_depend_on_the_thread_count",
        || {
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
        },
    );
}

/// lwIP keeps state in file statics `lwip_init` does not reset (its TCP timer
/// count, ephemeral port, IP id): a run on lwIP must not see the runs before
/// it.
#[cfg(feature = "lwip")]
#[test]
fn an_lwip_run_does_not_depend_on_the_runs_before_it() {
    super::alone(
        module_path!(),
        "an_lwip_run_does_not_depend_on_the_runs_before_it",
        || {
            use fictionet_difftest::{scenarios, suite};
            let options = Options {
                only: None,
                seeds: 1,
                ..options("")
            };
            let all = scenarios::all();
            let rows = suite::wanted(&options, &all);
            let row = |name: &str| {
                *rows
                    .iter()
                    .find(|(_, s)| s.name == name)
                    .unwrap_or_else(|| panic!("no scenario {name}"))
            };
            let target = row("bulk-in-loss");
            for pairing in [Pairing::LwipOurs, Pairing::OursLwip] {
                let alone = format!("{:#?}", suite::run_sim(pairing, &options, &[target]));
                for before in ["duplex-reorder", "bulk-out-loss", "half-close-peer-first"] {
                    let cells = suite::run_sim(pairing, &options, &[row(before), target]);
                    assert_eq!(
                        alone,
                        format!("{:#?}", &cells[1..]),
                        "{pairing:?} after {before}"
                    );
                }
            }
        },
    );
}
