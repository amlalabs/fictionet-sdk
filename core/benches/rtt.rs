//! Round-trip estimation for TCP (RFC 6298). One call is one observation.

use divan::Bencher;
use fictionet_bench_support::Bench;
use fictionet_core::rtt::{Tcp, TcpConfig, TcpSample};
use std::hint::black_box;

fn main() {
    fictionet_bench_support::main();
}

/// TCP samples: normal ones near 1000, or hostile ones alternating between
/// zero and the largest time.
#[divan::bench(args = ["normal", "hostile"])]
fn tcp(bencher: Bencher<'_, '_>, samples: &str) {
    let hostile = samples == "hostile";
    let cfg = TcpConfig::new(1, 1000, 1000, None).unwrap();
    // The estimators move through each call; the Option holds one between.
    let mut current = Some(Tcp::new(&cfg));
    let mut position = 0u64;
    Bench::new(bencher).steady_state().case(samples).run(|| {
        let value = if hostile {
            if position & 1 == 0 { 0 } else { u64::MAX }
        } else {
            1000 + position % 21
        };
        let observation = TcpSample {
            sent_at: 0,
            acknowledged_at: value,
            retransmitted: false,
            timestamp_disambiguated: false,
        };
        let mut state = current.take().expect("an estimator");
        Tcp::observe(black_box(&cfg), &mut state, black_box(&observation));
        current = Some(state);
        position += 1;
    });
    let current = current.expect("an estimator");
    let smoothed = current.smoothed_rtt().expect("samples were taken");
    if !hostile {
        assert!((1000..=1020).contains(&smoothed), "smoothed {smoothed}");
    }
}
