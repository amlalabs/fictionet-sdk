//! Round-trip estimation for TCP (RFC 6298) and QUIC (RFC 9002). One call
//! is one observation, or one ACK.

use divan::Bencher;
use fictionet_bench_support::Bench;
use fictionet_core::Table;
use fictionet_core::rtt::quic::{
    Ack, Choice, Config, Confirmation, Keys, Packet, PeerValidation, Quic, Role, Space,
};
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
        let before = current.take().expect("an estimator");
        current = Some(Tcp::observe(
            black_box(&cfg),
            black_box(before),
            black_box(&observation),
        ));
        position += 1;
    });
    let current = current.expect("an estimator");
    let smoothed = current.smoothed_rtt().expect("samples were taken");
    if !hostile {
        assert!((1000..=1020).contains(&smoothed), "smoothed {smoothed}");
    }
}

/// QUIC: one ACK of one packet a call, its one-row record built in the
/// call.
#[divan::bench]
fn quic_normal(bencher: Bencher<'_, '_>) {
    let cfg = Config::default();
    let policies = Choice {
        ignore_initial_delay: false,
        skip_undercut: false,
    };
    let mut state = Some(Quic::new(&cfg));
    let mut number = 0u64;
    Bench::new(bencher).steady_state().run(|| {
        let sent_at = number * 10000;
        let mut newly = Table::<u64, Packet, 1>::new();
        assert!(
            newly
                .insert(
                    number,
                    Packet {
                        path: 0,
                        sent_at,
                        eliciting: true
                    }
                )
                .is_ok()
        );
        let received_at = sent_at + 1000 + number % 21;
        let ack = Ack {
            space: Space::Application,
            path: 0,
            largest: number,
            newly: &newly,
            received_at,
            processed_at: received_at,
            keys: Keys::Available,
            confirmation: Confirmation::Confirmed,
            delay: 0,
            max_ack_delay: 25,
            role: Role::Server,
            peer_validation: PeerValidation::Complete,
        };
        let before = state.take().expect("an estimator");
        state = Some(Quic::receive(
            black_box(before),
            black_box(&policies),
            black_box(&ack),
        ));
        number += 1;
    });
    let state = state.expect("an estimator");
    let latest = state.latest_rtt().expect("samples were taken");
    assert!((1000..=1020).contains(&latest), "latest {latest}");
    let smoothed = state.smoothed_rtt();
    assert!((1000..=1020).contains(&smoothed), "smoothed {smoothed}");
}

/// QUIC ACKs of N packets each, every one newly acknowledged and the
/// largest last, so every row takes the full sample path. Each call builds
/// the ACK's fixed record, expires, receives and asks a saturated PTO.
#[divan::bench(consts = [64, 256, 1024])]
fn quic_hostile<const N: usize>(bencher: Bencher<'_, '_>) {
    let cfg = Config::new(u64::MAX, u64::MAX).unwrap();
    let policies = Choice {
        ignore_initial_delay: false,
        skip_undercut: true,
    };
    let mut state = Some(Quic::new(&cfg));
    let mut round = 0u64;
    Bench::new(bencher).steady_state().items(N).run(|| {
        let first = round * N as u64;
        let newly = Table::from_rows(std::array::from_fn::<_, N, _>(|at| {
            Some((
                first + at as u64,
                Packet {
                    path: 0,
                    sent_at: 0,
                    eliciting: at == 0,
                },
            ))
        }));
        let ack = Ack {
            space: Space::Application,
            path: 0,
            largest: first + N as u64 - 1,
            newly: &newly,
            received_at: u64::MAX,
            processed_at: u64::MAX,
            keys: Keys::Available,
            confirmation: Confirmation::Confirmed,
            delay: u128::MAX,
            max_ack_delay: u64::MAX,
            role: Role::Server,
            peer_validation: PeerValidation::Complete,
        };
        let before = Quic::expire(state.take().expect("an estimator"));
        let after = Quic::receive(black_box(before), black_box(&policies), black_box(&ack));
        black_box(after.pto(
            black_box(&cfg),
            Space::Application,
            true,
            u64::MAX,
            u64::MAX,
            u64::MAX - 1,
        ));
        state = Some(after);
        round += 1;
    });
    let state = state.expect("an estimator");
    assert!(state.latest_rtt().is_some(), "the ACKs gave samples");
}
