//! Response rate limiting of UDP replies per source prefix, as BIND's
//! `rate-limit` does it: BIND's defaults, the slip of replies over the
//! rate, the bound on debt, and the table of accounts.

use fictionet_engine_dns::Endpoint;
use fictionet_engine_dns::responder::rate::{Account, RateConfig, RateLimit, Verdict};

fn v4(a: [u8; 4]) -> Endpoint {
    let mut addr = [0; 16];
    addr[..4].copy_from_slice(&a);
    Endpoint {
        addr,
        wide: false,
        port: 4000,
    }
}

fn limit(config: RateConfig, rows: usize) -> RateLimit<Vec<Account>> {
    RateLimit::new(config, vec![Account::EMPTY; rows]).expect("valid settings")
}

/// BIND's defaults limit nothing: no account is needed.
#[test]
fn the_defaults_are_binds_and_limit_nothing() {
    assert_eq!(RateConfig::DEFAULT.responses_per_second, 0);
    assert_eq!(RateConfig::DEFAULT.window_s, 15);
    assert_eq!(RateConfig::DEFAULT.slip, 2);
    assert_eq!(RateConfig::DEFAULT.ipv4_prefix_bits, 24);
    assert_eq!(RateConfig::DEFAULT.ipv6_prefix_bits, 56);
    let mut r = limit(RateConfig::DEFAULT, 0);
    for _ in 0..1000 {
        assert_eq!(r.reply(&v4([10, 0, 0, 1]), 0), Verdict::Send);
    }
}

/// Five per second: five replies go whole, then every other one is
/// sent truncated (slip 2) and the rest are dropped, for the whole /24.
#[test]
fn replies_over_the_rate_slip_and_drop_per_prefix() {
    let mut r = limit(RateConfig::with_rate(5), 8);
    for i in 0..5u8 {
        assert_eq!(r.reply(&v4([10, 0, 0, i]), 0), Verdict::Send);
    }
    let over: Vec<Verdict> = (0..6).map(|_| r.reply(&v4([10, 0, 0, 200]), 500)).collect();
    assert_eq!(
        over,
        [
            Verdict::Slip,
            Verdict::Drop,
            Verdict::Slip,
            Verdict::Drop,
            Verdict::Slip,
            Verdict::Drop
        ]
    );
    // Another /24 has its own account.
    assert_eq!(r.reply(&v4([10, 0, 1, 1]), 500), Verdict::Send);
}

/// The debt is at most a window of credit: after a long flood, the
/// account is full again once more than a window has passed, and a
/// second of credit after a short one only pays debt.
#[test]
fn debt_is_bounded_by_the_window() {
    let config = RateConfig {
        slip: 0,
        ..RateConfig::with_rate(2)
    };
    let mut r = limit(config, 4);
    let a = v4([192, 0, 2, 1]);
    let mut sent = 0;
    for _ in 0..10_000 {
        if r.reply(&a, 0) == Verdict::Send {
            sent += 1;
        }
    }
    assert_eq!(sent, 2);
    // The account is at -30: 15 seconds of credit pay it back.
    assert_eq!(r.reply(&a, 15_000), Verdict::Drop);
    assert_eq!(r.reply(&a, 31_000), Verdict::Send);
}

/// A client asking at the rate gets every reply whole; one flooding
/// gets at most the rate per second plus one second of credit, and
/// nothing while its account is in debt.
#[test]
fn whole_replies_are_at_most_the_rate_per_second() {
    let mut r = limit(RateConfig::with_rate(3), 2);
    let a = v4([198, 51, 100, 7]);
    for second in 0..20u64 {
        for ms in [0, 300, 600] {
            assert_eq!(r.reply(&a, second * 1000 + ms), Verdict::Send);
        }
    }
    let b = v4([203, 0, 113, 7]);
    let mut sent = 0u64;
    for ms in (0..20_000u64).step_by(10) {
        if r.reply(&b, ms) == Verdict::Send {
            sent += 1;
        }
    }
    assert!(sent <= 3 * (20 + 1), "{sent} whole replies in 20 s");
}

/// IPv6 sources share an account by /56; when the table is full the
/// account used least recently is taken.
#[test]
fn ipv6_prefixes_and_a_full_table() {
    let mut r = limit(RateConfig::with_rate(1), 2);
    let mut a = [0u8; 16];
    a[0] = 0x20;
    a[1] = 0x01;
    let mut b = a;
    b[7] = 0xff; // the same /56
    b[15] = 9;
    let ep = |addr: [u8; 16]| Endpoint {
        addr,
        wide: true,
        port: 1,
    };
    assert_eq!(r.reply(&ep(a), 0), Verdict::Send);
    assert_eq!(r.reply(&ep(b), 0), Verdict::Slip);
    let mut c = a;
    c[5] = 1; // another /56
    assert_eq!(r.reply(&ep(c), 1000), Verdict::Send);
    // A third prefix takes the row of the one used least recently.
    assert_eq!(r.reply(&v4([10, 0, 0, 1]), 2000), Verdict::Send);
    assert_eq!(r.reply(&ep(a), 2000), Verdict::Send);
}

/// Settings BIND refuses are refused.
#[test]
fn settings_outside_binds_ranges_are_refused() {
    let rows = || vec![Account::EMPTY; 1];
    let bad = [
        RateConfig {
            window_s: 0,
            ..RateConfig::with_rate(5)
        },
        RateConfig {
            window_s: 3601,
            ..RateConfig::with_rate(5)
        },
        RateConfig {
            slip: 11,
            ..RateConfig::with_rate(5)
        },
        RateConfig {
            ipv4_prefix_bits: 33,
            ..RateConfig::with_rate(5)
        },
        RateConfig {
            ipv6_prefix_bits: 129,
            ..RateConfig::with_rate(5)
        },
    ];
    for config in bad {
        assert!(RateLimit::new(config, rows()).is_none(), "{config:?}");
    }
    assert!(RateLimit::new(RateConfig::with_rate(5), Vec::new()).is_none());
}
