//! Response rate limiting of UDP replies per source prefix, as BIND's
//! `rate-limit` does it: BIND's defaults, the slip of replies over the
//! rate, the bound on debt, and the table of accounts.

use fictionet_core::{Address, Endpoint};
use fictionet_engine_dns::responder::rate::{Account, BuildError, Builder, RateLimit, Verdict};

fn v4(a: [u8; 4]) -> Endpoint {
    Endpoint::new(Address::V4(a), 4000)
}

fn limit(responses_per_second: u32, rows: usize) -> Builder<Vec<Account>> {
    RateLimit::builder(responses_per_second, vec![Account::EMPTY; rows])
}

/// A rate of 0 limits nothing, and no account is needed.
#[test]
fn a_rate_of_zero_limits_nothing() {
    let mut r = limit(0, 0).build().unwrap();
    for _ in 0..1000 {
        assert_eq!(r.reply(&v4([10, 0, 0, 1]), 0), Verdict::Send);
    }
}

/// Five per second: five replies go whole, then every other one is
/// sent truncated (slip 2) and the rest are dropped, for the whole /24.
#[test]
fn replies_over_the_rate_slip_and_drop_per_prefix() {
    let mut r = limit(5, 8).build().unwrap();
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
    let mut r = limit(2, 4).slip(0).build().unwrap();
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
    let mut r = limit(3, 2).build().unwrap();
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
    let mut r = limit(1, 2).build().unwrap();
    let mut a = [0u8; 16];
    a[0] = 0x20;
    a[1] = 0x01;
    let mut b = a;
    b[7] = 0xff; // the same /56
    b[15] = 9;
    let ep = |a: [u8; 16]| Endpoint::new(Address::V6(a), 1);
    assert_eq!(r.reply(&ep(a), 0), Verdict::Send);
    assert_eq!(r.reply(&ep(b), 0), Verdict::Slip);
    let mut c = a;
    c[5] = 1; // another /56
    assert_eq!(r.reply(&ep(c), 1000), Verdict::Send);
    // A third prefix takes the row of the one used least recently.
    assert_eq!(r.reply(&v4([10, 0, 0, 1]), 2000), Verdict::Send);
    assert_eq!(r.reply(&ep(a), 2000), Verdict::Send);
}

/// However full the table is, an account stays as long as fewer other prefixes
/// than there are accounts have asked since it was used: a forged packet now and
/// then does not clear a flooded client's account.
#[test]
fn a_full_table_keeps_the_accounts_in_use() {
    let mut r = limit(5, 8).slip(0).build().unwrap();
    let client = |network: u16| {
        let [high, low] = network.to_be_bytes();
        v4([10, high, low, 1])
    };
    for network in 1..=8 {
        r.reply(&client(network), 0);
    }
    let mut sent = 0;
    for network in 9..1000 {
        for _ in 0..5 {
            sent += u32::from(r.reply(&client(0), 0) == Verdict::Send);
        }
        r.reply(&client(network), 0);
    }
    assert_eq!(sent, 5, "whole replies in one second");
    // As many others as there are accounts take the last one's place.
    for network in 1000..1008 {
        assert_eq!(r.reply(&client(network), 0), Verdict::Send);
    }
    assert_eq!(r.reply(&client(0), 0), Verdict::Send);
}

/// The clock goes back an hour: a client in debt is served again at once, and
/// the rate still holds for two that take turns.
#[test]
fn a_long_step_back_of_the_clock_starts_the_accounts_afresh() {
    let mut r = limit(5, 2).slip(0).build().unwrap();
    let clients = [v4([192, 0, 2, 1]), v4([198, 51, 100, 1])];
    for client in clients {
        for _ in 0..100 {
            r.reply(&client, 3_600_000);
        }
    }
    let others = [v4([10, 0, 0, 1]), v4([10, 0, 1, 1])];
    for asking in [clients, others] {
        for client in asking {
            assert_eq!(r.reply(&client, 0), Verdict::Send);
        }
        let mut sent = [1; 2];
        for ms in (0..10_000).step_by(20) {
            for (client, sent) in asking.iter().zip(&mut sent) {
                *sent += u32::from(r.reply(client, ms) == Verdict::Send);
            }
        }
        assert!(sent.iter().all(|sent| *sent <= 5 * 10), "{sent:?} in 10 s");
    }
}

/// The clock goes back a few seconds: they earn no second credit.
#[test]
fn a_short_step_back_of_the_clock_is_no_time() {
    let mut r = limit(1, 1).slip(0).build().unwrap();
    let client = v4([192, 0, 2, 1]);
    assert_eq!(r.reply(&client, 9_000), Verdict::Send);
    for ms in [4_000, 6_000, 9_000] {
        assert_eq!(r.reply(&client, ms), Verdict::Drop);
    }
    assert_eq!(r.reply(&client, 13_000), Verdict::Send);
}

/// Settings BIND refuses are refused, each by its name.
#[test]
fn settings_outside_binds_ranges_are_refused() {
    let one = || limit(5, 1);
    let (least, most) = (1, 3600);
    let refused = [
        (
            one().window_s(0),
            BuildError::Window {
                seconds: 0,
                least,
                most,
            },
        ),
        (
            one().window_s(3601),
            BuildError::Window {
                seconds: 3601,
                least,
                most,
            },
        ),
        (
            one().slip(11),
            BuildError::Slip {
                every: 11,
                most: 10,
            },
        ),
        (
            one().ipv4_prefix_bits(33),
            BuildError::Ipv4Prefix { bits: 33, most: 32 },
        ),
        (
            one().ipv6_prefix_bits(129),
            BuildError::Ipv6Prefix {
                bits: 129,
                most: 128,
            },
        ),
        (limit(5, 0), BuildError::NoAccounts),
    ];
    for (builder, error) in refused {
        assert_eq!(builder.build().err(), Some(error));
    }
    let edges = one().window_s(3600).slip(10);
    assert!(
        edges
            .ipv4_prefix_bits(32)
            .ipv6_prefix_bits(128)
            .build()
            .is_ok()
    );
}
