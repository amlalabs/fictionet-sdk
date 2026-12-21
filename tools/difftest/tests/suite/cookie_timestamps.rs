//! Stress scenario reproducer: a cookie connection agreed with Timestamps
//! must keep sending TSopt on every subsequent non-RST segment.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

const CHILD_ENV: &str = "FICTIONET_DIFFTEST_COOKIE_TS_CHILD";

/// Seed 11106899 (no-v6 stress, ours>ours conn 0): one socket listens with
/// Timestamps on and is in SYN-RECEIVED with one of five flood SYNs when the
/// peer's SYN (with a TSopt) arrives; the peer gets a cookie SYN,ACK carrying
/// a TSopt, answers with an ACK echoing it, and the connection opens in the
/// listening socket's row, and every segment the stack under test sends on it
/// after that must carry a TSopt (`ts-missing`: RFC 7323 3.2, "MUST be sent
/// in every non-<RST> segment" once agreed).
#[test]
fn a_cookie_connection_with_timestamps_keeps_them() {
    if std::env::var_os(CHILD_ENV).is_none() {
        let exe = std::env::current_exe().expect("test binary path");
        let output = std::process::Command::new(exe)
            .args([
                "--exact",
                "suite::cookie_timestamps::a_cookie_connection_with_timestamps_keeps_them",
                "--nocapture",
            ])
            .env(CHILD_ENV, "1")
            .env("DST_PROFILE", "stress")
            .env("DST_NO_V6_SMALLER_PATH", "1")
            .env("DST_ROUND11_DRAW", "1")
            .output()
            .expect("spawn isolated stress test");
        assert!(
            output.status.success(),
            "isolated test failed:\n{}\n{}",
            String::from_utf8_lossy(&output.stdout),
            String::from_utf8_lossy(&output.stderr),
        );
        return;
    }
    use fictionet_difftest::dst::judge::Who;
    use fictionet_difftest::dst::{Pairing, PeerKind, Shared, plan, run_sim};
    use fictionet_difftest::suite::Kind;
    let seed = 11_106_899;
    let s = plan::generate(seed, 300, &plan::DrawSettings::from_env());
    let pairing = Pairing {
        subject: Kind::Ours,
        peer: PeerKind::Sim(Kind::Ours),
    };
    let (_, j) = run_sim(&s, pairing, &Shared::default());
    let missing: Vec<_> = j
        .findings
        .iter()
        .filter(|f| f.rule == "ts-missing" && f.who == Who::Subject)
        .map(|f| f.detail.clone())
        .collect();
    assert!(missing.is_empty(), "seed {seed}: {missing:?}");
}
