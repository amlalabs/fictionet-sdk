//! DST round 11 reproducer (N25), run as the DST runs it.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

/// DST round 11 (N25), seed 11106899 (no-v6 stress, ours>ours conn 0): one
/// socket listens with Timestamps on and is in SYN-RECEIVED with one of five
/// flood SYNs when the peer's SYN (with a TSopt) arrives; the peer gets a
/// cookie SYN,ACK carrying a TSopt, answers with an ACK echoing it, and the
/// connection opens in the listening socket's row, but every segment the
/// stack under test sends on it after that carries no TSopt (`ts-missing`:
/// RFC 7323 3.2, "MUST be sent in every non-<RST> segment" once agreed).
/// The cookie path alone (`listener_backlog.rs`
/// `a_cookie_carries_window_scale_sack_and_ecn_in_its_timestamp`) keeps
/// them; the trigger needs more of the scenario. Runs the seed's scenario.
#[test]
#[allow(unsafe_code, reason = "the generator reads its settings once")]
fn a_cookie_connection_with_timestamps_keeps_them() {
    // SAFETY: set before the generator first reads its settings; this test
    // binary has one test.
    unsafe {
        std::env::set_var("DST_PROFILE", "stress");
        std::env::set_var("DST_NO_V6_SMALLER_PATH", "1");
        // The seed as round 11 drew it.
        std::env::set_var("DST_ROUND11_DRAW", "1");
    }
    use fictionet_difftest::dst::judge::Who;
    use fictionet_difftest::dst::{Pairing, PeerKind, plan, run_sim};
    use fictionet_difftest::suite::Kind;
    let seed = 11_106_899;
    let s = plan::generate(seed, 300);
    let pairing = Pairing {
        subject: Kind::Ours,
        peer: PeerKind::Sim(Kind::Ours),
    };
    let (_, j) = run_sim(&s, pairing);
    let missing: Vec<_> = j
        .findings
        .iter()
        .filter(|f| f.rule == "ts-missing" && f.who == Who::Subject)
        .map(|f| f.detail.clone())
        .collect();
    assert!(missing.is_empty(), "seed {seed}: {missing:?}");
}
