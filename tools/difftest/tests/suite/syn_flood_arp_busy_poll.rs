//! Stress scenario reproducer: a listener flooded with SYNs while ARP is
//! pending must not busy-poll.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

const CHILD_ENV: &str = "FICTIONET_DIFFTEST_SYN_FLOOD_ARP_CHILD";

/// Stress profile, seed 11104682 (ours>smol, from 1,786 us): a listener gets
/// six SYNs from other ports within 220 us while its peer's link address is
/// unresolved, and `poll_at` then asks for the same moment again over 2000
/// times with nothing sent (`busy-poll`). Runs the seed's whole scenario, the
/// stack under test against smoltcp (the peer the busy-poll shows with first).
#[test]
fn a_listener_flooded_while_arp_is_pending_does_not_busy_poll() {
    if std::env::var_os(CHILD_ENV).is_none() {
        let exe = std::env::current_exe().expect("test binary path");
        let output = std::process::Command::new(exe)
            .args([
                "--exact",
                "suite::syn_flood_arp_busy_poll::a_listener_flooded_while_arp_is_pending_does_not_busy_poll",
                "--nocapture",
            ])
            .env(CHILD_ENV, "1")
            .env("DST_PROFILE", "stress")
            .env("DST_ROUND11_DRAW", "1")
            .env_remove("DST_NO_V6_SMALLER_PATH")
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
    use fictionet_difftest::dst::{Pairing, PeerKind, Shared, plan, run_sim};
    use fictionet_difftest::suite::Kind;
    let seed = 11_104_682;
    let s = plan::generate(seed, 300, &plan::DrawSettings::from_env());
    let pairing = Pairing {
        subject: Kind::Ours,
        peer: PeerKind::Sim(Kind::Smol),
    };
    let (out, _) = run_sim(&s, pairing, &Shared::default());
    assert!(
        !out.busy_poll,
        "seed {seed}: busy-poll from {:?} us ({:?})",
        out.busy_poll_at, out.no_hangs
    );
}
