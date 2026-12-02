//! DST round 11 reproducers on the stack under test (Fictionet), run as
//! the DST runs them.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

/// DST round 11 (N24), seeds 11104493 (ours>gvisor, from 5,043 us) and
/// 11104682 (ours>smol, from 1,786 us), stress profile: a listener gets six
/// SYNs from other ports within 220 us while its peer's link address is
/// unresolved, and `poll_at` then asks for the same moment again over 2000
/// times with nothing sent (`busy-poll`). The seeds drawn as round 10 (no
/// SYN flood) do not busy-poll. Runs the seed's whole scenario, the stack
/// under test against smoltcp (the peer the busy-poll shows with first).
#[test]
#[allow(unsafe_code, reason = "DST_PROFILE is read once, by the generator")]
fn a_listener_flooded_while_arp_is_pending_does_not_busy_poll() {
    // SAFETY: set before the generator first reads its settings; this test
    // binary's other tests do not read the environment.
    unsafe {
        std::env::set_var("DST_PROFILE", "stress");
        // The seed as round 11 drew it.
        std::env::set_var("DST_ROUND11_DRAW", "1");
    };
    use fictionet_difftest::dst::{Pairing, PeerKind, plan, run_sim};
    use fictionet_difftest::suite::Kind;
    let seed = 11_104_682;
    let s = plan::generate(seed, 300);
    let pairing = Pairing {
        subject: Kind::Ours,
        peer: PeerKind::Sim(Kind::Smol),
    };
    let (out, _) = run_sim(&s, pairing);
    assert!(
        !out.busy_poll,
        "seed {seed}: busy-poll from {:?} us ({:?})",
        out.busy_poll_at,
        out.no_hangs
    );
}
