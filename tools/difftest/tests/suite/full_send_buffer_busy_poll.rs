//! Reproducer: a SEND into a full send buffer must not busy-poll.
#![allow(missing_docs, clippy::pedantic, clippy::nursery)]

/// Seed 200000000091 (ours>smol, from 80,040 us): three applications keep
/// calling SEND on connections whose send buffers are full, two of them in
/// SYN-SENT waiting for neighbor discovery, one holding text the peer's
/// window cannot take. Each SEND took no octets but marked the row as owing
/// a segment, so `poll_at` asked for the same moment again; the pull found
/// nothing to send, and the next SEND marked the row again (2,015 useless
/// wakes in a row). Runs the seed's whole scenario, the stack under test
/// against smoltcp.
#[test]
fn a_send_into_a_full_buffer_does_not_busy_poll() {
    use fictionet_difftest::dst::{Pairing, PeerKind, Shared, plan, run_sim};
    use fictionet_difftest::suite::Kind;
    let seed = 200_000_000_091;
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
