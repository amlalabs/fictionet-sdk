//! BBR's startup window.
//!
//! That BBR seeds its pacing generator only from the supplied source is
//! the engine test `pacing_cycles_follow_the_supplied_entropy`: a harness
//! comparing the generator's state over an arbitrary seed never finished,
//! whether it built the expected state with `Pcg32::from_seed` or
//! `Pcg32::from_rng`.

use super::*;

#[kani::proof]
#[kani::unwind(17)]
fn bbr_startup_respects_its_target_window() {
    let mut rng = Pcg32::from_seed([0; 16]);
    let mut bbr = Bbr::new(Arc::new(BbrConfig::default()), 1200, &mut rng);
    let window: u64 = kani::any();
    kani::assume(window >= bbr.init_cwnd);
    bbr.cwnd = window;
    bbr.acked_bytes = bbr.init_cwnd;
    bbr.calculate_cwnd(kani::any(), 0);
    assert_eq!(bbr.cwnd, window);
    std::mem::forget(bbr);
}
