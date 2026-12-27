import FictionetLayerTcp

/-! # The constants of `congestion.rs`: window cap, CUBIC time cap and initial state

Each constant has its value stated here (`_eq`, and `_val` for numbers). These
are the only proofs that unfold the constants of `congestion.rs`; a change to a
value in the Rust code changes this file and the proofs that use the value.
-/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace fictionet_layer_tcp

theorem congestion.CUBIC_DELTA_MAX_MS_eq : congestion.CUBIC_DELTA_MAX_MS = 2000000#u64 := by unfold congestion.CUBIC_DELTA_MAX_MS; rfl

theorem congestion.CUBIC_DELTA_MAX_MS_val : congestion.CUBIC_DELTA_MAX_MS.val = 2000000 := by rw [congestion.CUBIC_DELTA_MAX_MS_eq]; rfl

theorem congestion.LARGEST_WINDOW_eq : congestion.LARGEST_WINDOW = ok 1073725440#u64 := by
  unfold congestion.LARGEST_WINDOW; rfl

theorem congestion.LARGEST_WINDOW_val : (1073725440#u64 : U64).val = 1073725440 := rfl

theorem congestion.Cubic.INITIAL_eq :
    congestion.Cubic.INITIAL =
      { w_max := 0#u64, cwnd_prior := 0#u64, cwnd_epoch := 0#u64, w_est := 0#u64,
        k_ms := 0#u64, t_epoch := 0#u64, limited_since := seq.FAR, epoch_active := false,
        fast_convergence := true,
        cwnd_cnt := 0#u64, est_rem := 0#u64 } := by
  unfold congestion.Cubic.INITIAL; rfl

end fictionet_layer_tcp
