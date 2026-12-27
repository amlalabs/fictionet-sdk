import FictionetLayerTcp

/-! # The HyStart++ constants of `congestion.rs` (RFC 9406 section 4.3)

Each constant has its value stated here (`_eq`, and `_val` for numbers), and
`HyStart.INITIAL_eq` the state a connection starts with. These are the only
proofs that unfold them; a change to a value in the Rust code changes this
file and the proofs that use the value.
-/

open Aeneas Aeneas.Std Result

set_option autoImplicit false

namespace fictionet_layer_tcp

theorem congestion.MIN_RTT_THRESH_eq : congestion.MIN_RTT_THRESH = 4#u64 := by
  unfold congestion.MIN_RTT_THRESH; rfl

theorem congestion.MIN_RTT_THRESH_val : congestion.MIN_RTT_THRESH.val = 4 := by
  rw [congestion.MIN_RTT_THRESH_eq]; rfl

theorem congestion.MAX_RTT_THRESH_eq : congestion.MAX_RTT_THRESH = 16#u64 := by
  unfold congestion.MAX_RTT_THRESH; rfl

theorem congestion.MAX_RTT_THRESH_val : congestion.MAX_RTT_THRESH.val = 16 := by
  rw [congestion.MAX_RTT_THRESH_eq]; rfl

theorem congestion.MIN_RTT_DIVISOR_eq : congestion.MIN_RTT_DIVISOR = 8#u64 := by
  unfold congestion.MIN_RTT_DIVISOR; rfl

theorem congestion.MIN_RTT_DIVISOR_val : congestion.MIN_RTT_DIVISOR.val = 8 := by
  rw [congestion.MIN_RTT_DIVISOR_eq]; rfl

theorem congestion.N_RTT_SAMPLE_eq : congestion.N_RTT_SAMPLE = 8#u64 := by
  unfold congestion.N_RTT_SAMPLE; rfl

theorem congestion.N_RTT_SAMPLE_val : congestion.N_RTT_SAMPLE.val = 8 := by
  rw [congestion.N_RTT_SAMPLE_eq]; rfl

theorem congestion.CSS_GROWTH_DIVISOR_eq : congestion.CSS_GROWTH_DIVISOR = 4#u64 := by
  unfold congestion.CSS_GROWTH_DIVISOR; rfl

theorem congestion.CSS_GROWTH_DIVISOR_val : congestion.CSS_GROWTH_DIVISOR.val = 4 := by
  rw [congestion.CSS_GROWTH_DIVISOR_eq]; rfl

theorem congestion.CSS_ROUNDS_eq : congestion.CSS_ROUNDS = 5#u64 := by
  unfold congestion.CSS_ROUNDS; rfl

theorem congestion.CSS_ROUNDS_val : congestion.CSS_ROUNDS.val = 5 := by
  rw [congestion.CSS_ROUNDS_eq]; rfl

theorem congestion.NO_RTT_eq : congestion.NO_RTT = core.num.U64.MAX := by
  unfold congestion.NO_RTT; rfl

theorem congestion.NO_RTT_val : congestion.NO_RTT.val = 18446744073709551615 := by
  rw [congestion.NO_RTT_eq]; rfl

theorem congestion.HyStart.INITIAL_eq :
    congestion.HyStart.INITIAL =
      { window_end := 0#u64, last_round_min_rtt := congestion.NO_RTT,
        current_round_min_rtt := congestion.NO_RTT, rtt_sample_count := 0#u64,
        css_baseline_min_rtt := congestion.NO_RTT, css_rounds := 0#u64 } := by
  unfold congestion.HyStart.INITIAL; rfl

end fictionet_layer_tcp
