import TcpLayerTopTimersRtoSpecs

/-! # Phase 4 (`TcpLayerTopTimersTickRtoRmiCc`): what a timeout leaves of the congestion state

`congestion_timeout_spec` and `congestion_cubic_timeout_spec` give the fields
`congestion.timeout` and `congestion.cubic_timeout` set. These two specs give the rest:
the fields they leave as they were (`round_end`, `repair`).
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp
open TcpLayerTopTimersTickRow

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace TcpLayerTopTimersTickRtoRmiCc

/-- `congestion.timeout` keeps `round_end` and `repair`. -/
theorem congestion_timeout_frame_spec (c c' : congestion.Congestion) (flight next : U64)
    (hmss : c.mss.val ≤ 65535)
    (h : congestion.timeout c flight next = ok c') :
    c'.round_end = c.round_end ∧ c'.repair = c.repair := by
  unfold congestion.timeout at h
  obtain ⟨rec, hrec, _⟩ := seq_sub0_spec next 1#u64
  cases hr : c.recovery with
  | Timeout =>
    simp only [hr, bind_ok, ↓reduceIte, hrec] at h
    have h2 := TcpLayerScoreboard.ok_inj h; subst h2
    exact ⟨rfl, rfl⟩
  | None | Fast =>
    obtain ⟨th, hth, _⟩ := TcpLayerTopTimersTickRto.congestion_loss_threshold_spec flight c.mss hmss
    simp only [hr, bind_ok, Bool.false_eq_true, ↓reduceIte, hth, hrec] at h
    have h2 := TcpLayerScoreboard.ok_inj h; subst h2
    exact ⟨rfl, rfl⟩

/-- `congestion.cubic_timeout` keeps `round_end` and `repair`. -/
theorem congestion_cubic_timeout_frame_spec (c c' : congestion.Congestion) (cb cb' : congestion.Cubic)
    (flight next : U64) (hfl : flight.val ≤ 1073741826) (hmss : c.mss.val ≤ 65535)
    (h : congestion.cubic_timeout c cb flight next = ok (c', cb')) :
    c'.round_end = c.round_end ∧ c'.repair = c.repair := by
  unfold congestion.cubic_timeout at h
  obtain ⟨rec, hrec, _⟩ := seq_sub0_spec next 1#u64
  cases hr : c.recovery with
  | Timeout =>
    simp only [hr, bind_ok, ↓reduceIte, hrec, uncurry_apply_pair] at h
    have h2 := (Prod.mk.inj (TcpLayerScoreboard.ok_inj h)).1; subst h2
    exact ⟨rfl, rfl⟩
  | None | Fast =>
    obtain ⟨th, hth, _⟩ :=
      TcpLayerTopTimersTickRto.congestion_cubic_ssthresh_spec flight c.mss hfl hmss
    simp only [hr, bind_ok, Bool.false_eq_true, ↓reduceIte, hth, hrec, uncurry_apply_pair] at h
    have h2 := (Prod.mk.inj (TcpLayerScoreboard.ok_inj h)).1; subst h2
    exact ⟨rfl, rfl⟩

#print axioms congestion_timeout_frame_spec
#print axioms congestion_cubic_timeout_frame_spec

end TcpLayerTopTimersTickRtoRmiCc
