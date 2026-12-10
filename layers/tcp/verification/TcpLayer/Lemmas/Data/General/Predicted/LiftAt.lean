import FictionetLayerTcp
import TcpLayer.Lemmas.Acceptable
import TcpLayer.Effect.Seq.Wire

/-! # A position lifts its own wire value to itself

Shared by the header-predicted branches (`TcpLayerTopDataGeneralPredicted`):
RCV.NXT at or past one cycle and below 2^62 lifts the segment's sequence
number, when it is RCV.NXT's wire value, back to RCV.NXT.
-/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpLayerTopDataGeneralPredicted

open TcpLayerAcceptable (ok_of_spec lift_seq_spec lifted at_next)

/-- A position at or past one cycle and below 2^62 lifts its own wire value to itself. -/
theorem lift_at (b : U64) (s : U32) (hb : 4294967296 ≤ b.val) (hb2 : b.val < 2 ^ 62)
    (hs : seq.wire b = ok s) : seq.lift_seq b s = ok b := by
  obtain ⟨v, hv, hvv⟩ := ok_of_spec (lift_seq_spec b s hb2)
  have hsv := TcpEffect.wire_val hs
  have hslt : s.val < 4294967296 := by rw [hsv]; exact Nat.mod_lt _ (by decide)
  have hl : lifted b.val s.val = b.val := (at_next _ _ hb hslt).mpr hsv
  rw [hv]
  exact congrArg ok (UScalar.eq_of_val_eq (by rw [hvv, hl]))

theorem lifted_self (b : U64) (s : U32) (hb : 4294967296 ≤ b.val) (hs : seq.wire b = ok s) :
    lifted b.val s.val = b.val := by
  have hsv := TcpEffect.wire_val hs
  have hslt : s.val < 4294967296 := by rw [hsv]; exact Nat.mod_lt _ (by decide)
  exact (at_next _ _ hb hslt).mpr hsv

theorem ne_zero_of_gt (x : U64) (h : x > 0#u64) : x ≠ 0#u64 := by
  intro h0; rw [h0] at h; exact (by decide : ¬ (0#u64 > 0#u64)) h

end TcpLayerTopDataGeneralPredicted
