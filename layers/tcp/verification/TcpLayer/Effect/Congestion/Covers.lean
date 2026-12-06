import FictionetLayerTcp
import Library

/-! # `congestion::covers`, the one place proofs read it

`covers` tests RFC 6582 section 3.2: whether `ack - 1` (saturating at zero via
`seq::sub0`) is strictly greater than `recover`.

`covers_effect` states a run as `CoversRun`. It is the only proof that unfolds
`congestion.covers`. -/

open Aeneas Aeneas.Std Result
open fictionet_layer_tcp

set_option autoImplicit false

namespace TcpEffect.Congestion

/-- What a run of `congestion::covers` answered. -/
inductive CoversRun (ack recover : U64) : Bool → Prop
  /-- `ack - 1 > recover`: `ack` covers more than `recover`. -/
  | yes {prev : U64}
      (sub : seq.sub0 ack 1#u64 = ok prev)
      (above : recover.val < prev.val) :
      CoversRun ack recover true
  /-- `ack - 1 ≤ recover`: `ack` does not cover more than `recover`. -/
  | no {prev : U64}
      (sub : seq.sub0 ack 1#u64 = ok prev)
      (below : prev.val ≤ recover.val) :
      CoversRun ack recover false

/-- The effect lemma of `congestion::covers`, the only proof that unfolds it. -/
theorem covers_effect (ack recover : U64) (b : Bool) :
    congestion.covers ack recover = ok b ↔ CoversRun ack recover b := by
  unfold congestion.covers
  constructor
  · intro h
    obtain ⟨prev, hsub, hok⟩ := Library.bind_ok_inv h
    have hb : decide (prev > recover) = b := Library.ok_inj hok
    by_cases hgt : recover.val < prev.val
    · have htrue : b = true := by
        rw [← hb]
        exact decide_eq_true (show prev > recover from hgt)
      subst htrue
      exact .yes hsub hgt
    · have hle : prev.val ≤ recover.val := by omega
      have hfalse : b = false := by
        rw [← hb]
        exact decide_eq_false (show ¬ (prev > recover) from hgt)
      subst hfalse
      exact .no hsub hle
  · intro run
    cases run with
    | yes sub above =>
      rw [sub, bind_ok]
      exact congrArg ok (decide_eq_true (show _ > recover from above))
    | no sub below =>
      rw [sub, bind_ok]
      exact congrArg ok (decide_eq_false (by show ¬ (recover.val < _); omega))

/-- `covers` as a boolean when `seq.sub0 ack 1` is known. -/
theorem covers_of_sub {ack recover prev : U64} (sub : seq.sub0 ack 1#u64 = ok prev) :
    congestion.covers ack recover = ok (decide (recover.val < prev.val)) := by
  by_cases h : recover.val < prev.val
  · rw [decide_eq_true h]
    exact (covers_effect ack recover true).mpr (.yes sub h)
  · rw [decide_eq_false h]
    exact (covers_effect ack recover false).mpr (.no sub (by omega))

end TcpEffect.Congestion
