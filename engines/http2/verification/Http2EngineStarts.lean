import Http2EngineSteps

/-! # The translated constructor starts in the spec's start state

`Http2::new` (engines/http2/src) against `Interface.Config.start`
(`Http2EngineSpec.lean`): for every configuration the constructor returns;
when it gives an engine, that engine is related to the spec's start state,
which meets the spec's memory bound; when it gives none, the spec refuses the
configuration too, or the budgets exceed the documented maxima the engine
allocates within (`MAX_RECORDS`, `MAX_OCTETS`). This is core's `Starts`
shape, with `Valid` the spec's acceptance and those maxima.
-/

open Aeneas Aeneas.Std Result
open Http2EngineView Http2EngineTable Http2EngineSweep Http2EngineSteps
open Http2Spec Http2Spec.Interface

namespace Http2EngineStarts

/-! ## The allocation loops -/

theorem with_capacity_loop_spec {T : Type} (cap : Usize) :
    ∀ (n : Nat) (slots : alloc.vec.Vec (Option T)) (pos : Usize), cap.val - pos.val = n →
      pos.val ≤ cap.val → slots.val.length + (cap.val - pos.val) ≤ Usize.max →
      ∃ v, fictionet_engine_http2.ring.Ring.with_capacity_loop cap slots pos = ok v ∧
        v.val = slots.val ++ List.replicate (cap.val - pos.val) none := by
  intro n
  induction n with
  | zero =>
    intro slots pos hn hle hroom
    rw [fictionet_engine_http2.ring.Ring.with_capacity_loop]
    have hlt : ¬ pos < cap := by intro h; have := (UScalar.lt_equiv _ _).mp h; omega
    simp only [hlt, ↓reduceIte]
    exact ⟨slots, rfl, by simp [show cap.val - pos.val = 0 by omega]⟩
  | succ n ih =>
    intro slots pos hn hle hroom
    rw [fictionet_engine_http2.ring.Ring.with_capacity_loop]
    have hlt : pos < cap := (UScalar.lt_equiv _ _).mpr (by omega)
    obtain ⟨s1, hs1, hs1v⟩ := ok_of_spec (alloc.vec.Vec.push_spec slots none (by omega))
    obtain ⟨p1, hp1, hp1v⟩ := usize_add pos 1#usize (by scalar_tac)
    replace hp1v : p1.val = pos.val + 1 := by rw [hp1v]; rfl
    simp only [hlt, ↓reduceIte, hs1, hp1, bind_ok]
    obtain ⟨v, hv, hvv⟩ := ih s1 p1 (by omega) (by omega) (by rw [hs1v]; simp; omega)
    refine ⟨v, hv, ?_⟩
    rw [hvv, hs1v, hp1v, List.append_assoc]
    congr 1
    rw [show cap.val - pos.val = (cap.val - (pos.val + 1)) + 1 by omega, List.replicate_succ]
    rfl

end Http2EngineStarts
