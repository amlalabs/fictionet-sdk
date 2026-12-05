import FictionetEngineDns

/-! # `responder::STAGE_FIXED`, the one place proofs read it

`STAGE_FIXED` is the stage the reply's fixed part needs: the longest name
(`NAME_MAX`) and 16 octets more. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false

namespace DnsEffect.Responder

private theorem ok_of_spec {α : Type _} {m : Result α} {P : α → Prop} (h : m ⦃ P ⦄) :
    ∃ v, m = ok v ∧ P v := by
  cases m <;> simp_all

private theorem add_iff (a b r : Std.Usize) : a + b = ok r ↔ r.val = a.val + b.val := by
  constructor
  · intro e
    have h := UScalar.add_equiv a b
    rw [e] at h
    simp at h
    exact h.2.1
  · intro e
    obtain ⟨z, hz, hzv⟩ := ok_of_spec (UScalar.add_spec (x := a) (y := b) (by scalar_tac))
    rw [hz, UScalar.eq_of_val_eq (show z.val = r.val by omega)]

/-- The effect lemma of `STAGE_FIXED`: `NAME_MAX + 16`. -/
theorem STAGE_FIXED_effect (s : Std.Usize) :
    responder.STAGE_FIXED = ok s ↔ s.val = responder.names.NAME_MAX.val + 16 := by
  unfold responder.STAGE_FIXED
  rw [add_iff]; rfl

end DnsEffect.Responder
