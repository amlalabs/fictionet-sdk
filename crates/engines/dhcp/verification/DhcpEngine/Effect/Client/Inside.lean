import FictionetEngineDhcp.Groups.inside
import DhcpEngine.Effect.Result

/-! # `inside`, the one place proofs read it

Form: one outcome, `inside_eq`: whether a span lies in the arena.
`inside_eq` is the only proof that unfolds `inside`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

namespace DhcpEngineClient

/-- `inside`: the span lies in the arena. -/
theorem inside_eq (values : Slice U8) (span : server.config.Span) :
    inside values span = ok (decide (span.start.val + span.length.val ≤ values.val.length)) := by
  unfold inside
  have hl : (Slice.len values).val = values.val.length := by simp [Slice.len]
  by_cases h1 : span.start > Slice.len values
  · have hlt : values.val.length < span.start.val := by
      have := (UScalar.lt_equiv _ _).1 h1
      omega
    simp only [h1, ↓reduceIte, Result.ok.injEq]
    symm
    simp only [decide_eq_false_iff_not]
    omega
  · have hle : span.start.val ≤ values.val.length := by
      have : ¬ (Slice.len values).val < span.start.val := fun hh => h1 ((UScalar.lt_equiv _ _).2 hh)
      omega
    simp only [h1, ↓reduceIte]
    obtain ⟨d, hd, hdv⟩ := DhcpEffect.ok_of_spec
      (Usize.sub_spec (x := Slice.len values) (y := span.start) (by scalar_tac))
    rw [hd, bind_ok, Result.ok.injEq]
    apply decide_eq_decide.mpr
    rw [UScalar.le_equiv, hdv.1, hl]
    omega

end DhcpEngineClient
