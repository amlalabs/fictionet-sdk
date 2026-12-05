import FictionetEngineDhcp.Groups.draw
import DhcpEngine.Effect.Result

/-! # `draw`, the one place proofs read it

Form: iff (`draw_effect`), with the drawn value named (`drawn`).

`draw` reads the entropy source's bounded word at `index` and clamps it to
`upper` (`drawn`). `draw_effect` is the only proof that unfolds `draw`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

/-- The word `draw` answers for the source's word `x`: `x`, at most `upper`. -/
def drawn (x upper : U64) : U64 := if x > upper then upper else x

/-- The effect lemma of `draw`. -/
theorem draw_effect {E : Type _} (EInst : Entropy E) (entropy : E) (index upper y : U64) :
    draw EInst entropy index upper = ok y ↔
      ∃ x, EInst.bounded entropy index upper = ok x ∧ y = drawn x upper := by
  unfold draw drawn
  rw [bind_eq_ok]
  constructor
  · rintro ⟨x, hx, h⟩
    refine ⟨x, hx, ?_⟩
    by_cases hc : x > upper
    · rw [ite_eq_left hc] at h ⊢; exact (ok_inj h).symm
    · rw [ite_eq_right hc] at h ⊢; exact (ok_inj h).symm
  · rintro ⟨x, hx, rfl⟩
    exact ⟨x, hx, by by_cases hc : x > upper <;> simp only [hc, ↓reduceIte]⟩

theorem drawn_val (x upper : U64) : (drawn x upper).val = min x.val upper.val := by
  unfold drawn
  by_cases hc : x > upper
  · rw [ite_eq_left hc]; have : upper.val < x.val := hc; omega
  · rw [ite_eq_right hc]; have : ¬ upper.val < x.val := hc; omega

theorem drawn_le (x upper : U64) : (drawn x upper).val ≤ upper.val := by
  rw [drawn_val]; exact Nat.min_le_right _ _

/-- A `draw` that answered `ok` read a bounded word, clamped to the bound. -/
theorem draw_ok {E : Type _} {EInst : Entropy E} {entropy : E} {index upper y : U64}
    (h : draw EInst entropy index upper = ok y) :
    ∃ x, EInst.bounded entropy index upper = ok x ∧ y.val = min x.val upper.val := by
  obtain ⟨x, hx, rfl⟩ := (draw_effect EInst entropy index upper y).mp h
  exact ⟨x, hx, drawn_val x upper⟩

/-- `draw` answers once the source answers. -/
theorem draw_of_bounded {E : Type _} {EInst : Entropy E} {entropy : E} {index upper x : U64}
    (h : EInst.bounded entropy index upper = ok x) :
    draw EInst entropy index upper = ok (drawn x upper) :=
  (draw_effect EInst entropy index upper _).mpr ⟨x, h, rfl⟩

end DhcpEffect
