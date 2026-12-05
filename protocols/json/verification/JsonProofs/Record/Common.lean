module

public import Aeneas

@[expose] public section

namespace JsonProtoSpec.Runtime

open Aeneas Aeneas.Std Result

/-- Unwrap a `WP.spec` obligation into an `ok` return witness and its postcondition. -/
theorem ok_value {α : Type} {call : Result α} {p : α → Prop}
    (spec : WP.spec call p) : ∃ value, call = ok value ∧ p value := by
  cases call <;> simp_all

/-- A checked unit increment advances the underlying natural number by one. -/
theorem advance_value {position ending : Usize}
    (advance : position + 1#usize = ok ending) : ending.val = position.val + 1 := by
  have arithmetic := UScalar.add_equiv position 1#usize
  rw [advance] at arithmetic
  exact arithmetic.2.1

/-- Decomposition of a successful `Result` monadic bind into its two stages. -/
theorem bind_returns {α β : Type} (call : Result α) (rest : α → Result β)
    (value : β) : (do let arg ← call; rest arg) = ok value ↔
      ∃ arg, call = ok arg ∧ rest arg = ok value := by
  change Std.bind call rest = ok value ↔ _
  cases call with
  | ret arg =>
    change Std.bind (ok arg) rest = _ ↔ ∃ x, ok arg = ok x ∧ _
    rw [bind_ok]
    constructor
    · exact fun h => ⟨arg, rfl, h⟩
    · rintro ⟨x, same, h⟩
      rw [ok_injective same]
      exact h
  | vis _ _ => simp
  | div => simp

end JsonProtoSpec.Runtime
