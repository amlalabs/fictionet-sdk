import DhcpEngine.Effect.Server.Budget.Longer
import DhcpEngine.Effect.Server.Budget.Longest

/-! # `budget::classes_longest`, the one place proofs read it

`classes_longest config code`: the longest value of `code` in the class
parameter table, as one more than its length (0 when it has none), by the shared
scan (`longest_loop`).

Form: straight-line (one outcome). `classes_longest_eq` is its equation
lemma. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect

set_option autoImplicit false

namespace DhcpServerBudget

/-- The effect lemma of `budget::classes_longest`, on values of at most 255
octets. -/
theorem classes_longest_eq (c : server.config.Config) (code : U8)
    (hl : ∀ r ∈ c.classes.val, r.value.length.val ≤ 255) :
    ∃ x, server.budget.classes_longest c code = ok x ∧
      x.val = longestOf c.classes.val code (·.code) (·.value.length.val) 0 := by
  have h := longest_loop c.classes.val c.classes.property code (·.code) (·.value.length) hl
    (fun best j => server.budget.classes_longest_loop c.classes code best j)
    (by
      intro best j z hj hz
      rw [server.budget.classes_longest_loop]
      simp only [(len_lt c.classes j).2 hj, ↓reduceIte, index_ok c.classes j hj, bind_ok, hz]
      by_cases hc : c.classes.val[j.val].code = code
      · obtain ⟨i2, hi2, -⟩ := ok_of_spec (Usize.add_spec
          (x := c.classes.val[j.val].value.length) (y := 1#usize)
          (by have := hl _ (List.getElem_mem hj); scalar_tac))
        simp [hc, hi2, longer_eq]
      · simp [hc])
    (by
      intro best j hj
      have hn : ¬ j < Slice.len c.classes := fun h => by have := (len_lt c.classes j).1 h; omega
      rw [server.budget.classes_longest_loop]
      simp only [hn, ↓reduceIte])
    0#usize 0#usize (by simp) (by simp)
  obtain ⟨x, hx, hxv⟩ := h
  exact ⟨x, hx, by simpa using hxv⟩

end DhcpServerBudget
