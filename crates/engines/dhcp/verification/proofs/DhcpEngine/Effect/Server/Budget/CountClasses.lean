import DhcpEngine.Lemmas.Server.Budget.Scans

/-! # `budget::count_classes`, the one place proofs read it

`count_classes config code`: the number of class parameter rows of `code`, by the shared
count scan (`count_loop`).

Form: straight-line (one outcome). `count_classes_eq` is its equation lemma. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect

set_option autoImplicit false

namespace DhcpServerBudget

/-- The effect lemma of `budget::count_classes`. -/
theorem count_classes_eq (c : server.config.Config) (code : U8) :
    ∃ x, server.budget.count_classes c code = ok x ∧
      x.val = (c.classes.val.filter (fun r => r.code == code)).length := by
  have h := count_loop c.classes.val c.classes.property (fun r => r.code == code)
    (fun acc j => server.budget.count_classes_loop c.classes code acc j)
    (by
      intro acc j z hj hz
      rw [server.budget.count_classes_loop]
      simp only [(len_lt c.classes j).2 hj, ↓reduceIte, index_ok c.classes j hj, bind_ok, hz]
      by_cases hc : c.classes.val[j.val].code = code <;> simp [hc])
    (by
      intro acc j hj
      have hn : ¬ j < Slice.len c.classes := fun h => by have := (len_lt c.classes j).1 h; omega
      rw [server.budget.count_classes_loop]
      simp only [hn, ↓reduceIte])
    0#usize 0#usize (by simp) (by
      have h0 : (0#usize : Usize).val = 0 := rfl
      have := c.classes.property
      omega)
  obtain ⟨x, hx, hxv⟩ := h
  exact ⟨x, hx, by simpa using hxv⟩

end DhcpServerBudget
