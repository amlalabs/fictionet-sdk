import DhcpEngine.Lemmas.Server.Budget.Scans

/-! # `budget::count_explicit`, the one place proofs read it

`count_explicit config code`: the number of explicit parameter rows of `code`, by the shared
count scan (`count_loop`).

Form: straight-line (one outcome). `count_explicit_eq` is its equation
lemma. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect

set_option autoImplicit false

namespace DhcpServerBudget

/-- The effect lemma of `budget::count_explicit`. -/
theorem count_explicit_eq (c : server.config.Config) (code : U8) :
    ∃ x, server.budget.count_explicit c code = ok x ∧
      x.val = (c.explicit.val.filter (fun r => r.code == code)).length := by
  have h := count_loop c.explicit.val c.explicit.property (fun r => r.code == code)
    (fun acc j => server.budget.count_explicit_loop c.explicit code acc j)
    (by
      intro acc j z hj hz
      rw [server.budget.count_explicit_loop]
      simp only [(len_lt c.explicit j).2 hj, ↓reduceIte, index_ok c.explicit j hj, bind_ok, hz]
      by_cases hc : c.explicit.val[j.val].code = code <;> simp [hc])
    (by
      intro acc j hj
      have hn : ¬ j < Slice.len c.explicit := fun h => by have := (len_lt c.explicit j).1 h; omega
      rw [server.budget.count_explicit_loop]
      simp only [hn, ↓reduceIte])
    0#usize 0#usize (by simp) (by
      have h0 : (0#usize : Usize).val = 0 := rfl
      have := c.explicit.property
      omega)
  obtain ⟨x, hx, hxv⟩ := h
  exact ⟨x, hx, by simpa using hxv⟩

end DhcpServerBudget
