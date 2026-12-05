import DhcpEngine.Effect.Server.Budget.Longer
import DhcpEngine.Effect.Server.Budget.Longest

/-! # `budget::explicit_longest`, the one place proofs read it

`explicit_longest config code`: the longest value of `code` in the explicit parameter
table, as one more than its length (0 when it has none). -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect

set_option autoImplicit false

namespace DhcpServerBudget

theorem explicit_longest_loop_spec (s : Slice server.config.Param) (code : U8)
    (hl : ∀ r ∈ s.val, r.value.length.val ≤ 255) :
    ∀ n (i best : Usize), s.val.length - i.val = n → i.val ≤ s.val.length → best.val ≤ 256 →
      ∃ x, server.budget.explicit_longest_loop s code best i = ok x ∧
        x.val = longestOf (s.val.drop i.val) code (·.code) (·.value.length.val) best.val := by
  intro n
  induction n with
  | zero =>
    intro i best hn hle hb
    have hn' : ¬ i < Slice.len s := fun h => by have := (len_lt s i).1 h; omega
    rw [server.budget.explicit_longest_loop]
    simp only [hn', ↓reduceIte]
    rw [List.drop_eq_nil_of_le (by omega)]
    exact ⟨best, rfl, rfl⟩
  | succ n ih =>
    intro i best hn hle hb
    have hi : i.val < s.val.length := by omega
    rw [server.budget.explicit_longest_loop]
    simp only [(len_lt s i).2 hi, ↓reduceIte, index_ok s i hi, bind_ok]
    obtain ⟨i2, hi2, hi2v⟩ := next i (by have := s.property; omega)
    rw [List.drop_eq_getElem_cons hi]
    simp only [longestOf, List.foldl_cons]
    have hrow := hl _ (List.getElem_mem hi)
    by_cases hc : s.val[i.val].code = code
    · obtain ⟨j, hj, hjv⟩ := ok_of_spec (Usize.add_spec
        (x := s.val[i.val].value.length) (y := 1#usize) (by scalar_tac))
      have hjv' : j.val = s.val[i.val].value.length.val + 1 := by rw [hjv]; simp
      simp only [hc, ↓reduceIte, hj, bind_ok, longer_eq]
      rw [hi2, bind_ok]
      have hb' : (if best.val > j.val then best else j).val ≤ 256 := by split <;> omega
      obtain ⟨x, hx, hxv⟩ := ih i2 _ (by omega) (by omega) hb'
      refine ⟨x, hx, ?_⟩
      rw [hxv, hi2v]
      congr 1
      split <;> omega
    · simp only [hc, ↓reduceIte, bind_ok]
      rw [hi2, bind_ok]
      obtain ⟨x, hx, hxv⟩ := ih i2 best (by omega) (by omega) hb
      exact ⟨x, hx, by rw [hxv, hi2v]; rfl⟩

/-- The effect lemma of `budget::explicit_longest`, on values of at most 255
octets. -/
theorem explicit_longest_eq (c : server.config.Config) (code : U8)
    (hl : ∀ r ∈ c.explicit.val, r.value.length.val ≤ 255) :
    ∃ x, server.budget.explicit_longest c code = ok x ∧
      x.val = longestOf c.explicit.val code (·.code) (·.value.length.val) 0 := by
  obtain ⟨x, hx, hxv⟩ := explicit_longest_loop_spec c.explicit code hl _ 0#usize 0#usize rfl (by simp)
    (by simp)
  exact ⟨x, hx, by simpa using hxv⟩

end DhcpServerBudget
