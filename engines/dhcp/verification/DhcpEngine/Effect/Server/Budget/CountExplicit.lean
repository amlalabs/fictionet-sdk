import DhcpEngine.Effect.Server.Lib

/-! # `budget::count_explicit`, the one place proofs read it

`count_explicit config code`: the number of explicit parameter rows of `code`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect

set_option autoImplicit false

namespace DhcpServerBudget

theorem count_explicit_loop_spec (s : Slice server.config.Param) (code : U8) :
    ∀ n (i acc : Usize), s.val.length - i.val = n → i.val ≤ s.val.length →
      acc.val + (s.val.length - i.val) ≤ Usize.max →
      ∃ x, server.budget.count_explicit_loop s code acc i = ok x ∧
        x.val = acc.val + ((s.val.drop i.val).filter (fun r => r.code == code)).length := by
  intro n
  induction n with
  | zero =>
    intro i acc hn hle hacc
    have hn' : ¬ i < Slice.len s := fun h => by have := (len_lt s i).1 h; omega
    rw [server.budget.count_explicit_loop]
    simp only [hn', ↓reduceIte]
    rw [List.drop_eq_nil_of_le (by omega)]
    exact ⟨acc, rfl, by simp⟩
  | succ n ih =>
    intro i acc hn hle hacc
    have hi : i.val < s.val.length := by omega
    rw [server.budget.count_explicit_loop]
    simp only [(len_lt s i).2 hi, ↓reduceIte, index_ok s i hi, bind_ok]
    obtain ⟨i2, hi2, hi2v⟩ := next i (by have := s.property; omega)
    rw [List.drop_eq_getElem_cons hi, List.filter_cons]
    by_cases hc : s.val[i.val].code = code
    · obtain ⟨a1, ha1, ha1v⟩ := next acc (by omega)
      simp only [hc, ↓reduceIte, ha1, bind_ok, beq_self_eq_true, List.length_cons]
      rw [hi2, bind_ok]
      have hlen : ((s.val.drop (i.val + 1)).filter (fun r => r.code == code)).length ≤
          s.val.length - (i.val + 1) := by
        exact le_trans (List.length_filter_le _ _) (by simp)
      obtain ⟨x, hx, hxv⟩ := ih i2 a1 (by omega) (by omega) (by omega)
      refine ⟨x, hx, ?_⟩
      rw [hxv, ha1v, hi2v]; omega
    · have hf : (s.val[i.val].code == code) = false := by simpa using hc
      simp only [hc, ↓reduceIte, bind_ok, hf, Bool.false_eq_true]
      rw [hi2, bind_ok]
      obtain ⟨x, hx, hxv⟩ := ih i2 acc (by omega) (by omega) (by omega)
      exact ⟨x, hx, by rw [hxv, hi2v]⟩

/-- The effect lemma of `budget::count_explicit`. -/
theorem count_explicit_eq (c : server.config.Config) (code : U8) :
    ∃ x, server.budget.count_explicit c code = ok x ∧
      x.val = (c.explicit.val.filter (fun r => r.code == code)).length := by
  obtain ⟨x, hx, hxv⟩ := count_explicit_loop_spec c.explicit code _ 0#usize 0#usize rfl (by simp)
    (by have := c.explicit.property; simp)
  exact ⟨x, hx, by simpa using hxv⟩

end DhcpServerBudget
