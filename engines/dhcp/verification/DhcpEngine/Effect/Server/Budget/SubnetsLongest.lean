import DhcpEngine.Effect.Server.Budget.Longer
import DhcpEngine.Effect.Server.Budget.Longest

/-! # `budget::subnets_longest`, the one place proofs read it

`subnets_longest config code`: the longest value of `code` in the subnet
parameter table, as one more than its length, by the shared scan
(`longest_loop`): at least 5 for the subnet mask (option 1), which a pool gives
when the table does not, and 0 for another code the table has none of.

Form: straight-line (one outcome). `subnets_longest_eq` is its equation
lemma. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect

set_option autoImplicit false

namespace DhcpServerBudget

/-- The effect lemma of `budget::subnets_longest`, on values of at most 255
octets. -/
theorem subnets_longest_eq (c : server.config.Config) (code : U8)
    (hl : ∀ r ∈ c.subnets.val, r.value.length.val ≤ 255) :
    ∃ x, server.budget.subnets_longest c code = ok x ∧
      x.val = longestOf c.subnets.val code (·.code) (·.value.length.val)
        (if code = 1#u8 then 5 else 0) := by
  have h := longest_loop c.subnets.val c.subnets.property code (·.code) (·.value.length) hl
    (fun best j => server.budget.subnets_longest_loop c.subnets code best j)
    (by
      intro best j z hj hz
      rw [server.budget.subnets_longest_loop]
      simp only [(len_lt c.subnets j).2 hj, ↓reduceIte, index_ok c.subnets j hj, bind_ok, hz]
      by_cases hc : c.subnets.val[j.val].code = code
      · obtain ⟨i2, hi2, -⟩ := ok_of_spec (Usize.add_spec
          (x := c.subnets.val[j.val].value.length) (y := 1#usize)
          (by have := hl _ (List.getElem_mem hj); scalar_tac))
        simp [hc, hi2, longer_eq]
      · simp [hc])
    (by
      intro best j hj
      have hn : ¬ j < Slice.len c.subnets := fun h => by have := (len_lt c.subnets j).1 h; omega
      rw [server.budget.subnets_longest_loop]
      simp only [hn, ↓reduceIte])
    (if code = 1#u8 then 5#usize else 0#usize) 0#usize (by simp) (by split <;> simp)
  obtain ⟨x, hx, hxv⟩ := h
  refine ⟨x, ?_, ?_⟩
  · unfold server.budget.subnets_longest
    split <;> simp_all
  · rw [hxv]
    split <;> simp

end DhcpServerBudget
