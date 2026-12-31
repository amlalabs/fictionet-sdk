import DhcpEngine.Lemmas.Server.Budget.Scans

/-! # `budget::count_subnets`, the one place proofs read it

`count_subnets config pool code`: the number of subnet parameter rows of `code`
for `pool`, by the shared count scan (`count_loop`).

Form: straight-line (one outcome). `count_subnets_eq` is its equation lemma. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect

set_option autoImplicit false

namespace DhcpServerBudget

/-- The effect lemma of `budget::count_subnets`. -/
theorem count_subnets_eq (c : server.config.Config) (pool : Usize) (code : U8) :
    ∃ x, server.budget.count_subnets c pool code = ok x ∧
      x.val = (c.subnets.val.filter (fun r => r.pool == pool && r.code == code)).length := by
  have h := count_loop c.subnets.val c.subnets.property (fun r => r.pool == pool && r.code == code)
    (fun acc j => server.budget.count_subnets_loop c.subnets pool code acc j)
    (by
      intro acc j z hj hz
      rw [server.budget.count_subnets_loop]
      simp only [(len_lt c.subnets j).2 hj, ↓reduceIte, index_ok c.subnets j hj, bind_ok, hz]
      by_cases hp : c.subnets.val[j.val].pool = pool <;>
        by_cases hc : c.subnets.val[j.val].code = code <;> simp [hp, hc])
    (by
      intro acc j hj
      have hn : ¬ j < Slice.len c.subnets := fun h => by have := (len_lt c.subnets j).1 h; omega
      rw [server.budget.count_subnets_loop]
      simp only [hn, ↓reduceIte])
    0#usize 0#usize (by simp) (by
      have h0 : (0#usize : Usize).val = 0 := rfl
      have := c.subnets.property
      omega)
  obtain ⟨x, hx, hxv⟩ := h
  exact ⟨x, hx, by simpa using hxv⟩

end DhcpServerBudget
