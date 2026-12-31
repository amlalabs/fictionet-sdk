import DhcpEngine.Lemmas.Server.Budget.Scans
import DhcpEngine.Record.Build

/-! # `budget::nth_subnet_span`, the one place proofs read it

`nth_subnet_span config pool code i`: the value of the `i`th subnet row of
`code` for `pool`, or the empty span when there are not that many.

Form: straight-line (one outcome). `nth_subnet_span_eq` is its equation
lemma. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect

set_option autoImplicit false

namespace DhcpServerBudget

/-- The effect lemma of `budget::nth_subnet_span`. -/
theorem nth_subnet_span_eq (c : server.config.Config) (pool : Usize) (code : U8) (i : Usize) :
    server.budget.nth_subnet_span c pool code i =
      ok (((c.subnets.val.filter (fun r => r.pool == pool && r.code == code)).map
          (·.value))[i.val]?.getD
        DhcpBuild.span) := by
  have h := nth_loop c.subnets.val c.subnets.property (fun r => r.pool == pool && r.code == code)
      (·.value)
    (fun k j => server.budget.nth_subnet_span_loop c.subnets pool code k j)
    (fun _ => ok DhcpBuild.span)
    (by
      intro k j z hj hz
      rw [server.budget.nth_subnet_span_loop]
      simp only [(len_lt c.subnets j).2 hj, ↓reduceIte, index_ok c.subnets j hj, bind_ok, hz]
      by_cases hp : c.subnets.val[j.val].pool = pool <;>
        by_cases hc : c.subnets.val[j.val].code = code <;> simp [hp, hc])
    (by
      intro k j hj
      have hn : ¬ j < Slice.len c.subnets := fun h => by have := (len_lt c.subnets j).1 h; omega
      rw [server.budget.nth_subnet_span_loop]
      simp [hn, server.config.Span.EMPTY])
    i 0#usize (by simp)
  simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero] at h
  show server.budget.nth_subnet_span_loop c.subnets pool code i 0#usize = _
  cases hx : ((c.subnets.val.filter (fun r => r.pool == pool && r.code == code)).map
      (·.value))[i.val]? with
  | none =>
    rw [List.getElem?_eq_none_iff] at hx
    obtain ⟨k', -, hrun⟩ := h.2 hx
    rw [hrun]
    rfl
  | some x => exact h.1 x hx

end DhcpServerBudget
