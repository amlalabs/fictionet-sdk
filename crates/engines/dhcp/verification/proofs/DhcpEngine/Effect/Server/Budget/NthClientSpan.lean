import DhcpEngine.Effect.Server.Budget.NthClassSpan

/-! # `budget::nth_client_span`, the one place proofs read it

`nth_client_span config pool code i`: the value of the `i`th row of `code` for
`pool` in the client table and then the class and subnet tables (`nth_class_span`
past the client table), or the empty span when there are not that many.

Form: straight-line (one outcome). `nth_client_span_eq` is its equation
lemma. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect

set_option autoImplicit false

namespace DhcpServerBudget

/-- The effect lemma of `budget::nth_client_span`. -/
theorem nth_client_span_eq (c : server.config.Config) (pool : Usize) (code : U8) (i : Usize) :
    server.budget.nth_client_span c pool code i =
      ok ((((c.clients.val.filter (fun r => r.pool == pool && r.code == code)).map (·.value)) ++
        (((c.classes.val.filter (fun r => r.code == code)).map (·.value)) ++
        ((c.subnets.val.filter (fun r => r.pool == pool && r.code == code)).map (·.value))))[i.val]?.getD
        DhcpBuild.span) := by
  have h := nth_loop c.clients.val c.clients.property (fun r => r.pool == pool && r.code == code) (·.value)
    (fun k j => server.budget.nth_client_span_loop c.pools c.values c.explicit c.clients c.classes
      c.subnets c.recognized c.host c.default_lease c.maximum_lease c.lease_requests
      c.offer_hold_ms c.decline_probation_s c.unicast c.boot_server c.server_name c.boot_file
      c.client_id_bytes_max c.vendor_items c.hardware_clients_max pool code k j)
    (fun k => server.budget.nth_class_span c pool code k)
    (by
      intro k j z hj hz
      rw [server.budget.nth_client_span_loop]
      simp only [(len_lt c.clients j).2 hj, ↓reduceIte, index_ok c.clients j hj, bind_ok, hz]
      by_cases hp : c.clients.val[j.val].pool = pool <;>
        by_cases hc : c.clients.val[j.val].code = code <;> simp [hp, hc])
    (by
      intro k j hj
      have hn : ¬ j < Slice.len c.clients := fun h => by have := (len_lt c.clients j).1 h; omega
      rw [server.budget.nth_client_span_loop]
      simp only [hn, ↓reduceIte])
    i 0#usize (by simp)
  simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero] at h
  unfold server.budget.nth_client_span
  exact nth_append _ _ _ _ i h.1 fun hl => by
    obtain ⟨k', hk', hrun⟩ := h.2 hl
    exact ⟨k', hk', by rw [hrun, nth_class_span_eq]⟩

end DhcpServerBudget
