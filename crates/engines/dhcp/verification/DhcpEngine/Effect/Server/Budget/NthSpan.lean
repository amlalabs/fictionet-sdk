import DhcpEngine.Effect.Server.Budget.NthClientSpan

/-! # `budget::nth_span`, the one place proofs read it

`nth_span config pool code i`: the `i`th configured value of `code` for
`pool`, tables in the order explicit, client, class, subnet (`allSpans`), or the empty span
when there are not that many.

Form: straight-line (one outcome). `nth_span_eq` is its equation lemma
(`allSpans`); `nth_span_at` reads it. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect

set_option autoImplicit false

namespace DhcpServerBcast

/-- The configured values of `code` for `pool` across the tables, in table order. -/
def allSpans (c : server.config.Config) (pool : Usize) (code : U8) : List server.config.Span :=
  (c.explicit.val.filter (fun r => r.code == code)).map (·.value) ++
  ((c.clients.val.filter (fun r => r.pool == pool && r.code == code)).map (·.value) ++
  ((c.classes.val.filter (fun r => r.code == code)).map (·.value) ++
  (c.subnets.val.filter (fun r => r.pool == pool && r.code == code)).map (·.value)))

end DhcpServerBcast

namespace DhcpServerBudget

/-- The effect lemma of `budget::nth_span`. -/
theorem nth_span_eq (c : server.config.Config) (pool : Usize) (code : U8) (i : Usize) :
    server.budget.nth_span c pool code i =
      ok ((DhcpServerBcast.allSpans c pool code)[i.val]?.getD DhcpBuild.span) := by
  have h := nth_loop c.explicit.val c.explicit.property (fun r => r.code == code) (·.value)
    (fun k j => server.budget.nth_span_loop c.pools c.values c.explicit c.clients c.classes
      c.subnets c.recognized c.host c.default_lease c.maximum_lease c.lease_requests
      c.offer_hold_ms c.decline_probation_s c.unicast c.boot_server c.server_name c.boot_file
      c.client_id_bytes_max c.vendor_items c.hardware_clients_max pool code k j)
    (fun k => server.budget.nth_client_span c pool code k)
    (by
      intro k j z hj hz
      rw [server.budget.nth_span_loop]
      simp only [(len_lt c.explicit j).2 hj, ↓reduceIte, index_ok c.explicit j hj, bind_ok, hz]
      by_cases hc : c.explicit.val[j.val].code = code <;> simp [hc])
    (by
      intro k j hj
      have hn : ¬ j < Slice.len c.explicit := fun h => by have := (len_lt c.explicit j).1 h; omega
      rw [server.budget.nth_span_loop]
      simp only [hn, ↓reduceIte])
    i 0#usize (by simp)
  simp only [show (0#usize : Usize).val = 0 from rfl, List.drop_zero] at h
  unfold server.budget.nth_span DhcpServerBcast.allSpans
  exact nth_append _ _ _ _ i h.1 fun hl => by
    obtain ⟨k', hk', hrun⟩ := h.2 hl
    exact ⟨k', hk', by rw [hrun, nth_client_span_eq]⟩

/-- `nth_span` below the count: the `i`th configured value. -/
theorem nth_span_at (c : server.config.Config) (pool : Usize) (code : U8) (i : Usize)
    (hi : i.val < (DhcpServerBcast.allSpans c pool code).length) :
    server.budget.nth_span c pool code i = ok ((DhcpServerBcast.allSpans c pool code)[i.val]'hi) := by
  rw [nth_span_eq, List.getElem?_eq_getElem hi]
  rfl

end DhcpServerBudget
