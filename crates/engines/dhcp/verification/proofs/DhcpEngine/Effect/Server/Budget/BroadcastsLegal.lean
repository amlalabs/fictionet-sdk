import DhcpEngine.Lemmas.Server.Budget.Scans

/-! # `budget::broadcasts_legal`, the one place proofs read it

`broadcasts_legal config`: on every pool, the configured broadcast addresses
(`configured_broadcasts_legal`) and the default one (`default_broadcast_legal`)
are legal.

Form: a check answering a `Bool`. `broadcasts_legal_true` is the iff for
`true`; every other run answers `false`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect

set_option autoImplicit false

namespace DhcpServerBudget

/-- The effect lemma of `budget::broadcasts_legal`. -/
theorem broadcasts_legal_true (c : server.config.Config) :
    server.budget.broadcasts_legal c = ok true ↔ ∀ pool : Usize, pool.val < c.pools.val.length →
      server.budget.configured_broadcasts_legal c pool = ok true ∧
        server.budget.default_broadcast_legal c pool = ok true := by
  have h := and_loop c.pools.val.length c.pools.property
    (fun i acc => server.budget.broadcasts_legal_loop c.pools c.values c.explicit c.clients c.classes
        c.subnets c.recognized c.host c.default_lease c.maximum_lease c.lease_requests
        c.offer_hold_ms c.decline_probation_s c.unicast c.boot_server c.server_name c.boot_file
        c.client_id_bytes_max c.vendor_items c.hardware_clients_max i acc)
    (fun u b => ∃ x y, server.budget.configured_broadcasts_legal c u = ok x ∧
      server.budget.default_broadcast_legal c u = ok y ∧ b = (x && y))
    (by
      intro i z acc hi hz
      rw [server.budget.broadcasts_legal_loop]
      simp only [(len_lt c.pools i).2 hi, ↓reduceIte, hz, bind_ok, bind_ok_iff]
      constructor
      · rintro ⟨x, hx, y, hy, hl⟩
        exact ⟨_, ⟨x, y, hx, hy, rfl⟩, hl⟩
      · rintro ⟨_, ⟨x, y, hx, hy, rfl⟩, hl⟩
        exact ⟨x, hx, y, hy, hl⟩)
    (by
      intro i acc hi
      have hn : ¬ i < Slice.len c.pools := fun h => by have := (len_lt c.pools i).1 h; omega
      rw [server.budget.broadcasts_legal_loop]
      simp only [hn, ↓reduceIte])
    0#usize true
  refine h.trans ⟨fun ⟨_, hall⟩ u hu => ?_, fun hall => ⟨rfl, fun u _ hu => ?_⟩⟩
  · obtain ⟨x, y, hx, hy, hxy⟩ := hall u (by simp) hu
    obtain ⟨rfl, rfl⟩ := Bool.and_eq_true_iff.1 hxy.symm
    exact ⟨hx, hy⟩
  · exact ⟨true, true, (hall u hu).1, (hall u hu).2, rfl⟩

end DhcpServerBudget
