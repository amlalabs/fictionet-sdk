import DhcpEngine.Lemmas.Server.Budget.Scans

/-! # `budget::configured_broadcasts_legal`, the one place proofs read it

`configured_broadcasts_legal config pool`: `broadcast_legal` accepts each of
the `count_all config pool 28` configured values of option 28 (`nth_span`,
`octets`, `word`).

Form: a check answering a `Bool`. `configured_broadcasts_legal_true` is the
iff for `true`; every other run answers `false`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect

set_option autoImplicit false

namespace DhcpServerBudget

/-- The effect lemma of `budget::configured_broadcasts_legal`. -/
theorem configured_broadcasts_legal_true (c : server.config.Config) (pool : Usize) :
    server.budget.configured_broadcasts_legal c pool = ok true ↔
      ∃ n, server.budget.count_all c pool 28#u8 = ok n ∧ ∀ u : Usize, u.val < n.val →
        ∃ sp s w, server.budget.nth_span c pool 28#u8 u = ok sp ∧
          server.config.octets c.values sp = ok s ∧ server.budget.word s = ok w ∧
          server.budget.broadcast_legal c pool w = ok true := by
  have hloop : ∀ (n i : Usize) (acc : Bool),
      server.budget.configured_broadcasts_legal_loop c.pools c.values c.explicit c.clients
        c.classes c.subnets c.recognized c.host c.default_lease c.maximum_lease c.lease_requests
        c.offer_hold_ms c.decline_probation_s c.unicast c.boot_server c.server_name c.boot_file
        c.client_id_bytes_max c.vendor_items c.hardware_clients_max pool n i acc = ok true ↔
      acc = true ∧ ∀ u : Usize, i.val ≤ u.val → u.val < n.val →
        ∃ sp s w, server.budget.nth_span c pool 28#u8 u = ok sp ∧
          server.config.octets c.values sp = ok s ∧ server.budget.word s = ok w ∧
          server.budget.broadcast_legal c pool w = ok true := by
    intro n
    exact and_loop n.val (by scalar_tac)
      (fun i acc => server.budget.configured_broadcasts_legal_loop c.pools c.values c.explicit
        c.clients c.classes c.subnets c.recognized c.host c.default_lease c.maximum_lease
        c.lease_requests c.offer_hold_ms c.decline_probation_s c.unicast c.boot_server
        c.server_name c.boot_file c.client_id_bytes_max c.vendor_items c.hardware_clients_max pool n i acc)
      (fun u bb => ∃ sp s w, server.budget.nth_span c pool 28#u8 u = ok sp ∧
          server.config.octets c.values sp = ok s ∧ server.budget.word s = ok w ∧
          server.budget.broadcast_legal c pool w = ok bb)
      (by
        intro i z acc hi hz
        have hlt : i < n := hi
        rw [server.budget.configured_broadcasts_legal_loop]
        simp only [hlt, ↓reduceIte, hz, bind_ok, bind_ok_iff]
        constructor
        · rintro ⟨sp, hsp, s, hs, w, hw, bb, hbb, hl⟩
          exact ⟨bb, ⟨sp, s, w, hsp, hs, hw, hbb⟩, hl⟩
        · rintro ⟨bb, ⟨sp, s, w, hsp, hs, hw, hbb⟩, hl⟩
          exact ⟨sp, hsp, s, hs, w, hw, bb, hbb, hl⟩)
      (by
        intro i acc hi
        have hlt : ¬ i < n := by change ¬ i.val < n.val; omega
        rw [server.budget.configured_broadcasts_legal_loop]
        simp only [hlt, ↓reduceIte])
  unfold server.budget.configured_broadcasts_legal
  rw [bind_ok_iff]
  simp only [hloop]
  constructor
  · rintro ⟨n, hn, -, hall⟩
    exact ⟨n, hn, fun u hu => hall u (by simp) hu⟩
  · rintro ⟨n, hn, hall⟩
    exact ⟨n, hn, trivial, fun u _ hu => hall u hu⟩

end DhcpServerBudget
