import DhcpEngine.Lemmas.Server.Budget.Scans

/-! # `budget::broadcast_legal`, the one place proofs read it

`broadcast_legal config pool b`: `legal_broadcast` accepts `b` with the pool's
mask, and with each of the `count_all config pool 1` configured values of
option 1 (`nth_span`, `octets`, `word`).

Form: a check answering a `Bool`. `broadcast_legal_true` is the iff for
`true`; every other run answers `false`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect

set_option autoImplicit false

namespace DhcpServerBudget

/-- The effect lemma of `budget::broadcast_legal`. -/
theorem broadcast_legal_true (c : server.config.Config) (pool : Usize) (b : U32) :
    server.budget.broadcast_legal c pool b = ok true ↔
      ∃ p, Slice.index_usize c.pools pool = ok p ∧
      fictionet_proto_dhcp.dhcp.legal_broadcast (some p.mask) b = ok true ∧
      ∃ n, server.budget.count_all c pool 1#u8 = ok n ∧ ∀ u : Usize, u.val < n.val →
        ∃ sp s m, server.budget.nth_span c pool 1#u8 u = ok sp ∧
          server.config.octets c.values sp = ok s ∧ server.budget.word s = ok m ∧
          fictionet_proto_dhcp.dhcp.legal_broadcast (some m) b = ok true := by
  have hloop : ∀ (n i : Usize) (acc : Bool),
      server.budget.broadcast_legal_loop c.pools c.values c.explicit c.clients c.classes
        c.subnets c.recognized c.host c.default_lease c.maximum_lease c.lease_requests
        c.offer_hold_ms c.decline_probation_s c.unicast c.boot_server c.server_name c.boot_file
        c.client_id_bytes_max c.vendor_items c.hardware_clients_max pool b n acc i = ok true ↔
      acc = true ∧ ∀ u : Usize, i.val ≤ u.val → u.val < n.val →
        ∃ sp s m, server.budget.nth_span c pool 1#u8 u = ok sp ∧
          server.config.octets c.values sp = ok s ∧ server.budget.word s = ok m ∧
          fictionet_proto_dhcp.dhcp.legal_broadcast (some m) b = ok true := by
    intro n
    exact and_loop n.val (by scalar_tac)
      (fun i acc => server.budget.broadcast_legal_loop c.pools c.values c.explicit c.clients
        c.classes c.subnets c.recognized c.host c.default_lease c.maximum_lease c.lease_requests
        c.offer_hold_ms c.decline_probation_s c.unicast c.boot_server c.server_name c.boot_file
        c.client_id_bytes_max c.vendor_items c.hardware_clients_max pool b n acc i)
      (fun u bb => ∃ sp s m, server.budget.nth_span c pool 1#u8 u = ok sp ∧
          server.config.octets c.values sp = ok s ∧ server.budget.word s = ok m ∧
          fictionet_proto_dhcp.dhcp.legal_broadcast (some m) b = ok bb)
      (by
        intro i z acc hi hz
        have hlt : i < n := hi
        rw [server.budget.broadcast_legal_loop]
        simp only [hlt, ↓reduceIte, hz, bind_ok, bind_ok_iff]
        constructor
        · rintro ⟨sp, hsp, s, hs, m, hm, bb, hbb, hl⟩
          exact ⟨bb, ⟨sp, s, m, hsp, hs, hm, hbb⟩, hl⟩
        · rintro ⟨bb, ⟨sp, s, m, hsp, hs, hm, hbb⟩, hl⟩
          exact ⟨sp, hsp, s, hs, m, hm, bb, hbb, hl⟩)
      (by
        intro i acc hi
        have hlt : ¬ i < n := by change ¬ i.val < n.val; omega
        rw [server.budget.broadcast_legal_loop]
        simp only [hlt, ↓reduceIte])
  unfold server.budget.broadcast_legal
  simp only [bind_ok_iff, guard_true, hloop]
  constructor
  · rintro ⟨p, hp, h1, n, hn, -, hall⟩
    exact ⟨p, hp, h1, n, hn, fun u hu => hall u (by simp) hu⟩
  · rintro ⟨p, hp, h1, n, hn, hall⟩
    exact ⟨p, hp, h1, n, hn, trivial, fun u _ hu => hall u hu⟩

end DhcpServerBudget
