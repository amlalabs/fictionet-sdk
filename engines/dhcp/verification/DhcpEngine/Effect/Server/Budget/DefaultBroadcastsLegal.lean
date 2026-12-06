import DhcpEngine.Lemmas.Server.Budget.Scans

/-! # `budget::default_broadcasts_legal`, the one place proofs read it

`default_broadcasts_legal config`: when the server recognizes option 28
(`Codes.has`), `broadcast_legal` accepts every pool's subnet broadcast
address (its network with every host bit set).

Form: a check answering a `Bool`. `default_broadcasts_legal_true` is the iff
for `true`; every other run answers `false`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect

set_option autoImplicit false

namespace DhcpServerBudget

/-- The effect lemma of `budget::default_broadcasts_legal`. -/
theorem default_broadcasts_legal_true (c : server.config.Config) :
    server.budget.default_broadcasts_legal c = ok true ↔
      ∃ r, Codes.has c.recognized 28#u8 = ok r ∧ (r = true →
        ∀ j (hj : j < c.pools.val.length),
          server.budget.broadcast_legal c (c.pools.val[j].network ||| ~~~ c.pools.val[j].mask) =
            ok true) := by
  have hloop : ∀ (i : Usize) (acc : Bool),
      server.budget.default_broadcasts_legal_loop c.pools c.values c.explicit c.clients
        c.classes c.subnets c.recognized c.host c.default_lease c.maximum_lease c.lease_requests
        c.offer_hold_ms c.decline_probation_s c.unicast c.boot_server c.server_name c.boot_file
        c.client_id_bytes_max c.vendor_items c.hardware_clients_max i acc = ok true ↔
      acc = true ∧ ∀ u : Usize, i.val ≤ u.val → u.val < c.pools.val.length →
        ∃ hu : u.val < c.pools.val.length, server.budget.broadcast_legal c
          (c.pools.val[u.val].network ||| ~~~ c.pools.val[u.val].mask) = ok true :=
    and_loop c.pools.val.length c.pools.property
      (fun i acc => server.budget.default_broadcasts_legal_loop c.pools c.values c.explicit
        c.clients c.classes c.subnets c.recognized c.host c.default_lease c.maximum_lease
        c.lease_requests c.offer_hold_ms c.decline_probation_s c.unicast c.boot_server
        c.server_name c.boot_file c.client_id_bytes_max c.vendor_items c.hardware_clients_max i acc)
      (fun u bb => ∃ hu : u.val < c.pools.val.length, server.budget.broadcast_legal c
          (c.pools.val[u.val].network ||| ~~~ c.pools.val[u.val].mask) = ok bb)
      (by
        intro i z acc hi hz
        rw [server.budget.default_broadcasts_legal_loop]
        simp only [(len_lt c.pools i).2 hi, ↓reduceIte, index_ok c.pools i hi, bind_ok, lift, hz]
        rw [bind_ok_iff]
        constructor
        · rintro ⟨bb, hbb, hl⟩
          exact ⟨bb, ⟨hi, hbb⟩, hl⟩
        · rintro ⟨bb, ⟨_, hbb⟩, hl⟩
          exact ⟨bb, hbb, hl⟩)
      (by
        intro i acc hi
        have hn : ¬ i < Slice.len c.pools := fun h => by have := (len_lt c.pools i).1 h; omega
        rw [server.budget.default_broadcasts_legal_loop]
        simp only [hn, ↓reduceIte])
  unfold server.budget.default_broadcasts_legal
  rw [bind_ok_iff]
  constructor
  · rintro ⟨r, hr, h⟩
    refine ⟨r, hr, fun hrt j hj => ?_⟩
    subst hrt
    simp only [↓reduceIte] at h
    obtain ⟨-, hall⟩ := (hloop 0#usize true).1 h
    obtain ⟨u, hu⟩ := usize_of c.pools j hj
    obtain ⟨_, hb⟩ := hall u (by simp) (by omega)
    subst hu
    exact hb
  · rintro ⟨r, hr, hall⟩
    refine ⟨r, hr, ?_⟩
    cases r
    · simp
    · simp only [↓reduceIte]
      exact (hloop 0#usize true).2 ⟨rfl, fun u _ hu => ⟨hu, hall rfl u.val hu⟩⟩

end DhcpServerBudget
