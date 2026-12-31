import DhcpEngine.Lemmas.Server.Lib

/-! # `budget::illegal_broadcast`, the one place proofs read it

`illegal_broadcast config`: the first pool where a configured broadcast address
(`configured_broadcasts_legal`) or the default one (`default_broadcast_legal`) is not legal.

Form: `illegal_broadcast_scans`, over what it finds on a pool. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp fictionet_proto_dhcp
open DhcpServerEffect

set_option autoImplicit false

namespace DhcpServerBudget

/-- What `illegal_broadcast` finds on pool `i`. -/
def poolBroadcasts (c : server.config.Config) (i : Usize) : Result (Option (Option Usize)) := do
  let x ← server.budget.configured_broadcasts_legal c i
  let y ← server.budget.default_broadcast_legal c i
  ok (if x && y then none else some (some i))

/-- The effect lemma of `budget::illegal_broadcast`. -/
theorem illegal_broadcast_scans (c : server.config.Config) :
    Scans c.pools.val.length (fun i _ => poolBroadcasts c i) none
      (server.budget.illegal_broadcast c) :=
  scans c.pools.property
    (server.budget.illegal_broadcast_loop c.pools c.values c.explicit c.clients c.classes c.subnets
      c.rules)
    (fun i z hi hz => by
      rw [server.budget.illegal_broadcast_loop]
      simp only [(len_lt c.pools i).2 hi, ↓reduceIte, hz, poolBroadcasts,
        Std.bind_assoc]
      refine bind_same _ fun x => bind_same _ fun y => ?_
      cases x <;> cases y <;> simp)
    (fun i hi => by
      rw [server.budget.illegal_broadcast_loop, ite_eq_right]
      rw [len_lt]
      omega)

/-- What `illegal_broadcast` checked of pool `i` when it finds none. -/
theorem poolBroadcasts_none {c : server.config.Config} {i : Usize}
    (h : poolBroadcasts c i = ok none) :
    server.budget.configured_broadcasts_legal c i = ok true ∧
      server.budget.default_broadcast_legal c i = ok true := by
  obtain ⟨x, hx, h⟩ := bind_ok_iff.1 h
  obtain ⟨y, hy, h⟩ := bind_ok_iff.1 h
  cases x <;> cases y <;> simp_all

end DhcpServerBudget
