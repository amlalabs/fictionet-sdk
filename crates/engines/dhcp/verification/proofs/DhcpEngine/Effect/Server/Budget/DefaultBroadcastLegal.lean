import DhcpEngine.Effect.BroadcastAddress
import DhcpEngine.Lemmas.Server.Lib

/-! # `budget::default_broadcast_legal`, the one place proofs read it

`default_broadcast_legal config pool`: when the server recognizes option 28
(`Codes.has`), `broadcast_legal` accepts the pool's subnet broadcast address
(`broadcastAddress`).

Form: a check answering a `Bool`. `default_broadcast_legal_true` is the iff
for `true`; every other run answers `false`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerEffect

set_option autoImplicit false

namespace DhcpServerBudget

/-- The effect lemma of `budget::default_broadcast_legal`. -/
theorem default_broadcast_legal_true (c : server.config.Config) (pool : Usize) :
    server.budget.default_broadcast_legal c pool = ok true ↔
      ∃ r, Codes.has c.rules.recognized 28#u8 = ok r ∧ (r = true →
        ∃ p, Slice.index_usize c.pools pool = ok p ∧
          server.budget.broadcast_legal c pool
            (DhcpEffect.broadcastAddress p.network p.mask) = ok true) := by
  unfold server.budget.default_broadcast_legal
  rw [bind_ok_iff]
  refine exists_congr fun r => and_congr_right fun _ => ?_
  cases r <;> simp [DhcpEffect.broadcast_address_eq, bind_ok_iff]

end DhcpServerBudget
