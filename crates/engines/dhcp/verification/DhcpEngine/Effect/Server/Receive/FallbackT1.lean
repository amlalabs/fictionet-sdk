import DhcpEngine.Effect.Server.Receive.FixedFinite
import DhcpEngine.Effect.Server.Receive.LeaseHalf

/-! # `receive::fallback_t1`, the one place proofs read it

`fallback_t1 lease c2 b`: the T1 the server picks when it picks T1: half
the finite T2 the reply carries and the server does not pick
(`fixed_finite`), else `lease_half`.

Form: straight-line. `fallback_t1_eq` is its equation lemma, with the
answer `fallbackT1Of lease c2 b`. It is the only proof that unfolds
`receive::fallback_t1`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerRecv

/-- What `fallback_t1` answers. -/
def fallbackT1Of (lease : Duration) (c2 : Bool) (b : server.select.Timer) : Duration :=
  match fixedFiniteOf c2 b with
  | none => leaseHalfOf lease c2
  | some y => .Seconds (halfWord y.val)

/-- The effect lemma of `receive::fallback_t1`. -/
theorem fallback_t1_eq (lease : Duration) (c2 : Bool) (b : server.select.Timer) :
    server.receive.fallback_t1 lease c2 b = ok (fallbackT1Of lease c2 b) := by
  unfold server.receive.fallback_t1 fallbackT1Of
  rw [fixed_finite_eq, bind_ok]
  cases fixedFiniteOf c2 b with
  | none => exact lease_half_eq lease c2
  | some y => simp only [div_two_eq, bind_ok]

end DhcpServerRecv
