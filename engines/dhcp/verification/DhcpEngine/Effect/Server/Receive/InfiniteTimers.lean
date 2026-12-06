import DhcpEngine.Effect.Server.Receive.FiniteInOrder

/-! # `receive::infinite_timers`, the one place proofs read it

`infinite_timers t1 t2`: the timers of an infinite lease: the configured
ones when both are finite and in order (`finite_in_order`), else both
infinite.

Form: straight-line. `infinite_timers_eq` is its equation lemma, with the
answer `infiniteTimersOf t1 t2`. It is the only proof that unfolds
`receive::infinite_timers`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerRecv

/-- What `infinite_timers` answers. -/
def infiniteTimersOf (t1 t2 : Option Duration) : Option Duration × Option Duration :=
  if finiteInOrder t1 t2 = true then (t1, t2) else (some .Infinity, some .Infinity)

/-- The effect lemma of `receive::infinite_timers`. -/
theorem infinite_timers_eq (t1 t2 : Option Duration) :
    server.receive.infinite_timers t1 t2 = ok (infiniteTimersOf t1 t2) := by
  unfold server.receive.infinite_timers infiniteTimersOf
  rw [finite_in_order_eq, bind_ok]
  cases finiteInOrder t1 t2 <;> rfl

end DhcpServerRecv
