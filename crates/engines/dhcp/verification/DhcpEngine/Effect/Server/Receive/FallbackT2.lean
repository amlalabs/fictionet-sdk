import FictionetEngineDhcp

/-! # `receive::fallback_t2`, the one place proofs read it

`fallback_t2 lease t1`: the T2 the server picks when it picks T2: one
second less than a finite lease; for an infinite lease, one second less
than the wire's infinity after a finite T1, else infinity.

Form: straight-line. `fallback_t2_eq` is its equation lemma, with the
answer `fallbackT2Of lease t1`. It is the only proof that unfolds
`receive::fallback_t2`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerRecv

/-- What `fallback_t2` answers. -/
def fallbackT2Of : Duration → Option Duration → Duration
  | .Seconds n, _ => .Seconds (core.num.U32.saturating_sub n 1#u32)
  | .Infinity, none => .Infinity
  | .Infinity, some (.Seconds _) => .Seconds 4294967294#u32
  | .Infinity, some .Infinity => .Infinity

/-- The effect lemma of `receive::fallback_t2`. -/
theorem fallback_t2_eq (lease : Duration) (t1 : Option Duration) :
    server.receive.fallback_t2 lease t1 = ok (fallbackT2Of lease t1) := by
  unfold server.receive.fallback_t2
  rcases lease with n | _ <;> rcases t1 with _ | (x | _) <;> simp [lift, fallbackT2Of]

end DhcpServerRecv
