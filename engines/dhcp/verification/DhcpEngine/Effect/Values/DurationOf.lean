import FictionetEngineDhcp.Groups.Duration
import FictionetEngineDhcp.Groups.duration_of

/-! # `duration_of`, the one place proofs read it

Form: one equation lemma (`duration_of_eq`), since the call always answers.

A 32-bit lease-time word as a duration: all ones is infinity (RFC 2132
§9.2), any other word that many seconds (`durationOf`). `duration_of_eq` is
the only proof that unfolds `duration_of`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpEffect

/-- The duration a lease-time word means. -/
def durationOf (w : U32) : Duration :=
  if w = 4294967295#u32 then .Infinity else .Seconds w

/-- The effect lemma of `duration_of`. -/
theorem duration_of_eq (w : U32) : duration_of w = ok (durationOf w) := by
  unfold duration_of durationOf
  split <;> rfl

end DhcpEffect
