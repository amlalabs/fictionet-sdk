import FictionetEngineDhcp

/-! # `receive::zero_seconds`, the one place proofs read it

`zero_seconds d`: `d` is a lease of no seconds.

Form: a `Bool` check, one equation lemma per form of `d`:
`zero_seconds_seconds` and `zero_seconds_infinity`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerRecv

/-- `zero_seconds` of a lease of `n` seconds: whether `n` is zero. -/
theorem zero_seconds_seconds (n : U32) :
    server.receive.zero_seconds (.Seconds n) = ok (decide (n = 0#u32)) := by
  unfold server.receive.zero_seconds
  rfl

/-- `zero_seconds` of an infinite lease: no. -/
theorem zero_seconds_infinity : server.receive.zero_seconds .Infinity = ok false := by
  unfold server.receive.zero_seconds
  rfl

end DhcpServerRecv
