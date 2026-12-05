import FictionetEngineDns

/-! # `reply::truncation`, the one place proofs read it

`truncation` is what a truncated reply decides by the channel it came on
(RFC 2181 section 9): over UDP the lookup moves to TCP, over TCP it fails.
`truncation_eq` states it as the closed form `truncationOf`; it is the only
proof that unfolds `reply.truncation`. -/

open Aeneas Aeneas.Std Result fictionet_engine_dns

set_option autoImplicit false
set_option linter.unusedSimpArgs false

namespace DnsEffect.Reply

/-- What a truncated reply on `route` decides. -/
def truncationOf (route : Route) : reply.HeaderAction :=
  match route with
  | .Udp _ _ => .Tcp
  | .Tcp _ => .Truncated

/-- The effect lemma of `reply::truncation`. -/
theorem truncation_eq (route : Route) :
    reply.truncation route = ok (truncationOf route) := by
  cases route <;> rfl

theorem truncationOf_udp (l r : Endpoint) : truncationOf (.Udp l r) = .Tcp := rfl

theorem truncationOf_tcp (key : U64) : truncationOf (.Tcp key) = .Truncated := rfl

end DnsEffect.Reply
