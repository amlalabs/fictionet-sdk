import DhcpEngine.Effect.Server.Reply.WordOctets

/-! # `select::address_octets`, the one place proofs read it

`address_octets a`: the four octets of address `a`, big-endian; the same
body as `reply::word_octets` (`shifts_eq`).

Form: straight-line (one outcome). `address_octets_eq` is its equation
lemma, with the answer `wordOctets a`. It is the only proof that unfolds
`select::address_octets`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerDraft

/-- The effect lemma of `address_octets`. -/
theorem address_octets_eq (a : U32) :
    server.select.address_octets a = ok (wordOctets a) := by
  unfold server.select.address_octets
  exact shifts_eq a

end DhcpServerDraft
