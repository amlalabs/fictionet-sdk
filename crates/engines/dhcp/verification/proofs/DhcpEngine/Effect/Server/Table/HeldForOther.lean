import DhcpEngine.Effect.Server.Table.SameKey

/-! # `table::held_for_other`, the one place proofs read it

`held_for_other o now pool key address`: offer row `o` still holds `address`
at `now` (milliseconds) for a client other than `key` on pool row `pool`
(RFC 2131 section 4.3.1: an offered address is reserved while the offer is
held).

Form: straight-line (one outcome). `held_for_other_eq` is its equation
lemma. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerView
open DhcpAddress (num)

set_option autoImplicit false

namespace DhcpServerEffect

/-- Whether offer row `o` holds `address` at `now` for a client other than
`key` on pool row `pool`. -/
def heldForOther (now : U64) (pool : Usize) (key : server.Key) (address : U32)
    (o : server.Offer) : Bool :=
  !decide (now ≥ o.held_until_ms) && decide (num o.address = address) &&
    (!decide (o.pool = pool) || !decide (keyOf o.key = keyOf key))

/-- The effect lemma of `table::held_for_other`, on keys of at most 255
octets. -/
theorem held_for_other_eq (o : server.Offer) (now : U64) (pool : Usize) (key : server.Key)
    (address : U32) (ho : o.key.length.val ≤ 255) (hk : key.length.val ≤ 255) :
    server.table.held_for_other o now pool key address =
      ok (heldForOther now pool key address o) := by
  unfold server.table.held_for_other heldForOther
  simp only [DhcpAddress.to_bits_eq, bind_ok]
  by_cases h1 : now ≥ o.held_until_ms
  · simp [h1]
  · by_cases h2 : num o.address = address
    · by_cases h3 : o.pool = pool
      · simp [h1, h2, h3, same_key_eq _ _ ho hk]
      · simp [h1, h2, h3]
    · simp [h1, h2]

end DhcpServerEffect
