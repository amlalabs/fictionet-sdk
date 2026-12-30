import DhcpEngine.Effect.Server.Table.SameKey

/-! # `table::is_offer`, the one place proofs read it

`is_offer o pool key address`: offer row `o` is the offer of `address`
to `key` on pool row `pool` for this client. A retry can have a fresh identifier.

Form: straight-line (one outcome). `is_offer_eq` is its equation lemma. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerView
open DhcpAddress (num)

set_option autoImplicit false

namespace DhcpServerEffect

/-- Whether offer row `o` is the offer of `address` to `key` on pool row
`pool`. -/
def offerAt (pool : Usize) (key : server.Key) (address : U32) (o : server.Offer) : Bool :=
  decide (o.pool = pool) && decide (num o.address = address) &&
    decide (keyOf o.key = keyOf key)

/-- The effect lemma of `table::is_offer`, on keys of at most 255 octets. -/
theorem is_offer_eq (o : server.Offer) (pool : Usize) (key : server.Key) (address : U32)
    (ho : o.key.length.val ≤ 255) (hk : key.length.val ≤ 255) :
    server.table.is_offer o pool key address = ok (offerAt pool key address o) := by
  unfold server.table.is_offer offerAt
  simp only [DhcpAddress.to_bits_eq, bind_ok]
  by_cases hp : o.pool = pool
  · by_cases ha : num o.address = address
    · simp [hp, ha, same_key_eq _ _ ho hk]
    · simp [hp, ha]
  · simp [hp]

end DhcpServerEffect
