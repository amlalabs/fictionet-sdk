import DhcpEngine.Effect.Server.Table.SameKey

/-! # `table::is_offer`, the one place proofs read it

`is_offer o pool key address xid`: offer row `o` is the offer of `address`
to `key` on pool row `pool` for transaction `xid` (RFC 2131 section 4.3.2: a
REQUEST answering an offer names its server, address and 'xid').

Form: straight-line (one outcome). `is_offer_eq` is its equation lemma. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerView

set_option autoImplicit false

namespace DhcpServerEffect

/-- Whether offer row `o` is the offer of `address` to `key` on pool row
`pool` for transaction `xid`. -/
def offerAt (pool : Usize) (key : server.Key) (address xid : U32) (o : server.Offer) : Bool :=
  decide (o.pool = pool) && decide (o.address = address) && decide (o.xid = xid) &&
    decide (keyOf o.key = keyOf key)

/-- The effect lemma of `table::is_offer`, on keys of at most 255 octets. -/
theorem is_offer_eq (o : server.Offer) (pool : Usize) (key : server.Key) (address xid : U32)
    (ho : o.key.length.val ≤ 255) (hk : key.length.val ≤ 255) :
    server.table.is_offer o pool key address xid = ok (offerAt pool key address xid o) := by
  unfold server.table.is_offer offerAt
  by_cases hp : o.pool = pool
  · by_cases ha : o.address = address
    · by_cases hx : o.xid = xid
      · simp [hp, ha, hx, same_key_eq _ _ ho hk]
      · simp [hp, ha, hx]
    · simp [hp, ha]
  · simp [hp]

end DhcpServerEffect
