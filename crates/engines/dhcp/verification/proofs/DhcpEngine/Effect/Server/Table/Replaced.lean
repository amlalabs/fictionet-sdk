import DhcpEngine.Effect.Server.Table.SameKey

/-! # `table::replaced`, the one place proofs read it

`replaced o pool key address`: a new offer of `address` to `key` on pool
row `pool` replaces offer row `o` when `o` offers the same address or is
the client's offer on the same pool (`same_key`).

Form: straight-line (one outcome). `replaced_eq` is its equation lemma. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerView
open DhcpAddress (num)

set_option autoImplicit false

namespace DhcpServerEffect

/-- Whether offer row `o` stays when an offer of `address` to `key` on pool
row `pool` is held: it offers another address, and is not the client's
offer on that pool. -/
def replacedKept (pool : Usize) (key : server.Key) (address : U32) (o : server.Offer) : Bool :=
  !(decide (num o.address = address) || (decide (o.pool = pool) && decide
    (keyOf o.key = keyOf key)))

/-- The effect lemma of `table::replaced`, on keys of at most 255 octets. -/
theorem replaced_eq (o : server.Offer) (pool : Usize) (key : server.Key) (address : U32)
    (ho : o.key.length.val ≤ 255) (hk : key.length.val ≤ 255) :
    server.table.replaced o pool key address = ok (!replacedKept pool key address o) := by
  unfold server.table.replaced replacedKept
  simp only [DhcpAddress.to_bits_eq, bind_ok]
  by_cases ha : num o.address = address
  · simp [ha]
  · by_cases hp : o.pool = pool
    · simp [ha, hp, same_key_eq _ _ ho hk]
    · have hne : (o.pool != pool) = true := by simpa using hp
      simp [ha, hp, hne]

end DhcpServerEffect
