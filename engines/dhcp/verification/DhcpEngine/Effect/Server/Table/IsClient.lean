import DhcpEngine.Effect.Server.Table.SameKey

/-! # `table::is_client`, the one place proofs read it

`is_client b pool key`: row `b` is the binding of `key` on pool row `pool`
(the same pool row and the same identity, `same_key`).

Form: straight-line (one outcome). `is_client_eq` is its equation lemma. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerView

set_option autoImplicit false

namespace DhcpServerEffect

/-- The effect lemma of `table::is_client`, on keys of at most 255 octets. -/
theorem is_client_eq (b : server.Binding) (pool : Usize) (key : server.Key)
    (hb : b.key.length.val ≤ 255) (hk : key.length.val ≤ 255) :
    server.table.is_client b pool key = ok (decide (b.pool = pool ∧ keyOf b.key = keyOf key)) := by
  unfold server.table.is_client
  by_cases hp : b.pool = pool
  · subst hp
    simp [same_key_eq _ _ hb hk]
  · have hne : (b.pool != pool) = true := by simpa using hp
    simp only [hne, ↓reduceIte, hp, false_and, decide_false]

end DhcpServerEffect
