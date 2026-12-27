import DhcpEngine.Effect.Server.Table.HeldForOther
import DhcpEngine.Lemmas.Server.Lib

/-! # `table::offered_elsewhere`, the one place proofs read it

`offered_elsewhere rows len now pool key address`: some one of the first
`len` offer rows still holds `address` for another client
(`held_for_other`).

Form: straight-line (one outcome). `offered_elsewhere_eq` is its equation
lemma. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerView

set_option autoImplicit false

namespace DhcpServerEffect

/-- The effect lemma of `table::offered_elsewhere`, on keys of at most 255
octets. -/
theorem offered_elsewhere_eq (rows : Slice server.Offer) (len : Usize) (now : U64) (pool : Usize)
    (key : server.Key) (address : U32) (hlen : len.val ≤ rows.val.length)
    (hrows : ∀ o ∈ rows.val.take len.val, o.key.length.val ≤ 255) (hk : key.length.val ≤ 255) :
    server.table.offered_elsewhere rows len now pool key address =
      ok ((rows.val.take len.val).any (heldForOther now pool key address)) := by
  have hl : (rows.val.take len.val).length = len.val := by rw [List.length_take]; omega
  have h := any_loop (rows.val.take len.val) (by have := rows.property; omega)
    (heldForOther now pool key address)
    (server.table.offered_elsewhere_loop rows len now pool key address)
    (by
      intro i z hi hz
      rw [hl] at hi
      have ho : rows.val[i.val].key.length.val ≤ 255 :=
        hrows _ (List.mem_iff_getElem.mpr ⟨i.val, by rw [hl]; exact hi, by simp⟩)
      rw [server.table.offered_elsewhere_loop]
      simp only [(UScalar.lt_equiv i len).2 hi, ↓reduceIte, index_ok rows i (by omega), bind_ok,
        held_for_other_eq _ now pool key address ho hk, hz, List.getElem_take])
    (by
      intro i hi
      rw [hl] at hi
      have hn : ¬ i < len := fun h => by have := (UScalar.lt_equiv i len).1 h; omega
      rw [server.table.offered_elsewhere_loop]
      simp only [hn, ↓reduceIte])
    0#usize
  have h0 : (0#usize).val = 0 := rfl
  rw [h0, List.drop_zero] at h
  unfold server.table.offered_elsewhere
  exact h

end DhcpServerEffect
