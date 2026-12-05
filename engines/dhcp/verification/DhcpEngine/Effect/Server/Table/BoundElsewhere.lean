import DhcpEngine.Effect.Server.Table.BoundToOther
import DhcpEngine.Lemmas.Server.Lib

/-! # `table::bound_elsewhere`, the one place proofs read it

`bound_elsewhere rows len pool key address now`: some one of the first
`len` rows holds a live lease of `address` for another client
(`bound_to_other`).

Form: straight-line (one outcome). `bound_elsewhere_eq` is its equation
lemma. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerEffect

/-- The effect lemma of `table::bound_elsewhere`, on keys of at most 255
octets. -/
theorem bound_elsewhere_eq (rows : Slice server.Binding) (len pool : Usize) (key : server.Key)
    (address : U32) (now : U64) (hlen : len.val ≤ rows.val.length)
    (hrows : ∀ b ∈ rows.val.take len.val, b.key.length.val ≤ 255) (hk : key.length.val ≤ 255) :
    server.table.bound_elsewhere rows len pool key address now =
      ok ((rows.val.take len.val).any (boundToOtherOf pool key address now.val)) := by
  have hl : (rows.val.take len.val).length = len.val := by rw [List.length_take]; omega
  have h := any_loop (rows.val.take len.val) (by have := rows.property; omega)
    (boundToOtherOf pool key address now.val)
    (server.table.bound_elsewhere_loop rows len pool key address now)
    (by
      intro i z hi hz
      rw [hl] at hi
      have hb : rows.val[i.val].key.length.val ≤ 255 :=
        hrows _ (List.mem_iff_getElem.mpr ⟨i.val, by rw [hl]; exact hi, by simp⟩)
      rw [server.table.bound_elsewhere_loop]
      simp only [(UScalar.lt_equiv i len).2 hi, ↓reduceIte, index_ok rows i (by omega), bind_ok,
        bound_to_other_eq _ pool key address now hb hk, hz, List.getElem_take])
    (by
      intro i hi
      rw [hl] at hi
      have hn : ¬ i < len := fun h => by have := (UScalar.lt_equiv i len).1 h; omega
      rw [server.table.bound_elsewhere_loop]
      simp only [hn, ↓reduceIte])
    0#usize
  have h0 : (0#usize).val = 0 := rfl
  rw [h0, List.drop_zero] at h
  unfold server.table.bound_elsewhere
  exact h

end DhcpServerEffect
