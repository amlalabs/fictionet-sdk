import DhcpEngine.Effect.Server.Table.IsOffer
import DhcpEngine.Lemmas.Server.Lib

/-! # `table::offer_row`, the one place proofs read it

`offer_row rows len pool key address xid`: the first of the first `len`
offer rows that `is_offer` accepts.

Form: branching. `offer_row_effect` is its iff; `offer_row_ok` reads a run. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpServerView

set_option autoImplicit false

namespace DhcpServerEffect

/-- On keys of at most 255 octets, `offer_row` answers, and its answer is the
first row holding the offer. -/
theorem offer_row_ok (rows : Slice server.Offer) (len pool : Usize) (key : server.Key)
    (address xid : U32) (hlen : len.val ≤ rows.val.length)
    (hrows : ∀ o ∈ rows.val.take len.val, o.key.length.val ≤ 255) (hk : key.length.val ≤ 255) :
    ∃ r, server.table.offer_row rows len pool key address xid = ok r ∧
      FirstAt (rows.val.take len.val) (offerAt pool key address xid) 0 r := by
  have h := find_loop_below rows.val len.val hlen rows.property (offerAt pool key address xid)
    (server.table.offer_row_loop rows len pool key address xid)
    (by
      intro i z hi hz
      have ho : rows.val[i.val].key.length.val ≤ 255 :=
        hrows _ (List.mem_iff_getElem.mpr ⟨i.val, by rw [List.length_take]; omega, by simp⟩)
      rw [server.table.offer_row_loop]
      simp only [(UScalar.lt_equiv i len).2 hi, ↓reduceIte, index_ok rows i (by omega), bind_ok,
        is_offer_eq _ pool key address xid ho hk, hz])
    (by
      intro i hi
      have hn : ¬ i < len := fun h => by have := (UScalar.lt_equiv i len).1 h; omega
      rw [server.table.offer_row_loop]
      simp only [hn, ↓reduceIte])
    0#usize
  have h0 : (0#usize).val = 0 := rfl
  rw [h0] at h
  unfold server.table.offer_row
  exact h

/-- The effect lemma of `table::offer_row`, on keys of at most 255 octets. -/
theorem offer_row_effect (rows : Slice server.Offer) (len pool : Usize) (key : server.Key)
    (address xid : U32) (hlen : len.val ≤ rows.val.length)
    (hrows : ∀ o ∈ rows.val.take len.val, o.key.length.val ≤ 255) (hk : key.length.val ≤ 255)
    (r : Option Usize) :
    server.table.offer_row rows len pool key address xid = ok r ↔
      FirstAt (rows.val.take len.val) (offerAt pool key address xid) 0 r :=
  find_iff (offer_row_ok rows len pool key address xid hlen hrows hk) r

end DhcpServerEffect
