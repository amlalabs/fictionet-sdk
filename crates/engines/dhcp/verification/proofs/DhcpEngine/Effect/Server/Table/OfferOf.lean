import DhcpEngine.Record.Address
import DhcpEngine.Lemmas.Server.Lib

/-! # `table::offer_of`, the one place proofs read it

`offer_of rows len address`: the first of the first `len` offer rows of
`address`, none when no such row.

Form: branching. `offer_of_effect` is its iff; `offer_of_ok` reads a run. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpAddress (num)

set_option autoImplicit false

namespace DhcpServerEffect

/-- Whether offer row `o` offers `address`. -/
def offerOfAt (address : U32) (o : server.Offer) : Bool := decide (num o.address = address)

/-- `offer_of` answers, and its answer is the first row of the address. -/
theorem offer_of_ok (rows : Slice server.Offer) (len : Usize) (address : U32)
    (hlen : len.val ≤ rows.val.length) :
    ∃ r, server.table.offer_of rows len address = ok r ∧
      FirstAt (rows.val.take len.val) (offerOfAt address) 0 r := by
  have h := find_loop_below rows.val len.val hlen rows.property (offerOfAt address)
    (server.table.offer_of_loop rows len address)
    (by
      intro i z hi hz
      rw [server.table.offer_of_loop]
      simp only [(UScalar.lt_equiv i len).2 hi, ↓reduceIte, index_ok rows i (by omega), bind_ok,
        DhcpAddress.to_bits_eq, hz, offerOfAt, decide_eq_true_eq])
    (by
      intro i hi
      have hn : ¬ i < len := fun h => by have := (UScalar.lt_equiv i len).1 h; omega
      rw [server.table.offer_of_loop]
      simp only [hn, ↓reduceIte])
    0#usize
  have h0 : (0#usize).val = 0 := rfl
  rw [h0] at h
  unfold server.table.offer_of
  exact h

/-- The effect lemma of `table::offer_of`. -/
theorem offer_of_effect (rows : Slice server.Offer) (len : Usize) (address : U32)
    (hlen : len.val ≤ rows.val.length) (r : Option Usize) :
    server.table.offer_of rows len address = ok r ↔
      FirstAt (rows.val.take len.val) (offerOfAt address) 0 r :=
  find_iff (offer_of_ok rows len address hlen) r

end DhcpServerEffect
