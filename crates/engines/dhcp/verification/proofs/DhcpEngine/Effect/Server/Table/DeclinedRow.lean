import DhcpEngine.Record.Address
import DhcpEngine.Lemmas.Server.Lib

/-! # `table::declined_row`, the one place proofs read it

`declined_row rows len address`: the first of the first `len` declined rows
holding `address` (RFC 2131 section 4.3.3: an address a client declined is
not offered again), none when no such row.

Form: branching. `declined_row_effect` is its iff; `declined_row_ok` reads a
run. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp
open DhcpAddress (num)

set_option autoImplicit false

namespace DhcpServerEffect

/-- Whether declined row `d` holds `address`. -/
def declinedAt (address : U32) (d : server.Declined) : Bool := decide (num d.address = address)

/-- `declined_row` answers, and its answer is the first row holding the
address. -/
theorem declined_row_ok (rows : Slice server.Declined) (len : Usize) (address : U32)
    (hlen : len.val ≤ rows.val.length) :
    ∃ r, server.table.declined_row rows len address = ok r ∧
      FirstAt (rows.val.take len.val) (declinedAt address) 0 r := by
  have h := find_loop_below rows.val len.val hlen rows.property (declinedAt address)
    (server.table.declined_row_loop rows len address)
    (by
      intro i z hi hz
      rw [server.table.declined_row_loop]
      simp only [(UScalar.lt_equiv i len).2 hi, ↓reduceIte, index_ok rows i (by omega), bind_ok,
        DhcpAddress.to_bits_eq, hz, declinedAt, decide_eq_true_eq])
    (by
      intro i hi
      have hn : ¬ i < len := fun h => by have := (UScalar.lt_equiv i len).1 h; omega
      rw [server.table.declined_row_loop]
      simp only [hn, ↓reduceIte])
    0#usize
  have h0 : (0#usize).val = 0 := rfl
  rw [h0] at h
  unfold server.table.declined_row
  exact h

/-- The effect lemma of `table::declined_row`. -/
theorem declined_row_effect (rows : Slice server.Declined) (len : Usize) (address : U32)
    (hlen : len.val ≤ rows.val.length) (r : Option Usize) :
    server.table.declined_row rows len address = ok r ↔
      FirstAt (rows.val.take len.val) (declinedAt address) 0 r :=
  find_iff (declined_row_ok rows len address hlen) r

end DhcpServerEffect
