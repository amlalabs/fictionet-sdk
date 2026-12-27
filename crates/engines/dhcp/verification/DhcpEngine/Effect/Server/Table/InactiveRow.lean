import DhcpEngine.Effect.Server.Table.Active
import DhcpEngine.Lemmas.Server.Lib

/-! # `table::inactive_row`, the one place proofs read it

`inactive_row rows len now`: the first of the first `len` binding rows that
holds no live lease at `now` (`active`), a row the server may reuse.

Form: branching. `inactive_row_effect` is its iff; `inactive_row_ok` reads a
run. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerEffect

/-- `inactive_row` answers, and its answer is the first row with no live
lease. -/
theorem inactive_row_ok (rows : Slice server.Binding) (len : Usize) (now : U64)
    (hlen : len.val ≤ rows.val.length) :
    ∃ r, server.table.inactive_row rows len now = ok r ∧
      FirstAt (rows.val.take len.val) (fun b => !activeAt b now.val) 0 r := by
  have h := find_loop_below rows.val len.val hlen rows.property (fun b => !activeAt b now.val)
    (server.table.inactive_row_loop rows len now)
    (by
      intro i z hi hz
      rw [server.table.inactive_row_loop]
      simp only [(UScalar.lt_equiv i len).2 hi, ↓reduceIte, index_ok rows i (by omega), bind_ok,
        active_eq, hz]
      cases activeAt rows.val[i.val] now.val <;> rfl)
    (by
      intro i hi
      have hn : ¬ i < len := fun h => by have := (UScalar.lt_equiv i len).1 h; omega
      rw [server.table.inactive_row_loop]
      simp only [hn, ↓reduceIte])
    0#usize
  have h0 : (0#usize).val = 0 := rfl
  rw [h0] at h
  unfold server.table.inactive_row
  exact h

/-- The effect lemma of `table::inactive_row`. -/
theorem inactive_row_effect (rows : Slice server.Binding) (len : Usize) (now : U64)
    (hlen : len.val ≤ rows.val.length) (r : Option Usize) :
    server.table.inactive_row rows len now = ok r ↔
      FirstAt (rows.val.take len.val) (fun b => !activeAt b now.val) 0 r :=
  find_iff (inactive_row_ok rows len now hlen) r

end DhcpServerEffect
