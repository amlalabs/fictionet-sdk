import DhcpEngine.Record.Address
import DhcpEngine.Effect.Server.Table.Active
import DhcpEngine.Lemmas.Server.Lib

/-! # `table::sole_holder`, the one place proofs read it

`sole_holder rows i now`: when row `i` holds a live lease (`active`), no row
before it holds a live lease of the same address (RFC 2131 section 4.3.1:
an address is bound to at most one client at a time).

Form: a check answering a `Bool`. `sole_holder_true` is the iff for `true`;
every other run answers `false`. -/

open Aeneas Aeneas.Std Result
open fictionet_engine_dhcp

set_option autoImplicit false

namespace DhcpServerEffect

/-- The effect lemma of `table::sole_holder`. -/
theorem sole_holder_true (rows : Slice server.Binding) (i : Usize) (now : U64)
    (hi : i.val < rows.val.length) :
    server.table.sole_holder rows i now = ok true ↔
      (activeAt rows.val[i.val] now.val = true →
        ∀ j (hj : j < i.val), ¬ (activeAt (rows.val[j]'(by omega)) now.val = true ∧
          (rows.val[j]'(by omega)).address = rows.val[i.val].address)) := by
  unfold server.table.sole_holder
  simp only [index_ok rows i hi, bind_ok, active_eq]
  cases ha : activeAt rows.val[i.val] now.val
  · simp
  · simp only [↓reduceIte]
    have h := all_loop i.val (by have := rows.property; omega)
      (server.table.sole_holder_loop rows i now rows.val[i.val])
      (fun j hj => ¬ (activeAt (rows.val[j]'(by omega)) now.val = true ∧
        (rows.val[j]'(by omega)).address = rows.val[i.val].address))
      (by
        intro j z hj hz
        rw [server.table.sole_holder_loop]
        simp only [(UScalar.lt_equiv j i).2 hj, ↓reduceIte, index_ok rows j (by omega), bind_ok,
          DhcpAddress.eq_eq, active_eq, ite_false_true, Bool.and_eq_true, decide_eq_true_eq, hz])
      (by
        intro j hj
        have hn : ¬ j < i := fun h => by have := (UScalar.lt_equiv j i).1 h; omega
        rw [server.table.sole_holder_loop]
        simp only [hn, ↓reduceIte])
      0#usize
    rw [h]
    exact ⟨fun hall _ j hj => hall j hj (Nat.zero_le _), fun hall j hj _ => hall trivial j hj⟩

end DhcpServerEffect
