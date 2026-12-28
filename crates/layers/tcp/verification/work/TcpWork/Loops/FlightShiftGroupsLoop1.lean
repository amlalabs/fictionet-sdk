import FictionetLayerTcpCounted.flight_shift_groups_loop0
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For

/-! # Rounds of `flight.shift_groups_loop1`

One index a round down from `at` to `after1`: at most `5` steps a round
(the step, two `flight.index`, `flight.load` and `flight.store`). -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem flight.shift_groups_loop1_rounds_le (groups : Slice assemble.Run) (head : Std.Usize)
    (capacity : Std.Usize) (after1 : Std.Usize) (shift : Std.Usize) («at» : Std.Usize) :
    Bounded (flight.shift_groups_loop1 groups head capacity after1 shift «at»)
      ((«at».val - after1.val) * 5) := by
  generalize hk : «at».val - after1.val = k
  induction k using Nat.strong_induction_on generalizing groups «at» with
  | _ k ih =>
  subst hk
  rw [flight.shift_groups_loop1]
  bound_ite
  · rename_i h
    obtain ⟨nxt, hnxt, -⟩ :=
      Library.ok_of_spec (UScalar.sub_spec (x := «at») (y := 1#usize) (by scalar_tac))
    have hnxtv := Counted.uscalar_sub_ok hnxt
    have IH : ∀ groups, Bounded (flight.shift_groups_loop1 groups head capacity after1 shift nxt)
        ((nxt.val - after1.val) * 5) :=
      fun groups => ih _ (by scalar_tac) groups nxt rfl
    clear ih
    bound_done
  · bound_done

end fictionet_layer_tcp.Counted
