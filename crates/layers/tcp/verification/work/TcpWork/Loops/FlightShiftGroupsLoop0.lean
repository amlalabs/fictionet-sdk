import FictionetLayerTcpCounted.flight_shift_groups_loop0
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For

/-! # Rounds of `flight.shift_groups_loop0`

One index a round below `len`: at most `5` steps a round. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem flight.shift_groups_loop0_rounds_le (groups : Slice assemble.Run) (head : Std.Usize)
    (capacity : Std.Usize) (len : Std.Usize) (shift : Std.Usize) («at» : Std.Usize) :
    Bounded (flight.shift_groups_loop0 groups head capacity len shift «at») (((len).val - «at».val)
        * 5) := by
  generalize hk : (len).val - «at».val = k
  induction k using Nat.strong_induction_on generalizing groups head capacity shift «at» with
  | _ k ih =>
  subst hk
  rw [flight.shift_groups_loop0]
  bound_ite
  · rename_i h
    obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next «at» (len) (by scalar_tac)
    have IH : ∀ groups head capacity shift, Bounded (flight.shift_groups_loop0 groups head capacity
        len shift nxt) (((len).val - nxt.val) * 5) :=
      fun groups head capacity shift => ih _ (by scalar_tac) groups head capacity shift nxt rfl
    clear ih
    bound_done
  · bound_done

end fictionet_layer_tcp.Counted
