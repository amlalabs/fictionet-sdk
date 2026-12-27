import FictionetLayerTcpCounted.flight_count_non_empty_loop
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For

/-! # Rounds of `flight.count_non_empty_loop`

One index a round below the parts' length: one step a round. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem flight.count_non_empty_loop_rounds_le (parts : Slice flight.PacketRun)
    (count : Std.Usize) (i : Std.Usize) :
    Bounded (flight.count_non_empty_loop parts count i) ((parts.length - i.val) * 1) := by
  generalize hk : parts.length - i.val = k
  induction k using Nat.strong_induction_on generalizing count i with
  | _ k ih =>
  subst hk
  rw [flight.count_non_empty_loop]
  bound_ite
  · rename_i h
    obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next i (Slice.len parts) (by scalar_tac)
    have IH : ∀ count, Bounded (flight.count_non_empty_loop parts count nxt)
        ((parts.length - nxt.val) * 1) :=
      fun count => ih _ (by scalar_tac) count nxt rfl
    clear ih
    bound_done
  · bound_done

end fictionet_layer_tcp.Counted
