import FictionetLayerTcpCounted.flight_write_parts_loop
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For

/-! # Rounds of `flight.write_parts_loop`

One index a round below the parts' length: at most `5` steps a round (the
step, `flight.PacketRun.pack` and `flight.index`). -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem flight.write_parts_loop_rounds_le (groups : Slice assemble.Run) (head : Std.Usize)
    (capacity : Std.Usize) (parts : Slice flight.PacketRun) (una : Std.U64) («at» : Std.Usize)
    (j : Std.Usize) :
    Bounded (flight.write_parts_loop groups head capacity parts una «at» j)
      ((parts.length - j.val) * 5) := by
  generalize hk : parts.length - j.val = k
  induction k using Nat.strong_induction_on generalizing groups «at» j with
  | _ k ih =>
  subst hk
  rw [flight.write_parts_loop]
  dsimp only
  bound_ite
  · rename_i h
    obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next j (Slice.len parts) (by scalar_tac)
    have IH : ∀ groups «at», Bounded (flight.write_parts_loop groups head capacity parts una «at»
        nxt) ((parts.length - nxt.val) * 5) :=
      fun groups «at» => ih _ (by scalar_tac) groups «at» nxt rfl
    clear ih
    bound_done
  · bound_done

end fictionet_layer_tcp.Counted
