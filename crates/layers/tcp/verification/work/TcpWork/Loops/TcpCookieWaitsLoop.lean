import FictionetLayerTcpCounted.Tcp_cookie_waits_loop
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For

/-! # Rounds of `Tcp.cookie_waits_loop`

One index a round below `limit`: at most `(1 + arrive.has.cost + same_ends.cost + after.cost)` steps a round. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

theorem Tcp.cookie_waits_loop_rounds_le (ends : conn.Ends) (places : Slice Owed) (size :
    Std.Usize) («at» : Std.Usize) (seen : Std.Usize) (limit : Std.Usize) :
    Bounded (Tcp.cookie_waits_loop ends places size «at» seen limit) (((limit).val - seen.val)
        * (1 + arrive.has.cost + same_ends.cost + after.cost)) := by
  generalize hk : (limit).val - seen.val = k
  induction k using Nat.strong_induction_on generalizing ends places size «at» seen with
  | _ k ih =>
  subst hk
  rw [Tcp.cookie_waits_loop]
  bound_ite
  · rename_i h
    obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next seen (limit) (by scalar_tac)
    have IH : ∀ ends places size «at», Bounded (Tcp.cookie_waits_loop ends places size «at»
        nxt limit) (((limit).val - nxt.val) * (1 + arrive.has.cost + same_ends.cost + after.cost)) :=
      fun ends places size «at» => ih _ (by scalar_tac) ends places size «at» nxt rfl
    clear ih
    bound_done
  · bound_done

end fictionet_layer_tcp.Counted
