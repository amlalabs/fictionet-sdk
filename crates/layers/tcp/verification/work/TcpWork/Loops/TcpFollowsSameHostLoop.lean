import FictionetLayerTcpCounted.Tcp_follows_same_host_loop
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For

/-! # Rounds of `Tcp.follows_same_host_loop`

One earlier reply a round: its place read and its address compared. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_tcp.Counted

variable {M Bf Rn Rw Ow : Type} (mem : memory.Memory M Bf Rn Rw Ow)

theorem Tcp.follows_same_host_loop_rounds_le (self : Tcp M Bf Rn Rw Ow) (nth : Std.Usize) (ends : conn.Ends)
    (earlier : Std.Usize) :
    Bounded (Tcp.follows_same_host_loop mem self nth ends earlier) (5 * (nth.val - earlier.val)) := by
  generalize hk : nth.val - earlier.val = k
  induction k using Nat.strong_induction_on generalizing earlier with
  | _ k ih =>
  subst hk
  rw [Tcp.follows_same_host_loop]
  bound_ite
  · obtain ⟨next, more, nextVal⟩ := Loop.loopIndex_next earlier nth (by scalar_tac)
    have IH := ih _ (by scalar_tac) next rfl
    clear ih
    bound_done
  · bound_done

end fictionet_layer_tcp.Counted
