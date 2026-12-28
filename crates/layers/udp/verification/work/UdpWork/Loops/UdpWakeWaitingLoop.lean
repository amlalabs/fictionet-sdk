import FictionetLayerUdpCounted.Udp_wake_waiting_loop
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For

/-! # Rounds of `Udp.wake_waiting_loop`

One row a round: at most `2` steps a round. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_udp.Counted

theorem Udp.wake_waiting_loop_rounds_le {X M P R AD : Type _} (mem : memory.Memory X M P R AD) (t : R)
    (count at_ : Usize) :
    Bounded (Udp.wake_waiting_loop mem t count at_) ((count.val - at_.val) * 2 + 0) := by
  generalize hk : count.val - at_.val = k
  induction k using Nat.strong_induction_on generalizing at_ with
  | _ k ih =>
  subst hk
  rw [Udp.wake_waiting_loop]
  bound_ite
  · obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next at_ count (by scalar_tac)
    have IH := ih _ (by scalar_tac) nxt rfl
    clear ih
    bound_done
  · bound_done

end fictionet_layer_udp.Counted
