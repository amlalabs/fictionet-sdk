import FictionetLayerIpCounted.Host_is_direct4
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For

/-! # Work of an address table walk with one accumulated flag -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

theorem Host.is_direct4_at_loop_rounds_le (n : Usize) (source destination : U32)
    (addresses : Slice Cidr4) (j : Usize) (direct : Bool) :
    Bounded (Host.is_direct4_at_loop n source destination addresses j direct)
      ((n.val - j.val) * 2) := by
  generalize hk : n.val - j.val = k
  induction k using Nat.strong_induction_on generalizing j direct with
  | _ k ih =>
    subst hk
    rw [Host.is_direct4_at_loop]
    bound_ite
    · rename_i h
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next j n (by scalar_tac)
      have IH : ∀ d, Bounded (Host.is_direct4_at_loop n source destination addresses nxt d)
          ((n.val - nxt.val) * 2) :=
        fun d => ih _ (by scalar_tac) nxt d rfl
      clear ih
      bound_done
    · bound_done

end fictionet_layer_ip.Counted
