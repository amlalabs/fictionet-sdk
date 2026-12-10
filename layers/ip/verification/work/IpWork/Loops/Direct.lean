import FictionetLayerIpCounted.Host_is_direct4_loop
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For

/-! # Work of an address table walk with two accumulated flags -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

theorem Host.is_direct4_loop_rounds_le (n : Usize) (source destination : U32)
    (addresses : Slice Cidr4) (j : Usize) (matched direct : Bool) :
    Bounded (Host.is_direct4_loop n source destination addresses j matched direct)
      ((n.val - j.val) * 2) := by
  generalize hk : n.val - j.val = k
  induction k using Nat.strong_induction_on generalizing j matched direct with
  | _ k ih =>
    subst hk
    rw [Host.is_direct4_loop]
    bound_ite
    · rename_i h
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next j n (by scalar_tac)
      have IH : ∀ m d, Bounded (Host.is_direct4_loop n source destination addresses nxt m d)
          ((n.val - nxt.val) * 2) :=
        fun m d => ih _ (by scalar_tac) nxt m d rfl
      clear ih
      bound_done
    · bound_done

end fictionet_layer_ip.Counted
