import FictionetLayerIpCounted.v4_Host_acquired4_loop
import FictionetLayerIpCounted.v4_reply_target_forbidden_loop
import FictionetLayerIpCounted.v4_on_arrival_net_loop
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For

/-! # Work of address list scans -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

theorem v4.Host.acquired4_loop_rounds_le (c : Config) (n : Usize)
    (x y : U32) (addresses : Slice Cidr4) (j : Usize) :
    Bounded (v4.Host.acquired4_loop c n x y addresses j) ((n.val - j.val) * 8) := by
  generalize hk : n.val - j.val = k
  induction k using Nat.strong_induction_on generalizing j with
  | _ k ih =>
    subst hk
    rw [v4.Host.acquired4_loop]
    bound_ite
    · rename_i h
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next j n (by scalar_tac)
      have IH : Bounded (v4.Host.acquired4_loop c n x y addresses nxt)
          ((n.val - nxt.val) * 8) := ih _ (by scalar_tac) nxt rfl
      clear ih
      bound_done
    · bound_done

theorem v4.reply_target_forbidden_loop_rounds_le (n : Usize) (target : U32)
    (addresses : Slice Cidr4) (j : Usize) (bad : Bool) :
    Bounded (v4.reply_target_forbidden_loop n target addresses j bad)
      ((n.val - j.val) * 4) := by
  generalize hk : n.val - j.val = k
  induction k using Nat.strong_induction_on generalizing j bad with
  | _ k ih =>
    subst hk
    rw [v4.reply_target_forbidden_loop]
    bound_ite
    · rename_i h
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next j n (by scalar_tac)
      have IH : ∀ b, Bounded (v4.reply_target_forbidden_loop n target addresses nxt b)
          ((n.val - nxt.val) * 4) := fun b => ih _ (by scalar_tac) nxt b rfl
      clear ih
      bound_done
    · bound_done

theorem v4.on_arrival_net_loop_rounds_le (n : Usize) (gateway : U32)
    (addresses : Slice Cidr4) (j : Usize) (hit : Bool) :
    Bounded (v4.on_arrival_net_loop n gateway addresses j hit)
      ((n.val - j.val) * 2) := by
  generalize hk : n.val - j.val = k
  induction k using Nat.strong_induction_on generalizing j hit with
  | _ k ih =>
    subst hk
    rw [v4.on_arrival_net_loop]
    bound_ite
    · rename_i h
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next j n (by scalar_tac)
      have IH : ∀ b, Bounded (v4.on_arrival_net_loop n gateway addresses nxt b)
          ((n.val - nxt.val) * 2) := fun b => ih _ (by scalar_tac) nxt b rfl
      clear ih
      bound_done
    · bound_done

end fictionet_layer_ip.Counted
