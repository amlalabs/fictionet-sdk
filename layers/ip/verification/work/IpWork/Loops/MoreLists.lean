import FictionetLayerIpCounted.v6_Host_own6_loop
import FictionetLayerIpCounted.reasm_Reassembly_first_free_loop
import FictionetLayerIpCounted.reasm_Reassembly_oldest_loop
import FictionetLayerIpCounted.reasm_same_key
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For
import FictionetLayerIpCounted.reasm_Reassembly_open
import FictionetLayerIpCounted.reasm_Reassembly_find_loop

/-! # Work bounds of storage list scans -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

theorem v6.Host.own6_loop_rounds_le (n : Usize) (addr : U128)
    (addrs : Slice Cidr6) (j : Usize) :
    Bounded (v6.Host.own6_loop n addr addrs j) (n.val - j.val) := by
  generalize hk : n.val - j.val = k
  induction k using Nat.strong_induction_on generalizing j with
  | _ k ih =>
    subst hk
    rw [v6.Host.own6_loop]
    bound_ite
    · rename_i h
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next j n (by scalar_tac)
      have IH : Bounded (v6.Host.own6_loop n addr addrs nxt) (n.val - nxt.val) :=
        ih _ (by scalar_tac) nxt rfl
      clear ih
      bound_done
    · bound_done

theorem reasm.Reassembly.oldest_loop_rounds_le (n : Usize)
    (slots : Slice reasm.Slot) (best : Usize) (earliest : U64) (j : Usize) :
    Bounded (reasm.Reassembly.oldest_loop n slots best earliest j) (n.val - j.val) := by
  generalize hk : n.val - j.val = k
  induction k using Nat.strong_induction_on generalizing j best earliest with
  | _ k ih =>
    subst hk
    rw [reasm.Reassembly.oldest_loop]
    bound_ite
    · rename_i h
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next j n (by scalar_tac)
      have IH : ∀ best' earliest', Bounded (reasm.Reassembly.oldest_loop n slots best' earliest' nxt)
          (n.val - nxt.val) := fun best' earliest' => ih _ (by scalar_tac) best' earliest' nxt rfl
      clear ih
      bound_done
    · bound_done

theorem reasm.Reassembly.first_free_loop_rounds_le (n : Usize)
    (slots : Slice reasm.Slot) (j : Usize) :
    Bounded (reasm.Reassembly.first_free_loop n slots j) (n.val - j.val) := by
  generalize hk : n.val - j.val = k
  induction k using Nat.strong_induction_on generalizing j with
  | _ k ih =>
    subst hk
    rw [reasm.Reassembly.first_free_loop]
    bound_ite
    · rename_i h
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next j n (by scalar_tac)
      have IH : Bounded (reasm.Reassembly.first_free_loop n slots nxt) (n.val - nxt.val) :=
        ih _ (by scalar_tac) nxt rfl
      clear ih
      bound_done
    · bound_done

theorem reasm.Reassembly.find_loop_rounds_le (n : Usize) (key : reasm.Key)
    (slots : Slice reasm.Slot) (j : Usize) :
    Bounded (reasm.Reassembly.find_loop n key slots j) ((n.val - j.val) * 2) := by
  generalize hk : n.val - j.val = k
  induction k using Nat.strong_induction_on generalizing j with
  | _ k ih =>
    subst hk
    rw [reasm.Reassembly.find_loop]
    bound_ite
    · rename_i h
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next j n (by scalar_tac)
      have IH : Bounded (reasm.Reassembly.find_loop n key slots nxt)
          ((n.val - nxt.val) * 2) := ih _ (by scalar_tac) nxt rfl
      clear ih
      bound_done
    · bound_done

end fictionet_layer_ip.Counted
