import FictionetLayerIpCounted.v4_lower_path_loop
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For

/-! # Work of a fixed-size table traversal -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

theorem v4.lower_path_loop_rounds_le
  {M : Type _} {Clause0_Addresses4 : Type _} {Clause0_Addresses6 : Type _}
  {Clause0_Routes4 : Type _} {Clause0_Routes6 : Type _} {Clause0_Slots :
  Type _} {Clause0_Reassembly : Type _} {Clause0_Messages : Type _}
  {Clause0_MessageBytes : Type _} {Clause0_PathMtu4 : Type _} {Clause0_PathMtu6
  : Type _} (memoryMemoryInst : memory.Memory M Clause0_Addresses4
  Clause0_Addresses6 Clause0_Routes4 Clause0_Routes6 Clause0_Slots
  Clause0_Reassembly Clause0_Messages Clause0_MessageBytes Clause0_PathMtu4
  Clause0_PathMtu6)
  (host : Host M Clause0_Addresses4 Clause0_Addresses6 Clause0_Routes4
  Clause0_Routes6 Clause0_Slots Clause0_Reassembly Clause0_Messages
  Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6)
  (destination : Std.U32) (corrected : Std.U16)
  (plateaus : Array Std.U16 9#usize) (index : Std.Usize) :
    Bounded (v4.lower_path_loop memoryMemoryInst host destination corrected plateaus index)
      (9 - index.val + Host.lower_pmtu4.cost) := by
  generalize hk : 9 - index.val = k
  induction k using Nat.strong_induction_on generalizing index with
  | _ k ih =>
    subst hk
    rw [v4.lower_path_loop]
    have hslice : (lift (Array.to_slice plateaus) : Result (Slice U16)) =
        ok (Array.to_slice plateaus) := rfl
    have hlen : (Slice.len (Array.to_slice plateaus)).val = 9 := by
      simp [Slice.len_val, Array.to_slice, Slice.length]
    bound_bind
    bound_ite
    · rename_i h
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next index 9#usize (by scalar_tac)
      have IH : Bounded (v4.lower_path_loop memoryMemoryInst host destination corrected plateaus nxt)
          (9 - nxt.val + Host.lower_pmtu4.cost) := ih _ (by scalar_tac) nxt rfl
      clear ih
      bound_done
    · bound_done

end fictionet_layer_ip.Counted
