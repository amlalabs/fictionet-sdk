import FictionetLayerIpCounted.reasm_HEAD
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For
import FictionetLayerIpCounted.reasm_Reassembly_new_loop

/-! # Initialization rounds

Each round clears one slot's marker array. The marker array is no longer
than the data size reserved for that slot. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

theorem reasm.Reassembly.new_loop_rounds_le
    {M : Type _} {Clause0_Addresses4 : Type _} {Clause0_Addresses6 : Type _}
    {Clause0_Routes4 : Type _} {Clause0_Routes6 : Type _} {Clause0_Slots : Type _}
    {Clause0_Reassembly : Type _} {Clause0_Messages : Type _}
    {Clause0_MessageBytes : Type _} {Clause0_PathMtu4 : Type _} {Clause0_PathMtu6 : Type _}
    (memoryMemoryInst : memory.Memory M Clause0_Addresses4 Clause0_Addresses6
      Clause0_Routes4 Clause0_Routes6 Clause0_Slots Clause0_Reassembly Clause0_Messages
      Clause0_MessageBytes Clause0_PathMtu4 Clause0_PathMtu6)
    (n dataMax : Usize) (octets : Clause0_Reassembly) (j : Usize) :
    Bounded (reasm.Reassembly.new_loop memoryMemoryInst n dataMax octets j)
      ((n.val - j.val) * (4 + dataMax.val)) := by
  generalize hk : n.val - j.val = k
  induction k using Nat.strong_induction_on generalizing octets j with
  | _ k ih =>
    subst hk
    rw [reasm.Reassembly.new_loop]
    bound_ite
    · rename_i h
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next j n (by scalar_tac)
      have hstep := Counted.mul_step (4 + dataMax.val) hnxtv (by scalar_tac : j.val < n.val)
      have IH : ∀ bytes, Bounded
          (reasm.Reassembly.new_loop memoryMemoryInst n dataMax bytes nxt)
          ((n.val - nxt.val) * (4 + dataMax.val)) :=
        fun bytes => ih _ (by scalar_tac) bytes nxt rfl
      have hceil : ∀ q, core.num.Usize.div_ceil dataMax 8#usize = ok q →
          q.val ≤ dataMax.val := by
        intro q hq
        have hs := core.num.Usize.div_ceil.spec_bounds dataMax 8#usize (by scalar_tac)
        rw [hq, WP.spec_ok] at hs
        have hhi := hs.2
        scalar_tac
      clear ih
      bound_done
    · bound_done

end fictionet_layer_ip.Counted
