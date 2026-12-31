import IpWork.ReassemblyScans
import FictionetLayerIpCounted.Ip_unplaced

/-! # Work of `Ip::unplaced`: at most two walks over the slots -/

open Aeneas Aeneas.Std Result Counted

counted_work fictionet_layer_ip.Counted.icmp.Icmp.waiting

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

theorem reasm.Reassembly.more_free_than_loop_rounds_le (count : Usize) (slots : Slice reasm.Slot) (left j : Usize) :
    Bounded (reasm.Reassembly.more_free_than_loop count slots left j) (count.val - j.val) := by
  generalize hk : count.val - j.val = k
  induction k using Nat.strong_induction_on generalizing left j with
  | _ k ih =>
    subst hk
    rw [reasm.Reassembly.more_free_than_loop]
    bound_ite
    · obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next j count (by scalar_tac)
      have IH : ∀ l, Bounded (reasm.Reassembly.more_free_than_loop count slots l nxt) (count.val - nxt.val) :=
        fun l => ih _ (by scalar_tac) l nxt rfl
      clear ih
      bound_done
    · bound_done

theorem Ip.unplaced.work {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type _} (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (key : reasm.Key) :
    Bounded (Ip.unplaced mem ip key) (10 + 3 * ip.reasm.count.val) := by
  have walk := reasm.Reassembly.more_free_than_loop_rounds_le ip.reasm.count
  unfold Ip.unplaced reasm.Reassembly.more_free_than
  bound_done

end fictionet_layer_ip.Counted
