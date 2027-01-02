import CoreProofs.Lemmas.Loop.For
import FictionetLayerIpCounted.icmp_Icmp_drop_to_loop
import IpWork.Waits

/-! # Work of dropping the messages to one next hop -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted.icmp.Icmp

variable {M A4 A6 R4 R6 Sl Re Ms Mb P4 P6 : Type} {mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}
  {q next : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6}

/-- The most work of one round of `drop_to`. -/
noncomputable def dropToRound : Nat := 2 + 2 * icmp.Icmp.place.cost + icmp.same_hop.cost + moveWork

private theorem drop_to_loop_work (waits : Waits mem q) (hop : fictionet_core.addresses.Address) (end_ kept i : Usize) :
    Bounded (drop_to_loop mem q hop end_ kept i) ((q.len.val - i.val) * dropToRound) := by
  generalize hk : q.len.val - i.val = k
  induction k using Nat.strong_induction_on generalizing q end_ kept i with
  | _ k ih =>
    subst hk
    rw [drop_to_loop]
    bound_ite
    · have more : i.val < q.len.val := by scalar_tac
      obtain ⟨after, on, value⟩ := Loop.loopIndex_next i q.len more
      have move := fun source target => move_message.work waits source target end_
      have later {source target mid next cost} (kept)
          (run : (move_message mem q source target end_).run = ok ((mid, next), cost)) :
          Bounded (drop_to_loop mem next hop mid kept after) ((q.len.val - after.val) * dropToRound) := by
        obtain ⟨same, still⟩ := move_message_keeps run
        have len : next.len = q.len := by rw [same]
        simpa only [len] using ih _ (by rw [len]; omega) (still waits) mid kept after rfl
      have stay := fun end_ kept => ih _ (by omega) waits end_ kept after rfl
      clear ih
      rw [Counted.mul_step dropToRound value more]
      generalize (q.len.val - after.val) * dropToRound = rest at later stay ⊢
      unfold dropToRound
      bound_walk_split
      bound_prep
      all_goals omega
    · bound_done

theorem drop_to.work (waits : Waits mem q) (hop : fictionet_core.addresses.Address) :
    Bounded (drop_to mem q hop) (1 + icmp.Icmp.head.cost + icmp.Icmp.keep.cost + q.len.val * dropToRound) := by
  have loop := fun end_ => drop_to_loop_work waits hop end_ 0#usize 0#usize
  rw [show (0#usize : Usize).val = 0 from rfl, Nat.sub_zero] at loop
  unfold drop_to
  bound_done

end fictionet_layer_ip.Counted.icmp.Icmp
