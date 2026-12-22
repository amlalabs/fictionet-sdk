import FictionetLayerIpCounted.icmp_Icmp_on_path4
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For
import FictionetLayerIpCounted.icmp_Icmp_reroute4_loop

/-! The queue walk changes only the stored table, leaving the scan length
fixed. Each round has a constant storage and call cost. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

variable {M : Type _} {A4 : Type _} {A6 : Type _} {R4 : Type _} {R6 : Type _}
  {Sl : Type _} {Re : Type _} {Ms : Type _} {Mb : Type _} {P4 : Type _} {P6 : Type _}

theorem icmp.Icmp.reroute4_loop_rounds_le
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (self : icmp.Icmp M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (source destination : U32) (tos : U8) (gateway : U32) (j : Usize) :
    Bounded (icmp.Icmp.reroute4_loop mem self source destination tos gateway j)
      ((self.len.val - j.val) * (3 + icmp.Icmp.place.cost + icmp.Icmp.on_path4.cost)) := by
  generalize hk : self.len.val - j.val = k
  induction k using Nat.strong_induction_on generalizing self j with
  | _ k ih =>
    subst hk
    rw [icmp.Icmp.reroute4_loop]
    bound_ite
    · rename_i h
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next j self.len (by scalar_tac)
      have hstep := Counted.mul_step (3 + icmp.Icmp.place.cost + icmp.Icmp.on_path4.cost)
        hnxtv (by scalar_tac : j.val < self.len.val)
      have IH : ∀ q, Bounded
          (icmp.Icmp.reroute4_loop mem { self with queue := q } source destination tos gateway nxt)
          ((self.len.val - nxt.val) * (3 + icmp.Icmp.place.cost + icmp.Icmp.on_path4.cost)) :=
        fun q => ih _ (by scalar_tac) { self with queue := q } nxt rfl
      clear ih
      bound_done
    · bound_done

end fictionet_layer_ip.Counted
