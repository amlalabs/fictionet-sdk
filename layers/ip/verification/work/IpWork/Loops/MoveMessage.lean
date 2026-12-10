import FictionetLayerIpCounted.icmp_Icmp_move_message_loop
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For

/-! Each copy round reads and writes one byte through the storage callbacks. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

variable {M : Type _} {A4 : Type _} {A6 : Type _} {R4 : Type _} {R6 : Type _}
  {Sl : Type _} {Re : Type _} {Ms : Type _} {Mb : Type _} {P4 : Type _} {P6 : Type _}

theorem icmp.Icmp.move_message_loop_rounds_le
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (bytes : Mb) (m : icmp.Message) (source target j : Usize) :
    Bounded (icmp.Icmp.move_message_loop mem bytes m source target j)
      ((m.len.val - j.val) * 3) := by
  generalize hk : m.len.val - j.val = k
  induction k using Nat.strong_induction_on generalizing bytes j with
  | _ k ih =>
    subst hk
    rw [icmp.Icmp.move_message_loop]
    bound_ite
    · rename_i h
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next j m.len (by scalar_tac)
      have hstep := Counted.mul_step 3 hnxtv (by scalar_tac : j.val < m.len.val)
      have IH : ∀ bytes, Bounded (icmp.Icmp.move_message_loop mem bytes m source target nxt)
          ((m.len.val - nxt.val) * 3) :=
        fun bytes => ih _ (by scalar_tac) bytes nxt rfl
      clear ih
      bound_done
    · bound_done

end fictionet_layer_ip.Counted
