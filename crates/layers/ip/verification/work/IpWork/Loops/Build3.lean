import FictionetLayerIpCounted.Ip_build_loop0
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For

/-! A build loop visits at most the remaining places in its input list,
with a caller-supplied uniform bound on the operation of one round. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

variable {M : Type _} {A4 : Type _} {A6 : Type _} {R4 : Type _} {R6 : Type _}
  {Sl : Type _} {Re : Type _} {Ms : Type _} {Mb : Type _} {P4 : Type _} {P6 : Type _}

theorem Ip.build_loop3_rounds_le
    (mem : memory.Memory M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (xs : Slice U128) (ip : Ip M A4 A6 R4 R6 Sl Re Ms Mb P4 P6)
    (active : Bool) (j : Usize) (R : Nat)
    (round : ∀ (h : Host M A4 A6 R4 R6 Sl Re Ms Mb P4 P6) (x : U128),
      Bounded (Host.join_group6 mem h x) R) :
    Bounded (Ip.build_loop3 mem xs ip active j)
      (((Slice.len xs).val - j.val) * (1 + R)) := by
  generalize hk : (Slice.len xs).val - j.val = k
  induction k using Nat.strong_induction_on generalizing ip active j with
  | _ k ih =>
    subst hk
    rw [Ip.build_loop3]
    bound_ite
    · rename_i h
      have hj : j.val < (Slice.len xs).val := by scalar_tac
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next j (Slice.len xs) (by scalar_tac)
      have hstep := Counted.mul_step (1 + R) hnxtv hj
      have IH : ∀ ip active, Bounded (Ip.build_loop3 mem xs ip active nxt)
          (((Slice.len xs).val - nxt.val) * (1 + R)) :=
        fun ip active => ih _ (by scalar_tac) ip active nxt rfl
      clear ih
      bound_done
    · bound_done

end fictionet_layer_ip.Counted
