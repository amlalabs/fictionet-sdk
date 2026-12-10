import FictionetLayerIpCounted.Ip_addrs_valid_loop0_loop0
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For

/-! # Bounds for address list validation -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_layer_ip.Counted

theorem Ip.addrs_valid_loop0_loop0_rounds_le (addrs4 : Slice Cidr4)
    (valid : Bool) (addr : U32) (j : Usize) :
    Bounded (Ip.addrs_valid_loop0_loop0 addrs4 valid addr j)
      (((Slice.len addrs4).val - j.val) * 2) := by
  generalize hk : (Slice.len addrs4).val - j.val = k
  induction k using Nat.strong_induction_on generalizing valid addr j with
  | _ k ih =>
    subst hk
    rw [Ip.addrs_valid_loop0_loop0]
    bound_ite
    · rename_i h
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next j (Slice.len addrs4) (by scalar_tac)
      have IH : ∀ v a, Bounded (Ip.addrs_valid_loop0_loop0 addrs4 v a nxt)
          (((Slice.len addrs4).val - nxt.val) * 2) :=
        fun v a => ih _ (by scalar_tac) v a nxt rfl
      clear ih
      bound_done
    · bound_done

theorem Ip.addrs_valid_loop1_rounds_le (addrs6 : Slice Cidr6) (valid : Bool) (j : Usize) :
    Bounded (Ip.addrs_valid_loop1 addrs6 valid j) ((Slice.len addrs6).val - j.val) := by
  generalize hk : (Slice.len addrs6).val - j.val = k
  induction k using Nat.strong_induction_on generalizing valid j with
  | _ k ih =>
    subst hk
    rw [Ip.addrs_valid_loop1]
    bound_ite
    · rename_i h
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next j (Slice.len addrs6) (by scalar_tac)
      have IH : ∀ v, Bounded (Ip.addrs_valid_loop1 addrs6 v nxt)
          ((Slice.len addrs6).val - nxt.val) :=
        fun v => ih _ (by scalar_tac) v nxt rfl
      clear ih
      bound_done
    · bound_done

theorem Ip.addrs_valid_loop0_rounds_le (addrs4 : Slice Cidr4) (valid : Bool) (j : Usize) :
    Bounded (Ip.addrs_valid_loop0 addrs4 valid j)
      (((Slice.len addrs4).val - j.val) * (2 + (Slice.len addrs4).val * 2)) := by
  generalize hk : (Slice.len addrs4).val - j.val = k
  induction k using Nat.strong_induction_on generalizing valid j with
  | _ k ih =>
    subst hk
    rw [Ip.addrs_valid_loop0]
    bound_ite
    · rename_i h
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next j (Slice.len addrs4) (by scalar_tac)
      have IH : ∀ v, Bounded (Ip.addrs_valid_loop0 addrs4 v nxt)
          (((Slice.len addrs4).val - nxt.val) * (2 + (Slice.len addrs4).val * 2)) :=
        fun v => ih _ (by scalar_tac) v nxt rfl
      have hstep : ((Slice.len addrs4).val - j.val) * (2 + (Slice.len addrs4).val * 2) =
          ((Slice.len addrs4).val - nxt.val) * (2 + (Slice.len addrs4).val * 2) +
            (2 + (Slice.len addrs4).val * 2) :=
        Counted.mul_step _ hnxtv (by scalar_tac)
      have inner := Ip.addrs_valid_loop0_loop0_rounds_le addrs4
      clear ih
      bound_done
    · bound_done

end fictionet_layer_ip.Counted
