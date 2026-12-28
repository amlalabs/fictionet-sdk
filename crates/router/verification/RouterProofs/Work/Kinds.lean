import FictionetRouterCounted.kinds_same
import FictionetRouterCounted.kinds_same_family
import FictionetRouterCounted.kinds_is_broadcast_of
import FictionetRouterCounted.kinds_is_v4
import FictionetRouterCounted.kinds_is_link_local
import FictionetRouterCounted.kinds_is_group_of_routers
import FictionetRouterCounted.kinds_anycast_of
import FictionetRouterCounted.kinds_is_group
import FictionetRouterCounted.kinds_may_hold
import FictionetRouterCounted.kinds_is_unicast
import FictionetRouterCounted.kinds_is_group_of_link
import IpWork.Loops.AddrsValid
import CoreProofs.Lemmas.CountedBound

/-! # Work bounds for `kinds`

Constant and length-parameterized counted work bounds for all address and
prefix predicates in `router/src/kinds.rs`. -/

open Aeneas Aeneas.Std Result Counted fictionet_router

set_option autoImplicit false

namespace RouterProofs.Work.Kinds

theorem may_hold_work (addrs4 : Slice fictionet_layer_ip.Cidr4)
    (addrs6 : Slice fictionet_layer_ip.Cidr6) :
    Bounded (Counted.kinds.may_hold addrs4 addrs6)
      (2 + (Slice.len addrs4).val * (2 + (Slice.len addrs4).val * 2) + (Slice.len addrs6).val) := by
  unfold Counted.kinds.may_hold fictionet_layer_ip.Counted.Ip.addrs_valid
  have h0 := fictionet_layer_ip.Counted.Ip.addrs_valid_loop0_rounds_le addrs4 true 0#usize
  have h1 := fictionet_layer_ip.Counted.Ip.addrs_valid_loop1_rounds_le addrs6
  refine Bounded.bind_tick_sub (Bounded.bind_tick_sub ?_ (by omega)) (by omega)
  exact (Bounded.bind h0 fun ok1 => h1 ok1 0#usize).mono (by
    have hzero : (0#usize : Usize).val = 0 := rfl
    simp only [hzero, Nat.sub_zero, Slice.len_val, Slice.length]
    omega)

theorem may_hold_work_le (addrs4 : Slice fictionet_layer_ip.Cidr4)
    (addrs6 : Slice fictionet_layer_ip.Cidr6) {N4 N6 : Nat}
    (h4 : addrs4.length ≤ N4) (h6 : addrs6.length ≤ N6) :
    Bounded (Counted.kinds.may_hold addrs4 addrs6)
      (2 + N4 * (2 + N4 * 2) + N6) := by
  refine (may_hold_work addrs4 addrs6).mono ?_
  have hl4 : (Slice.len addrs4).val ≤ N4 := by rw [Slice.len_val]; exact h4
  have hl6 : (Slice.len addrs6).val ≤ N6 := by rw [Slice.len_val]; exact h6
  have hmul : (Slice.len addrs4).val * (2 + (Slice.len addrs4).val * 2) ≤ N4 * (2 + N4 * 2) :=
    Nat.mul_le_mul hl4 (Nat.add_le_add_left (Nat.mul_le_mul_right 2 hl4) 2)
  omega

/-- Constant step bound for `kinds::is_unicast`. -/
noncomputable def isUnicastCost : Nat :=
  1 + max fictionet_layer_ip.Counted.routes.is_unicast4.cost 3

theorem is_unicast_work (a : fictionet_core.addresses.Address) :
    Bounded (Counted.kinds.is_unicast a) isUnicastCost := by
  unfold Counted.kinds.is_unicast isUnicastCost
  apply Bounded.bind_tick
  cases a with
  | V4 arr =>
    apply Bounded.bind_lift
    intro i _
    exact (fictionet_layer_ip.Counted.routes.is_unicast4.bounded i).mono (by omega)
  | V6 arr =>
    apply Bounded.bind_lift
    intro s hs
    apply Bounded.bind_lift
    intro i _
    apply Bounded.bind_lift
    intro s1 hs1
    have h4 : s.length ≤ 0 := by
      simp only [Std.lift, ok.injEq] at hs
      subst hs
      simp [Slice.length, Array.val_to_slice]
    have h6 : s1.length ≤ 1 := by
      simp only [Std.lift, ok.injEq] at hs1
      subst hs1
      simp [Slice.length, Array.val_to_slice]
    exact (may_hold_work_le s s1 h4 h6).mono (by omega)

end RouterProofs.Work.Kinds
