import RouterProofs.Work.Common
import RouterProofs.Work.Interface.GivenAddrs
import RouterProofs.Effect.Places.Config
import FictionetLayerIpCounted.routes_select_source4_loop
import FictionetLayerIpCounted.routes_select_source6
import FictionetLayerIpCounted.routes_select_source6_avoiding_loop
import FictionetLayerIpCounted.routes_listed6_loop
import FictionetLayerIpCounted.routes_prefer6_avoiding
import FictionetLayerIpCounted.routes_common_prefix_len6_loop
import FictionetLayerIpCounted.routes_is_unicast4
import FictionetLayerIpCounted.routes_scope6
import FictionetLayerIpCounted.mask4
import FictionetCoreCounted.addresses_Address_v4
import FictionetCoreCounted.addresses_Address_v6
import FictionetLayerLinkCounted.nd_Nd_resolved
import FictionetLayerLinkCounted.nd_Nd_assigned_source_loop
import FictionetLayerLinkCounted.nd_Nd_has_tentative_loop
import FictionetRouterCounted.interface_Used_source_for
import FictionetRouterCounted.interface_source_for
import FictionetRouterCounted.interface_Used_neighbor
import FictionetRouterCounted.interface_Used_may_ask
import FictionetRouterCounted.interface_Used_no_source6
import LinkWork.NeighbourCalls
import LinkWork.Deadline
import LinkWork.Loops.TableScans
import LinkLayer.Inv.State.Memory
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For
import Library

/-! # Work bounds for source selection, neighbor lookup, and `may_ask`

Constant step bounds for `select_source4`, `select_source6`, `Used::source_for`,
`interface::source_for`, `Used::neighbor`, and `Used::may_ask` on router ports. -/

open Aeneas Aeneas.Std Result Counted fictionet_router

set_option autoImplicit false

namespace RouterProofs.Work.Interface

/-- Round bound for `routes::common_prefix_len6_loop`. -/
theorem common_prefix_len6_loop_rounds_le (limit : U8) (diff : U128) (n : U8) :
    Bounded (fictionet_layer_ip.Counted.routes.common_prefix_len6_loop limit diff n)
      (limit.val - n.val) := by
  generalize hk : limit.val - n.val = k
  induction k using Nat.strong_induction_on generalizing n with
  | _ k ih =>
    subst hk
    rw [fictionet_layer_ip.Counted.routes.common_prefix_len6_loop]
    bound_ite
    · rename_i h
      have hlt : n.val < limit.val := by scalar_tac
      have hn1 : n.val + 1 ≤ U8.max := by scalar_tac
      have hadd : ∃ nxt : U8, n + 1#u8 = ok nxt ∧ nxt.val = n.val + 1 := by
        obtain ⟨nxt, hok, hval⟩ := Library.ok_of_spec
          (UScalar.add_spec (x := n) (y := 1#u8) (by scalar_tac))
        exact ⟨nxt, hok, hval⟩
      obtain ⟨nxt, hnxt, hnxtv⟩ := hadd
      have IH : Bounded (fictionet_layer_ip.Counted.routes.common_prefix_len6_loop limit diff nxt)
          (limit.val - nxt.val) := ih _ (by omega) nxt rfl
      clear ih
      bound_done
    · bound_done

/-- Constant step bound for `routes::common_prefix_len6`. -/
def commonPrefixLen6Cost : Nat := 1 + 128

theorem common_prefix_len6_work (source : U128) (prefix_len : U8) (destination : U128) :
    Bounded (fictionet_layer_ip.Counted.routes.common_prefix_len6 source prefix_len destination)
      commonPrefixLen6Cost := by
  unfold fictionet_layer_ip.Counted.routes.common_prefix_len6 commonPrefixLen6Cost
  apply Bounded.bind_tick
  by_cases hgt : prefix_len > 128#u8
  · simp only [hgt, ↓reduceIte, Counted.c_pure_bind_value]
    apply Bounded.bind_lift
    intro diff _
    exact (common_prefix_len6_loop_rounds_le 128#u8 diff 0#u8).mono (by decide)
  · simp only [hgt, ↓reduceIte, Counted.c_pure_bind_value]
    apply Bounded.bind_lift
    intro diff _
    exact (common_prefix_len6_loop_rounds_le prefix_len diff 0#u8).mono (by scalar_tac)

/-- Round bound for `routes::listed6_loop`. -/
theorem listed6_loop_rounds_le (list : Slice U128) (address : U128) (at_ : Usize) :
    Bounded (fictionet_layer_ip.Counted.routes.listed6_loop list address at_)
      ((Slice.len list).val - at_.val) := by
  generalize hk : (Slice.len list).val - at_.val = k
  induction k using Nat.strong_induction_on generalizing at_ with
  | _ k ih =>
    subst hk
    rw [fictionet_layer_ip.Counted.routes.listed6_loop]
    bound_ite
    · rename_i h
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next at_ (Slice.len list) (by scalar_tac)
      have IH : Bounded (fictionet_layer_ip.Counted.routes.listed6_loop list address nxt)
          ((Slice.len list).val - nxt.val) := ih _ (by scalar_tac) nxt rfl
      clear ih
      bound_done
    · bound_done

/-- Step bound for `routes::listed6`. -/
theorem listed6_work (list : Slice U128) (address : U128) :
    Bounded (fictionet_layer_ip.Counted.routes.listed6 list address) (1 + list.length) := by
  unfold fictionet_layer_ip.Counted.routes.listed6
  apply Bounded.bind_tick
  exact (listed6_loop_rounds_le list address 0#usize).mono (by simp)

/-- Constant step bound for `routes::prefer6_avoiding`. -/
noncomputable def prefer6AvoidingCost : Nat :=
  1 + (3 * fictionet_layer_ip.Counted.routes.scope6.cost +
    3 * fictionet_layer_ip.Counted.routes.label6.cost + 2 * commonPrefixLen6Cost)

theorem prefer6_avoiding_work (sa : fictionet_layer_ip.Cidr6) (da : Bool)
    (sb : fictionet_layer_ip.Cidr6) (db : Bool) (destination : U128) :
    Bounded (fictionet_layer_ip.Counted.routes.prefer6_avoiding sa da sb db destination)
      prefer6AvoidingCost := by
  unfold fictionet_layer_ip.Counted.routes.prefer6_avoiding prefer6AvoidingCost
  have hs := fictionet_layer_ip.Counted.routes.scope6.bounded
  have hl := fictionet_layer_ip.Counted.routes.label6.bounded
  have hc := common_prefix_len6_work
  bound_done_split

/-- Round bound for `routes::select_source4_loop`. -/
theorem select_source4_loop_rounds_le (addresses : Slice fictionet_layer_ip.Cidr4)
    (destination : U32) (limit : Usize) (fv : Bool) (fa : U32) (m : Bool) (bp : U8) (ba : U32)
    (at_ : Usize) :
    Bounded (fictionet_layer_ip.Counted.routes.select_source4_loop addresses destination limit
        fv fa m bp ba at_)
      ((limit.val - at_.val) *
        (1 + fictionet_layer_ip.Counted.routes.is_unicast4.cost +
          fictionet_layer_ip.Counted.mask4.cost)) := by
  generalize hk : limit.val - at_.val = k
  induction k using Nat.strong_induction_on generalizing fv fa m bp ba at_ with
  | _ k ih =>
    subst hk
    rw [fictionet_layer_ip.Counted.routes.select_source4_loop]
    bound_ite
    · rename_i h
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next at_ limit (by scalar_tac)
      have IH : ∀ fv' fa' m' bp' ba',
          Bounded (fictionet_layer_ip.Counted.routes.select_source4_loop addresses destination limit
              fv' fa' m' bp' ba' nxt)
            ((limit.val - nxt.val) *
              (1 + fictionet_layer_ip.Counted.routes.is_unicast4.cost +
                fictionet_layer_ip.Counted.mask4.cost)) :=
        fun fv' fa' m' bp' ba' => ih _ (by scalar_tac) fv' fa' m' bp' ba' nxt rfl
      clear ih
      have hu := fictionet_layer_ip.Counted.routes.is_unicast4.bounded
      have hm := fictionet_layer_ip.Counted.mask4.bounded
      bound_done_split
    · bound_done

/-- Step bound for `routes::select_source4`. -/
theorem select_source4_work (addresses : Slice fictionet_layer_ip.Cidr4) (len : Usize)
    (destination : U32) :
    Bounded (fictionet_layer_ip.Counted.routes.select_source4 addresses len destination)
      (1 + addresses.length *
        (1 + fictionet_layer_ip.Counted.routes.is_unicast4.cost +
          fictionet_layer_ip.Counted.mask4.cost)) := by
  unfold fictionet_layer_ip.Counted.routes.select_source4
  apply Bounded.bind_tick
  by_cases hlt : len < Slice.len addresses
  · simp only [hlt, ↓reduceIte, Counted.c_pure_bind_value]
    exact (select_source4_loop_rounds_le addresses destination len false 0#u32 false 0#u8 0#u32
      0#usize).mono (by
        have hzero : (0#usize : Usize).val = 0 := rfl
        simp only [hzero, Nat.sub_zero]
        have hle : len.val ≤ addresses.length := by scalar_tac
        have := Nat.mul_le_mul_right
          (1 + fictionet_layer_ip.Counted.routes.is_unicast4.cost +
            fictionet_layer_ip.Counted.mask4.cost) hle
        omega)
  · simp only [hlt, ↓reduceIte, Counted.c_pure_bind_value]
    exact (select_source4_loop_rounds_le addresses destination (Slice.len addresses) false 0#u32
      false 0#u8 0#u32 0#usize).mono (by simp)

/-- Round bound for `routes::select_source6_avoiding_loop`. -/
theorem select_source6_avoiding_loop_rounds_le (addresses : Slice fictionet_layer_ip.Cidr6)
    (deprecated : Slice U128) (destination : U128) (limit : Usize)
    (found : Bool) (i : U128) (i1 : U8) (bd : Bool) (at_ : Usize) :
    Bounded (fictionet_layer_ip.Counted.routes.select_source6_avoiding_loop addresses deprecated
        destination limit found i i1 bd at_)
      ((limit.val - at_.val) * (2 + deprecated.length + prefer6AvoidingCost)) := by
  generalize hk : limit.val - at_.val = k
  induction k using Nat.strong_induction_on generalizing found i i1 bd at_ with
  | _ k ih =>
    subst hk
    rw [fictionet_layer_ip.Counted.routes.select_source6_avoiding_loop]
    bound_ite
    · rename_i h
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next at_ limit (by scalar_tac)
      have IH : ∀ f' a' p' d',
          Bounded (fictionet_layer_ip.Counted.routes.select_source6_avoiding_loop addresses
              deprecated destination limit f' a' p' d' nxt)
            ((limit.val - nxt.val) * (2 + deprecated.length + prefer6AvoidingCost)) :=
        fun f' a' p' d' => ih _ (by scalar_tac) f' a' p' d' nxt rfl
      clear ih
      have hl := listed6_work deprecated
      have hp := prefer6_avoiding_work
      rw [show limit.val - at_.val = 1 + (limit.val - nxt.val) by scalar_tac,
        Nat.add_mul, Nat.one_mul]
      bound_done_split
    · bound_done

/-- Step bound for `routes::select_source6`. -/
theorem select_source6_work (addresses : Slice fictionet_layer_ip.Cidr6) (len : Usize)
    (destination : U128) :
    Bounded (fictionet_layer_ip.Counted.routes.select_source6 addresses len destination)
      (2 + addresses.length * (2 + prefer6AvoidingCost)) := by
  unfold fictionet_layer_ip.Counted.routes.select_source6
    fictionet_layer_ip.Counted.routes.select_source6_avoiding
  refine Bounded.bind_tick_sub ?_ (by omega)
  apply Bounded.bind_lift
  intro empty hempty
  have hemp : empty.length = 0 := by
    simp only [Std.lift, Std.Array.empty, ok.injEq] at hempty
    subst hempty
    simp [Array.to_slice, Slice.length]
  refine Bounded.bind_tick_sub ?_ (by omega)
  by_cases hlt : len < Slice.len addresses
  · simp only [hlt, ↓reduceIte, Counted.c_pure_bind_value]
    refine (Bounded.bind (select_source6_avoiding_loop_rounds_le addresses empty destination len
      false 0#u128 0#u8 false 0#usize) fun p => by
        rcases p with ⟨found, i1⟩
        cases found <;> exact Bounded.pure_le _ 0).mono ?_
    have hzero : (0#usize : Usize).val = 0 := rfl
    simp only [hzero, Nat.sub_zero, hemp, Nat.add_zero]
    have hle : len.val ≤ addresses.length := by scalar_tac
    have := Nat.mul_le_mul_right (2 + prefer6AvoidingCost) hle
    omega
  · simp only [hlt, ↓reduceIte, Counted.c_pure_bind_value]
    refine (Bounded.bind (select_source6_avoiding_loop_rounds_le addresses empty destination
      (Slice.len addresses) false 0#u128 0#u8 false 0#usize) fun p => by
        rcases p with ⟨found, i1⟩
        cases found <;> exact Bounded.pure_le _ 0).mono ?_
    have hzero : (0#usize : Usize).val = 0 := rfl
    simp only [hzero, Nat.sub_zero, hemp, Nat.add_zero, Slice.len_val]
    omega

/-- Constant step bound for `Used::source_for`. -/
noncomputable def usedSourceForCost : Nat :=
  1 + (givenAddrsSplitCost +
    max (1 + 8 * (1 + fictionet_layer_ip.Counted.routes.is_unicast4.cost +
            fictionet_layer_ip.Counted.mask4.cost) +
          fictionet_core.Counted.addresses.Address.v4.cost)
        (2 + 8 * (2 + prefer6AvoidingCost) +
          fictionet_core.Counted.addresses.Address.v6.cost))

theorem used_source_for_work {D : Type _} (self : interface.Used D)
    (to_ : fictionet_core.addresses.Address) :
    Bounded (Counted.interface.Used.source_for self to_) usedSourceForCost := by
  unfold Counted.interface.Used.source_for usedSourceForCost
  apply Bounded.bind_tick
  apply Bounded.bind (given_addrs_split_work self.own)
  intro split
  rcases split with ⟨v4, n4, v6, n6⟩
  cases to_ with
  | V4 a =>
    apply Bounded.bind_lift
    intro s hs
    have hslen : s.length = 8 := by
      simp only [Std.lift, ok.injEq] at hs
      subst hs
      simp [Slice.length, Array.val_to_slice, v4.property]
    apply Bounded.bind_lift
    intro dst _
    refine Bounded.bind_sub (select_source4_work s n4 dst) ?_ (by rw [hslen]; omega)
    intro o _ _
    cases o with
    | none => exact Bounded.pure_le _ _
    | some own =>
      exact (Bounded.bind (fictionet_core.Counted.addresses.Address.v4.bounded own)
        fun _ => Bounded.pure _).mono (by rw [hslen]; omega)
  | V6 a =>
    apply Bounded.bind_lift
    intro s hs
    have hslen : s.length = 8 := by
      simp only [Std.lift, ok.injEq] at hs
      subst hs
      simp [Slice.length, Array.val_to_slice, v6.property]
    apply Bounded.bind_lift
    intro dst _
    refine Bounded.bind_sub (select_source6_work s n6 dst) ?_ (by rw [hslen]; omega)
    intro o _ _
    cases o with
    | none => exact Bounded.pure_le _ _
    | some own =>
      exact (Bounded.bind (fictionet_core.Counted.addresses.Address.v6.bounded own)
        fun _ => Bounded.pure _).mono (by rw [hslen]; omega)

/-- Constant step bound for `interface::source_for`. -/
theorem source_for_work {D : Type _} (ports : Slice (interface.Port D)) (port : Usize)
    (to_ : fictionet_core.addresses.Address) :
    Bounded (Counted.interface.source_for ports port to_)
      (1 + Counted.interface.at.cost + usedSourceForCost) := by
  unfold Counted.interface.source_for
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub (Counted.interface.at.bounded ports port) ?_ (by omega)
  intro o _ _
  cases o with
  | none => exact Bounded.pure_le _ _
  | some used => exact (used_source_for_work used to_).mono (by omega)

open RouterProofs.Work.Common

private theorem select_source4_loop_some_of_first_valid (addresses : Slice fictionet_layer_ip.Cidr4)
    (destination : U32) (limit : Usize) (fa : U32) (m : Bool) (bp : U8) (ba : U32)
    (at_ : Usize) {res : Option U32} {c : Nat}
    (hrun : (fictionet_layer_ip.Counted.routes.select_source4_loop addresses destination limit
      true fa m bp ba at_).run = ok (res, c)) : res ≠ none := by
  generalize hk : limit.val - at_.val = k
  induction k using Nat.strong_induction_on generalizing fa m bp ba at_ res c with
  | _ k ih =>
    subst hk
    rw [fictionet_layer_ip.Counted.routes.select_source4_loop] at hrun
    by_cases hlt : at_ < limit
    · simp only [hlt, ↓reduceIte] at hrun
      obtain ⟨c0, hrun, _⟩ := run_tick_bind_inv hrun
      obtain ⟨cand, _, hrun⟩ := run_lift_bind_inv hrun
      obtain ⟨b, _, c2, _, hrun, _⟩ := Counted.run_bind_inv_explicit hrun
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hrun
        obtain ⟨at1, hat1, hrun⟩ := run_lift_bind_inv hrun
        have hat1v : at1.val = at_.val + 1 := Library.add_val hat1
        exact ih _ (by scalar_tac) fa m bp ba at1 hrun rfl
      | true =>
        simp only [↓reduceIte, Counted.c_pure_bind_value] at hrun
        by_cases heq : cand.address = destination
        · simp only [heq, ↓reduceIte] at hrun
          have ⟨hr, _⟩ := Counted.run_pure_value_ok hrun
          rw [hr]; intro h; cases h
        · simp only [heq, ↓reduceIte] at hrun
          obtain ⟨⟨m1, bp1, ba1⟩, _, _, _, hrun, _⟩ := Counted.run_bind_inv_explicit hrun
          obtain ⟨at1, hat1, hrun⟩ := run_lift_bind_inv hrun
          have hat1v : at1.val = at_.val + 1 := Library.add_val hat1
          exact ih _ (by scalar_tac) fa m1 bp1 ba1 at1 hrun rfl
    · simp only [hlt, ↓reduceIte] at hrun
      cases m with
      | true =>
        simp only [↓reduceIte] at hrun
        have ⟨hr, _⟩ := Counted.run_pure_value_ok hrun
        rw [hr]; intro h; cases h
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hrun
        have ⟨hr, _⟩ := Counted.run_pure_value_ok hrun
        rw [hr]; intro h; cases h

/-- When `select_source4_loop` starts with `first_valid = false` and returns `none`,
no valid unicast candidate was seen, so `mask4` never runs. -/
theorem select_source4_loop_none_work (addresses : Slice fictionet_layer_ip.Cidr4)
    (destination : U32) (limit : Usize) (fa : U32) (m : Bool) (bp : U8) (ba : U32)
    (at_ : Usize) {c : Nat}
    (hrun : (fictionet_layer_ip.Counted.routes.select_source4_loop addresses destination limit
      false fa m bp ba at_).run = ok (none, c)) :
    c ≤ (limit.val - at_.val) * (1 + fictionet_layer_ip.Counted.routes.is_unicast4.cost) := by
  generalize hk : limit.val - at_.val = k
  induction k using Nat.strong_induction_on generalizing at_ c with
  | _ k ih =>
    subst hk
    rw [fictionet_layer_ip.Counted.routes.select_source4_loop] at hrun
    by_cases hlt : at_ < limit
    · simp only [hlt, ↓reduceIte] at hrun
      obtain ⟨c0, hrun, hc0⟩ := run_tick_bind_inv hrun
      obtain ⟨cand, _, hrun⟩ := run_lift_bind_inv hrun
      obtain ⟨b, c1, c2, hb, hrun, hc12⟩ := Counted.run_bind_inv_explicit hrun
      have hc1 : c1 ≤ fictionet_layer_ip.Counted.routes.is_unicast4.cost :=
        (fictionet_layer_ip.Counted.routes.is_unicast4.bounded cand.address).run_le hb
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hrun
        obtain ⟨at1, hat1, hrun⟩ := run_lift_bind_inv hrun
        have hat1v : at1.val = at_.val + 1 := Library.add_val hat1
        have hih := ih _ (by scalar_tac) at1 hrun rfl
        have hrem : limit.val - at_.val = 1 + (limit.val - at1.val) := by scalar_tac
        rw [hrem, Nat.add_mul, Nat.one_mul]
        omega
      | true =>
        simp only [↓reduceIte, Bool.false_eq_true, Counted.c_pure_bind_value] at hrun
        by_cases heq : cand.address = destination
        · simp only [heq, ↓reduceIte] at hrun
          have ⟨hr, _⟩ := Counted.run_pure_value_ok hrun
          cases hr
        · simp only [heq, ↓reduceIte] at hrun
          obtain ⟨⟨m1, bp1, ba1⟩, _, _, _, hrun, _⟩ := Counted.run_bind_inv_explicit hrun
          obtain ⟨at1, _, hrun⟩ := run_lift_bind_inv hrun
          exact absurd rfl (select_source4_loop_some_of_first_valid addresses destination limit
            cand.address m1 bp1 ba1 at1 hrun)
    · simp only [hlt, ↓reduceIte] at hrun
      cases m with
      | true =>
        simp only [↓reduceIte] at hrun
        have ⟨hr, _⟩ := Counted.run_pure_value_ok hrun
        cases hr
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte] at hrun
        have ⟨_, hc⟩ := Counted.run_pure_value_ok hrun
        omega

/-- Cheap bound for `select_source4` when it returns `none`. -/
theorem select_source4_none_work (addresses : Slice fictionet_layer_ip.Cidr4) (len : Usize)
    (destination : U32) {c : Nat}
    (hrun : (fictionet_layer_ip.Counted.routes.select_source4 addresses len destination).run =
      ok (none, c)) :
    c ≤ 1 + addresses.length * (1 + fictionet_layer_ip.Counted.routes.is_unicast4.cost) := by
  unfold fictionet_layer_ip.Counted.routes.select_source4 at hrun
  obtain ⟨c0, hrun, hc0⟩ := run_tick_bind_inv hrun
  by_cases hlt : len < Slice.len addresses
  · simp only [hlt, ↓reduceIte, Counted.c_pure_bind_value] at hrun
    have hle := select_source4_loop_none_work addresses destination len 0#u32 false 0#u8 0#u32
      0#usize hrun
    have hzero : (0#usize : Usize).val = 0 := rfl
    simp only [hzero, Nat.sub_zero] at hle
    have hlen : len.val ≤ addresses.length := by scalar_tac
    have := Nat.mul_le_mul_right (1 + fictionet_layer_ip.Counted.routes.is_unicast4.cost) hlen
    omega
  · simp only [hlt, ↓reduceIte, Counted.c_pure_bind_value] at hrun
    have hle := select_source4_loop_none_work addresses destination (Slice.len addresses) 0#u32
      false 0#u8 0#u32 0#usize hrun
    have hzero : (0#usize : Usize).val = 0 := rfl
    simp only [hzero, Nat.sub_zero, Slice.len_val] at hle
    omega

private theorem select_source6_avoiding_loop_found_true (addresses : Slice fictionet_layer_ip.Cidr6)
    (deprecated : Slice U128) (destination : U128) (limit : Usize)
    (i : U128) (i1 : U8) (bd : Bool) (at_ : Usize) {f : Bool} {out : U128} {c : Nat}
    (hrun : (fictionet_layer_ip.Counted.routes.select_source6_avoiding_loop addresses deprecated
      destination limit true i i1 bd at_).run = ok ((f, out), c)) : f = true := by
  generalize hk : limit.val - at_.val = k
  induction k using Nat.strong_induction_on generalizing i i1 bd at_ f out c with
  | _ k ih =>
    subst hk
    rw [fictionet_layer_ip.Counted.routes.select_source6_avoiding_loop] at hrun
    by_cases hlt : at_ < limit
    · simp only [hlt, ↓reduceIte] at hrun
      obtain ⟨c0, hrun, _⟩ := run_tick_bind_inv hrun
      obtain ⟨cand, _, hrun⟩ := run_lift_bind_inv hrun
      obtain ⟨i2, _, hrun⟩ := run_lift_bind_inv hrun
      by_cases hvalid : (cand.address != 0#u128) && (i2 != 255#u128)
      · simp only [hvalid, ↓reduceIte, Counted.c_bind_assoc] at hrun
        obtain ⟨cd, _, _, _, hrun, _⟩ := Counted.run_bind_inv_explicit hrun
        obtain ⟨b, _, _, _, hrun, _⟩ := Counted.run_bind_inv_explicit hrun
        cases b with
        | true =>
          simp only [↓reduceIte, Counted.c_pure_bind_value] at hrun
          obtain ⟨at1, hat1, hrun⟩ := run_lift_bind_inv hrun
          have hat1v : at1.val = at_.val + 1 := Library.add_val hat1
          exact ih _ (by scalar_tac) cand.address cand.prefix cd at1 hrun rfl
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte, Counted.c_pure_bind_value] at hrun
          obtain ⟨at1, hat1, hrun⟩ := run_lift_bind_inv hrun
          have hat1v : at1.val = at_.val + 1 := Library.add_val hat1
          exact ih _ (by scalar_tac) i i1 bd at1 hrun rfl
      · simp only [hvalid, Bool.false_eq_true, ↓reduceIte, Counted.c_pure_bind_value] at hrun
        obtain ⟨at1, hat1, hrun⟩ := run_lift_bind_inv hrun
        have hat1v : at1.val = at_.val + 1 := Library.add_val hat1
        exact ih _ (by scalar_tac) i i1 bd at1 hrun rfl
    · simp only [hlt, ↓reduceIte] at hrun
      have ⟨hr, _⟩ := Counted.run_pure_value_ok hrun
      exact (Prod.mk.inj hr).1

/-- When `select_source6_avoiding_loop` starts with `found = false` and ends with `found = false`,
neither `listed6` nor `prefer6_avoiding` ever ran (1 tick per iteration). -/
theorem select_source6_avoiding_loop_none_work (addresses : Slice fictionet_layer_ip.Cidr6)
    (deprecated : Slice U128) (destination : U128) (limit : Usize)
    (i : U128) (i1 : U8) (bd : Bool) (at_ : Usize) {out : U128} {c : Nat}
    (hrun : (fictionet_layer_ip.Counted.routes.select_source6_avoiding_loop addresses deprecated
      destination limit false i i1 bd at_).run = ok ((false, out), c)) :
    c ≤ limit.val - at_.val := by
  generalize hk : limit.val - at_.val = k
  induction k using Nat.strong_induction_on generalizing at_ c with
  | _ k ih =>
    subst hk
    rw [fictionet_layer_ip.Counted.routes.select_source6_avoiding_loop] at hrun
    by_cases hlt : at_ < limit
    · simp only [hlt, ↓reduceIte] at hrun
      obtain ⟨c0, hrun, hc0⟩ := run_tick_bind_inv hrun
      obtain ⟨cand, _, hrun⟩ := run_lift_bind_inv hrun
      obtain ⟨i2, _, hrun⟩ := run_lift_bind_inv hrun
      by_cases hvalid : (cand.address != 0#u128) && (i2 != 255#u128)
      · simp only [hvalid, ↓reduceIte, Counted.c_bind_assoc] at hrun
        obtain ⟨cd, _, _, _, hrun, _⟩ := Counted.run_bind_inv_explicit hrun
        simp only [Bool.false_eq_true, ↓reduceIte, Counted.c_pure_bind_value] at hrun
        obtain ⟨at1, _, hrun⟩ := run_lift_bind_inv hrun
        have hf := select_source6_avoiding_loop_found_true addresses deprecated destination limit
          cand.address cand.prefix cd at1 hrun
        cases hf
      · simp only [hvalid, Bool.false_eq_true, ↓reduceIte, Counted.c_pure_bind_value] at hrun
        obtain ⟨at1, hat1, hrun⟩ := run_lift_bind_inv hrun
        have hat1v : at1.val = at_.val + 1 := Library.add_val hat1
        have hih := ih _ (by scalar_tac) at1 hrun rfl
        scalar_tac
    · simp only [hlt, ↓reduceIte] at hrun
      have ⟨_, hc⟩ := Counted.run_pure_value_ok hrun
      omega

/-- Cheap bound for `select_source6` when it returns `none`. -/
theorem select_source6_none_work (addresses : Slice fictionet_layer_ip.Cidr6) (len : Usize)
    (destination : U128) {c : Nat}
    (hrun : (fictionet_layer_ip.Counted.routes.select_source6 addresses len destination).run =
      ok (none, c)) :
    c ≤ 2 + addresses.length := by
  unfold fictionet_layer_ip.Counted.routes.select_source6
    fictionet_layer_ip.Counted.routes.select_source6_avoiding at hrun
  obtain ⟨c0, hrun, hc0⟩ := run_tick_bind_inv hrun
  obtain ⟨empty, _, hrun⟩ := run_lift_bind_inv hrun
  obtain ⟨c1, hrun, hc1⟩ := run_tick_bind_inv hrun
  by_cases hlt : len < Slice.len addresses
  · simp only [hlt, ↓reduceIte, Counted.c_pure_bind_value] at hrun
    obtain ⟨⟨found, out⟩, c2, c3, hloop, hfin, hc23⟩ := Counted.run_bind_inv_explicit hrun
    cases found with
    | true =>
      simp only [↓reduceIte] at hfin
      have ⟨hr, _⟩ := Counted.run_pure_value_ok hfin
      cases hr
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hfin
      have ⟨_, hc3⟩ := Counted.run_pure_value_ok hfin
      have hle := select_source6_avoiding_loop_none_work addresses empty destination len
        0#u128 0#u8 false 0#usize hloop
      have hzero : (0#usize : Usize).val = 0 := rfl
      simp only [hzero, Nat.sub_zero] at hle
      have hlen : len.val ≤ addresses.length := by scalar_tac
      omega
  · simp only [hlt, ↓reduceIte, Counted.c_pure_bind_value] at hrun
    obtain ⟨⟨found, out⟩, c2, c3, hloop, hfin, hc23⟩ := Counted.run_bind_inv_explicit hrun
    cases found with
    | true =>
      simp only [↓reduceIte] at hfin
      have ⟨hr, _⟩ := Counted.run_pure_value_ok hfin
      cases hr
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte] at hfin
      have ⟨_, hc3⟩ := Counted.run_pure_value_ok hfin
      have hle := select_source6_avoiding_loop_none_work addresses empty destination
        (Slice.len addresses) 0#u128 0#u8 false 0#usize hloop
      have hzero : (0#usize : Usize).val = 0 := rfl
      simp only [hzero, Nat.sub_zero, Slice.len_val] at hle
      omega

/-- Cheap bound for `Used::source_for` when it returns `none` (used by `Table::source_towards`
when scanning non-matching ports). -/
noncomputable def usedSourceForNoneCost : Nat :=
  1 + givenAddrsSplitCost +
    max (1 + 8 * (1 + fictionet_layer_ip.Counted.routes.is_unicast4.cost)) (2 + 8)

theorem used_source_for_none_work {D : Type _} (self : interface.Used D)
    (to_ : fictionet_core.addresses.Address) {c : Nat}
    (hrun : (Counted.interface.Used.source_for self to_).run = ok (none, c)) :
    c ≤ usedSourceForNoneCost := by
  unfold Counted.interface.Used.source_for at hrun
  unfold usedSourceForNoneCost
  obtain ⟨c0, hrun, hc0⟩ := run_tick_bind_inv hrun
  obtain ⟨⟨v4, n4, v6, n6⟩, c1, c2, hsplit, hrun, hc12⟩ := Counted.run_bind_inv_explicit hrun
  have hc1 : c1 ≤ givenAddrsSplitCost := (given_addrs_split_work self.own).run_le hsplit
  cases to_ with
  | V4 _ =>
    obtain ⟨s, hs, hrun⟩ := run_lift_bind_inv hrun
    have hslen : s.length = 8 := by
      simp only [Std.lift, ok.injEq] at hs
      subst hs
      simp [Slice.length, Array.val_to_slice, v4.property]
    obtain ⟨dst, _, hrun⟩ := run_lift_bind_inv hrun
    obtain ⟨o, c3, c4, hsel, hfin, hc34⟩ := Counted.run_bind_inv_explicit hrun
    cases o with
    | none =>
      have ⟨_, hc4⟩ := Counted.run_pure_value_ok hfin
      have hc3 := select_source4_none_work s n4 dst hsel
      rw [hslen] at hc3
      omega
    | some _ =>
      obtain ⟨_, _, _, _, hfin, _⟩ := Counted.run_bind_inv_explicit hfin
      have ⟨hr, _⟩ := Counted.run_pure_value_ok hfin
      cases hr
  | V6 _ =>
    obtain ⟨s, hs, hrun⟩ := run_lift_bind_inv hrun
    have hslen : s.length = 8 := by
      simp only [Std.lift, ok.injEq] at hs
      subst hs
      simp [Slice.length, Array.val_to_slice, v6.property]
    obtain ⟨dst, _, hrun⟩ := run_lift_bind_inv hrun
    obtain ⟨o, c3, c4, hsel, hfin, hc34⟩ := Counted.run_bind_inv_explicit hrun
    cases o with
    | none =>
      have ⟨_, hc4⟩ := Counted.run_pure_value_ok hfin
      have hc3 := select_source6_none_work s n6 dst hsel
      rw [hslen] at hc3
      omega
    | some _ =>
      obtain ⟨_, _, _, _, hfin, _⟩ := Counted.run_bind_inv_explicit hfin
      have ⟨hr, _⟩ := Counted.run_pure_value_ok hfin
      cases hr

/-- Cheap bound for `interface::source_for` when it returns `none`. -/
theorem source_for_none_work {D : Type _} (ports : Slice (interface.Port D)) (port : Usize)
    (to_ : fictionet_core.addresses.Address) {c : Nat}
    (hrun : (Counted.interface.source_for ports port to_).run = ok (none, c)) :
    c ≤ 1 + Counted.interface.at.cost + usedSourceForNoneCost := by
  unfold Counted.interface.source_for at hrun
  obtain ⟨c0, hrun, hc0⟩ := run_tick_bind_inv hrun
  obtain ⟨o, c1, c2, hat, hrun, hc12⟩ := Counted.run_bind_inv_explicit hrun
  have hc1 : c1 ≤ Counted.interface.at.cost := (Counted.interface.at.bounded ports port).run_le hat
  cases o with
  | none =>
    have ⟨_, hc2⟩ := Counted.run_pure_value_ok hrun
    omega
  | some used =>
    have hc2 := used_source_for_none_work used to_ hrun
    omega

/-- Constant step bound for `nd::Nd::entry` on `RouterLink` arenas (`cache` has 8 slots). -/
theorem nd_entry_places_work
    (self : fictionet_layer_link.nd.Nd fictionet_layer_link.memory.RouterLink (Std.Array U32 4#usize)
      (Std.Array fictionet_layer_link.Neighbour 8#usize)
      (Std.Array fictionet_layer_link.nd.Own 8#usize)
      (Std.Array fictionet_layer_link.nd.Neighbour6 8#usize)
      (Std.Array fictionet_layer_link.nd.Router6 2#usize)
      (Std.Array fictionet_layer_link.nd.Dest6 8#usize)
      (Std.Array fictionet_layer_link.Owed 8#usize)
      (Std.Array fictionet_layer_link.OwedUp 32#usize)) (address : U128) :
    Bounded (fictionet_layer_link.Counted.nd.Nd.entry Effect.Places.placesMem self address) 12 := by
  have placeCost : Bounded
      (fictionet_layer_link.Counted.nd.Nd.place Effect.Places.placesMem self address) 10 := by
    apply fictionet_layer_link.Counted.nd.Nd.place.work (N := 8)
    intro rows run
    change Array.Insts.CoreConvertAsRefSlice.as_ref self.cache = ok rows at run
    rw [LinkLayerState.array_as_ref_eq] at run
    have eq := Library.ok_inj run
    subst rows
    simp only [Slice.len_val, Slice.length, Array.val_to_slice, self.cache.property]
    decide
  unfold fictionet_layer_link.Counted.nd.Nd.entry
  apply (Bounded.bind_tick (K := 11))
  apply (Bounded.bind (K₂ := 1) placeCost)
  intro at_
  bound_done

/-- Constant step bound for `nd::Nd::resolved` on `RouterLink` arenas. -/
theorem nd_resolved_places_work
    (self : fictionet_layer_link.nd.Nd fictionet_layer_link.memory.RouterLink (Std.Array U32 4#usize)
      (Std.Array fictionet_layer_link.Neighbour 8#usize)
      (Std.Array fictionet_layer_link.nd.Own 8#usize)
      (Std.Array fictionet_layer_link.nd.Neighbour6 8#usize)
      (Std.Array fictionet_layer_link.nd.Router6 2#usize)
      (Std.Array fictionet_layer_link.nd.Dest6 8#usize)
      (Std.Array fictionet_layer_link.Owed 8#usize)
      (Std.Array fictionet_layer_link.OwedUp 32#usize)) (address : U128) :
    Bounded (fictionet_layer_link.Counted.nd.Nd.resolved Effect.Places.placesMem self address) 13 := by
  have entryCost := nd_entry_places_work self address
  unfold fictionet_layer_link.Counted.nd.Nd.resolved
  apply (Bounded.bind_tick (K := 12))
  apply (Bounded.bind (K₂ := 0) entryCost)
  intro entry
  bound_done_split

/-- Constant step bound for `nd::Nd::assigned_source` on `RouterLink` arenas (`own` has 8 slots). -/
theorem nd_assigned_source_places_work
    (self : fictionet_layer_link.nd.Nd fictionet_layer_link.memory.RouterLink (Std.Array U32 4#usize)
      (Std.Array fictionet_layer_link.Neighbour 8#usize)
      (Std.Array fictionet_layer_link.nd.Own 8#usize)
      (Std.Array fictionet_layer_link.nd.Neighbour6 8#usize)
      (Std.Array fictionet_layer_link.nd.Router6 2#usize)
      (Std.Array fictionet_layer_link.nd.Dest6 8#usize)
      (Std.Array fictionet_layer_link.Owed 8#usize)
      (Std.Array fictionet_layer_link.OwedUp 32#usize)) :
    Bounded (fictionet_layer_link.Counted.nd.Nd.assigned_source Effect.Places.placesMem self)
      (1 + (fictionet_layer_link.Counted.nd.Nd.owned.cost + 8)) := by
  unfold fictionet_layer_link.Counted.nd.Nd.assigned_source
  apply Bounded.bind_tick
  apply Bounded.bind_dep
    (fictionet_layer_link.Counted.nd.Nd.owned.bounded Effect.Places.placesMem self)
  intro owned c run
  have hlen : owned.length ≤ 8 := by
    have native := (fictionet_layer_link.Counted.nd.Nd.owned.erase Effect.Places.placesMem
      self owned).mpr ⟨c, run⟩
    unfold fictionet_layer_link.nd.Nd.owned at native
    change (do
      let s ← Array.Insts.CoreConvertAsRefSlice.as_ref self.own
      core.slice.index.Slice.index (core.slice.index.SliceIndexRangeToUsizeSlice fictionet_layer_link.nd.Own) s
        { «end» := self.own_len }) = ok owned at native
    rw [LinkLayerState.array_as_ref_eq, Std.bind_ok] at native
    simp only [core.slice.index.Slice.index,
      core.slice.index.SliceIndexRangeToUsizeSlice.index] at native
    split at native
    · have heq := Result.ok_injective native
      subst heq
      simp only [Slice.length, Slice.from_val, List.slice_length, Array.val_to_slice,
        self.own.property]
      scalar_tac
    · simp at native
  exact (fictionet_layer_link.Counted.nd.Nd.assigned_source_loop_rounds_le owned 0#usize).mono
    (by simpa [Slice.len_val] using hlen)

/-- Constant step bound for `Used::neighbor`. -/
theorem used_neighbor_work {D : Type _} (self : interface.Used D)
    (address : fictionet_core.addresses.Address) :
    Bounded (Counted.interface.Used.neighbor self address) 14 := by
  unfold Counted.interface.Used.neighbor
  change Bounded _ (1 + 13)
  apply Bounded.bind_tick
  cases address with
  | V4 _ => exact Bounded.pure_le _ _
  | V6 _ =>
    apply Bounded.bind_lift
    intro i _
    exact (Bounded.bind (nd_resolved_places_work self.link.nd i)
      fun _ => Bounded.pure _).mono (by omega)

/-- Constant step bound for `Used::may_ask`. -/
noncomputable def usedMayAskCost : Nat :=
  1 + max usedSourceForCost (1 + (fictionet_layer_link.Counted.nd.Nd.owned.cost + 8))

theorem used_may_ask_work {D : Type _} (self : interface.Used D)
    (hop : fictionet_core.addresses.Address) :
    Bounded (Counted.interface.Used.may_ask self hop) usedMayAskCost := by
  unfold Counted.interface.Used.may_ask usedMayAskCost
  apply Bounded.bind_tick
  cases hop with
  | V4 _ =>
    exact (Bounded.bind (used_source_for_work self _) fun _ => Bounded.pure _).mono (by omega)
  | V6 _ =>
    exact (Bounded.bind (nd_assigned_source_places_work self.link.nd)
      fun _ => Bounded.pure _).mono (by omega)

/-- Constant step bound for `nd::Nd::has_tentative` on `RouterLink` (`own` has 8 slots). -/
theorem nd_has_tentative_places_work (self : RouterProofs.Effect.Places.PNd) :
    Bounded (fictionet_layer_link.Counted.nd.Nd.has_tentative RouterProofs.Effect.Places.placesMem self)
      (1 + (fictionet_layer_link.Counted.nd.Nd.owned.cost + 8)) := by
  apply fictionet_layer_link.Counted.nd.Nd.has_tentative.work (N := 8)
  intro rows native
  unfold fictionet_layer_link.nd.Nd.owned at native
  obtain ⟨sl, hsl, native⟩ := Library.bind_ok_inv native
  change Array.Insts.CoreConvertAsRefSlice.as_ref self.own = ok sl at hsl
  rw [LinkLayerState.array_as_ref_eq] at hsl
  have hsleq := Result.ok_injective hsl
  subst hsleq
  simp only [core.slice.index.Slice.index,
    core.slice.index.SliceIndexRangeToUsizeSlice.index] at native
  split at native
  · have heq := Result.ok_injective native
    subst heq
    simp only [Slice.len_val, Slice.length, Slice.from_val, List.slice_length, Array.val_to_slice,
      self.own.property]
    scalar_tac
  · simp at native

/-- Constant step bound for `Used::no_source6`. -/
theorem used_no_source6_work {D : Type _} (self : interface.Used D) :
    Bounded (Counted.interface.Used.no_source6 self)
      (1 + (1 + (fictionet_layer_link.Counted.nd.Nd.owned.cost + 8)) +
        (1 + (fictionet_layer_link.Counted.nd.Nd.owned.cost + 8))) := by
  unfold Counted.interface.Used.no_source6
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub (nd_assigned_source_places_work self.link.nd) (fun _ _ _ => ?_) (by omega)
  exact (Bounded.bind (nd_has_tentative_places_work self.link.nd)
    fun _ => Bounded.pure _).mono (by omega)

end RouterProofs.Work.Interface
