module
public import RoutesAddress
import all RoutesAddress

@[expose] public section

/-! # IPv6 address decisions

One theorem per translated function of the IPv6 part of `engines/ip/src/routes.rs`,
each for every input against the `AddressesRoutes` spec (RFC 4291, RFC 4007).
This file covers individual addresses and forwarding across configured
scope boundaries. The list and node proofs build on these results.
-/

open Aeneas Aeneas.Std Result ControlFlow WP
open fictionet_core
open RoutesBasic RoutesAddress

namespace RoutesNode6

theorem bv_toNat128 (a : U128) : a.bv.toNat = a.val := rfl


theorem land_mod (x m : U128) (k : Nat) (hm : m.val = 2 ^ k - 1) :
    (x &&& m).val = x.val % 2 ^ k := by
  rw [UScalar.val_and, hm, Nat.and_two_pow_sub_one_eq_mod]

theorem shr128_val (n : U128) (k : I32) (h0 : 0 ≤ k.val) (h1 : k.val < 128) :
    ∃ z : U128, n >>> k = ok z ∧ z.val = n.val / 2 ^ k.toNat := by
  refine ⟨_, shr128 n k h0 h1, ?_⟩
  rw [mk128_val]
  have : n.val < 2 ^ 128 := by scalar_tac
  exact Nat.mod_eq_of_lt (lt_of_le_of_lt (Nat.div_le_self _ _) this)

theorem scope6_spec (a : U128) :
    ∃ s : U8, fictionet_engine_ip.routes.scope6 a = ok s ∧ s.val = AddressesRoutes.scope6 a.bv := by
  obtain ⟨i, hi, hiv⟩ := shr128_val a 112#i32 (by decide) (by decide)
  have hm : (i &&& 15#u128).val = a.val / 2 ^ 112 % 16 := by
    rw [land_mod i 15#u128 4 rfl, hiv]; rfl
  refine ⟨UScalar.cast .U8 (i &&& 15#u128), by simp [fictionet_engine_ip.routes.scope6, hi, lift], ?_⟩
  rw [UScalar.cast_val_eq, hm]
  simp only [AddressesRoutes.scope6, bv_toNat128, UScalarTy.U8_numBits_eq]
  omega

theorem effective_scope6_spec (a : U128) :
    ∃ s : U8, fictionet_engine_ip.routes.effective_scope6 a = ok s ∧ s.val = AddressesRoutes.effectiveScope6 a.bv := by
  obtain ⟨s, hs, hsv⟩ := scope6_spec a
  unfold fictionet_engine_ip.routes.effective_scope6 AddressesRoutes.effectiveScope6
  rw [hs]
  simp only [bind_ok]
  by_cases h : s = 15#u8
  · refine ⟨14#u8, by simp [h], ?_⟩
    have : s.val = 15 := by rw [h]; rfl
    rw [← hsv, this]; rfl
  · refine ⟨s, by simp [h], ?_⟩
    have : ¬ s.val = 15 := fun e => h (UScalar.eq_of_val_eq e)
    rw [← hsv]; simp [this]

theorem all_nodes6_spec (a : U128) :
    fictionet_engine_ip.routes.all_nodes6 a = ok (AddressesRoutes.allNodes6 a.bv) := by
  unfold fictionet_engine_ip.routes.all_nodes6 AddressesRoutes.allNodes6
  simp only [scalar_eq_iff, bv_toNat128]
  have e1 : (338958331222012082418099330867817086977#u128 : U128).val =
      0xff010000000000000000000000000001 := rfl
  have e2 : (338963523518870617245727861364146307073#u128 : U128).val =
      0xff020000000000000000000000000001 := rfl
  rw [e1, e2]
  simp only [Bool.beq_eq_decide_eq]
  by_cases h : a.val = 0xff010000000000000000000000000001 <;> simp [h]

theorem all_routers6_spec (a : U128) :
    fictionet_engine_ip.routes.all_routers6 a = ok (AddressesRoutes.allRouters6 a.bv) := by
  unfold fictionet_engine_ip.routes.all_routers6 AddressesRoutes.allRouters6
  simp only [scalar_eq_iff, bv_toNat128]
  have e1 : (338958331222012082418099330867817086978#u128 : U128).val =
      0xff010000000000000000000000000002 := rfl
  have e2 : (338963523518870617245727861364146307074#u128 : U128).val =
      0xff020000000000000000000000000002 := rfl
  have e3 : (338979100409446221728613452853133967362#u128 : U128).val =
      0xff050000000000000000000000000002 := rfl
  rw [e1, e2, e3]
  simp only [Bool.beq_eq_decide_eq]
  by_cases h1 : a.val = 0xff010000000000000000000000000002 <;>
    by_cases h2 : a.val = 0xff020000000000000000000000000002 <;> simp [h1, h2]

theorem solicited_node6_spec (a : U128) :
    fictionet_engine_ip.routes.solicited_node6 a = ok ⟨AddressesRoutes.solicitedNode6 a.bv⟩ := by
  unfold fictionet_engine_ip.routes.solicited_node6
  have hm : (a &&& 16777215#u128).val = a.val % 2 ^ 24 := land_mod a _ 24 rfl
  have hlt : a.val % 2 ^ 24 < 2 ^ 24 := Nat.mod_lt _ (by decide)
  have e : (338963523518870617245727861372719464448#u128 : U128).val =
      0xff0200000000000000000001ff000000 := rfl
  have hmax : (338963523518870617245727861372719464448#u128 : U128).val +
      (a &&& 16777215#u128).val ≤ U128.max := by
    rw [e, hm]; simp only [U128.max, U128.numBits, UScalarTy.U128_numBits_eq]; omega
  obtain ⟨z, hz, hzv⟩ := ok_of_spec (U128.add_spec hmax)
  simp only [lift, bind_ok, hz]
  congr 1
  apply UScalar.eq_of_val_eq
  simp only [AddressesRoutes.solicitedNode6]
  rw [hzv, e, hm, mk128_val]
  simp only [bv_toNat128]
  omega

theorem bne_eq {ty : UScalarTy} (x y : UScalar ty) : (x != y) = !decide (x = y) := by
  by_cases h : x = y <;> simp [bne, h]

theorem assignable6_spec (physical : Bool) (a : U128) :
    fictionet_engine_ip.routes.assignable6 physical a = ok (decide (AddressesRoutes.Assignable6 physical a.bv)) := by
  unfold fictionet_engine_ip.routes.assignable6
  obtain ⟨i, hi, hiv⟩ := shr128_val a 64#i32 (by decide) (by decide)
  have e64 : i = 18338657682652659712#u128 ↔ a.bv.toNat / 2 ^ 64 = 0xfe80000000000000 := by
    rw [scalar_eq_iff, hiv]; exact Iff.rfl
  have e0 : a = 0#u128 ↔ a.bv.toNat = 0 := scalar_eq_iff _ _
  have e1 : a = 1#u128 ↔ a.bv.toNat = 1 := scalar_eq_iff _ _
  simp only [classify6_spec, is_multicast_spec, is_link_local_spec, bind_ok, hi, e64, e0, e1,
    AddressesRoutes.Assignable6]
  generalize AddressesRoutes.classify (.v6 a.bv) = c
  generalize a.bv.toNat = n
  split_ifs <;> simp_all
  all_goals split_ifs <;> simp_all

theorem routing_address6_spec (a : U128) :
    fictionet_engine_ip.routes.routing_address6 a = ok (decide (AddressesRoutes.RoutingAddress6 a.bv)) := by
  unfold fictionet_engine_ip.routes.routing_address6
  have e0 : a = 0#u128 ↔ a.bv.toNat = 0 := scalar_eq_iff _ _
  simp only [classify6_spec, is_multicast_spec, bind_ok, e0, AddressesRoutes.RoutingAddress6]
  generalize AddressesRoutes.classify (.v6 a.bv) = c
  generalize a.bv.toNat = n
  split_ifs <;> simp_all

theorem multicast_assignment6_spec (a : U128) :
    fictionet_engine_ip.routes.multicast_assignment6 a = ok (decide (AddressesRoutes.MulticastAssignment6 a.bv)) := by
  unfold fictionet_engine_ip.routes.multicast_assignment6
  obtain ⟨i, hi, hiv⟩ := shr128_val a 119#i32 (by decide) (by decide)
  obtain ⟨i2, hi2, hi2v⟩ := shr128_val a 116#i32 (by decide) (by decide)
  have hn : a.val < 2 ^ 128 := by scalar_tac
  have m1 : (i &&& 1#u128).val = a.val / 2 ^ 119 % 2 := by
    rw [land_mod i 1#u128 1 rfl, hiv]; rfl
  have m2 : (i2 &&& 1#u128).val = a.val / 2 ^ 116 % 2 := by
    rw [land_mod i2 1#u128 1 rfl, hi2v]; rfl
  have mg : (a &&& 5192296858534827628530496329220095#u128).val = a.val % 2 ^ 112 :=
    land_mod a _ 112 rfl
  obtain ⟨i4, hi4, hi4v⟩ := shr128_val (a &&& 5192296858534827628530496329220095#u128) 24#i32
    (by decide) (by decide)
  have m4 : i4.val = a.val % 2 ^ 112 / 2 ^ 24 := by rw [hi4v, mg]; rfl
  obtain ⟨s, hs, hsv⟩ := scope6_spec a
  have c1 : (i &&& 1#u128 != 0#u128) = !decide (a.val / 2 ^ 119 % 2 = 0) := by
    rw [bne_eq]; congr 1; exact decide_eq_decide.mpr (by rw [scalar_eq_iff, m1]; exact Iff.rfl)
  have c2 : (i2 &&& 1#u128 != 0#u128) = !decide (a.val / 2 ^ 116 % 2 = 0) := by
    rw [bne_eq]; congr 1; exact decide_eq_decide.mpr (by rw [scalar_eq_iff, m2]; exact Iff.rfl)
  have g0 : (a &&& 5192296858534827628530496329220095#u128) = 0#u128 ↔ a.val % 2 ^ 112 = 0 := by
    rw [scalar_eq_iff, mg]; exact Iff.rfl
  have g1 : (a &&& 5192296858534827628530496329220095#u128) = 1#u128 ↔ a.val % 2 ^ 112 = 1 := by
    rw [scalar_eq_iff, mg]; exact Iff.rfl
  have g2 : (a &&& 5192296858534827628530496329220095#u128) = 2#u128 ↔ a.val % 2 ^ 112 = 2 := by
    rw [scalar_eq_iff, mg]; exact Iff.rfl
  have g4 : i4 = 511#u128 ↔ a.val % 2 ^ 112 / 2 ^ 24 = 0x1ff := by
    rw [scalar_eq_iff, m4]; exact Iff.rfl
  have sc : s = 2#u8 ↔ AddressesRoutes.scope6 a.bv = 2 := by
    rw [scalar_eq_iff, hsv]; exact Iff.rfl
  simp only [classify6_spec, is_multicast_spec, bind_ok, hi, hi2, hi4, hs, lift, c1, c2, g0, g1,
    g2, g4, sc, all_nodes6_spec, all_routers6_spec, AddressesRoutes.MulticastAssignment6,
    bv_toNat128]
  generalize AddressesRoutes.classify (.v6 a.bv) = c
  generalize AddressesRoutes.allNodes6 a.bv = an
  generalize AddressesRoutes.allRouters6 a.bv = ar
  generalize AddressesRoutes.scope6 a.bv = sco
  clear hi hi2 hi4 hs m1 m2 mg m4 hiv hi2v hi4v hsv c1 c2 g0 g1 g2 g4 sc
  split_ifs <;> simp_all

theorem multicast_forward6_spec {Z : Type} (inst : fictionet_engine_ip.routes.Zones Z) (zones : Z)
    (regions : AddressesRoutes.ScopeRegions) (ingress egress : Nat)
    (hlink : inst.same_link zones = ok (decide (ingress = egress)))
    (hregion : ∀ scope, inst.same_region zones scope =
      ok (decide (regions scope.val ingress = regions scope.val egress)))
    (destination : U128) :
    fictionet_engine_ip.routes.multicast_forward6 inst zones destination =
      ok (decide (AddressesRoutes.scope6 destination.bv ≠ 0 ∧
        AddressesRoutes.scope6 destination.bv ≠ 1 ∧
        (AddressesRoutes.scope6 destination.bv = 2 → ingress = egress) ∧
        (AddressesRoutes.effectiveScope6 destination.bv ≠ 14 →
          regions (AddressesRoutes.effectiveScope6 destination.bv) ingress =
          regions (AddressesRoutes.effectiveScope6 destination.bv) egress))) := by
  obtain ⟨s, hs, hsv⟩ := scope6_spec destination
  obtain ⟨e, he, hev⟩ := effective_scope6_spec destination
  unfold fictionet_engine_ip.routes.multicast_forward6
  simp only [hs, he, hlink, hregion, bind_ok, scalar_eq_iff, hsv, hev]
  split_ifs <;> simp_all
  all_goals split_ifs <;> simp_all

theorem may_forward6_spec {Z : Type} (inst : fictionet_engine_ip.routes.Zones Z) (zones : Z)
    (regions : AddressesRoutes.ScopeRegions) (ingress egress : Nat)
    (hlink : inst.same_link zones = ok (decide (ingress = egress)))
    (hregion : ∀ scope, inst.same_region zones scope =
      ok (decide (regions scope.val ingress = regions scope.val egress)))
    (source destination : U128) :
    fictionet_engine_ip.routes.may_forward6 inst zones source destination =
      ok (decide (AddressesRoutes.MayForward6 regions ingress egress
        source.bv destination.bv)) := by
  unfold fictionet_engine_ip.routes.may_forward6 AddressesRoutes.MayForward6
  simp only [classify6_spec, is_multicast_spec, is_link_local_spec,
    multicast_forward6_spec inst zones regions ingress egress hlink hregion,
    hlink, bind_ok, scalar_eq_iff, bv_toNat128]
  split_ifs <;> simp_all
  all_goals split_ifs <;> simp_all
  all_goals split_ifs <;> simp_all

def codeZones (regions : AddressesRoutes.ScopeRegions) (ingress egress : Nat) :
    fictionet_engine_ip.routes.Zones Unit where
  same_link _ := ok (decide (ingress = egress))
  same_region _ scope := ok (decide (regions scope.val ingress = regions scope.val egress))

theorem forward6_conforms (regions : AddressesRoutes.ScopeRegions) (ingress egress : Nat)
    (source destination : BitVec 128) :
    toExcept (fictionet_engine_ip.routes.may_forward6 (codeZones regions ingress egress) ()
      ⟨source⟩ ⟨destination⟩) =
      .ok (decide (AddressesRoutes.MayForward6 regions ingress egress source destination)) := by
  rw [may_forward6_spec _ _ regions ingress egress rfl (fun _ => rfl), toExcept_ok]

end RoutesNode6
