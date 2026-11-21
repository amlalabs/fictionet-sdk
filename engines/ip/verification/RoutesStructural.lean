module
public import RoutesAddress
import all RoutesAddress
@[expose] public section

/-! The derived operations preserve values and compare their fields. -/

open Aeneas Aeneas.Std Result
open fictionet_core RoutesBasic

namespace RoutesStructural

theorem address_clone_spec (a : fictionet_core.addresses.Address) :
    fictionet_core.addresses.Address.Insts.CoreCloneClone.clone a = ok a := rfl

theorem prefix_clone_spec (p : fictionet_core.addresses.Prefix) :
    fictionet_core.addresses.Prefix.Insts.CoreCloneClone.clone p = ok p := rfl

theorem class_clone_spec (c : fictionet_engine_ip.routes.Class) :
    fictionet_engine_ip.routes.Class.Insts.CoreCloneClone.clone c = ok c := rfl

theorem action_clone_spec {T : Type} (inst : core.clone.Clone T)
    (hlaw : ∀ x, inst.clone x = ok x) (a : fictionet_engine_ip.routes.Action T) :
    fictionet_engine_ip.routes.Action.Insts.CoreCloneClone.clone inst a = ok a := by
  cases a <;> simp [fictionet_engine_ip.routes.Action.Insts.CoreCloneClone.clone, hlaw]

theorem route_clone_spec {T : Type} (inst : core.clone.Clone T)
    (hlaw : ∀ x, inst.clone x = ok x) (r : fictionet_engine_ip.routes.Route T) :
    fictionet_engine_ip.routes.Route.Insts.CoreCloneClone.clone inst r = ok r := by
  simp [fictionet_engine_ip.routes.Route.Insts.CoreCloneClone.clone, prefix_clone_spec, action_clone_spec inst hlaw]

theorem host_clone_spec {L : Type} (inst : core.clone.Clone L)
    (hlaw : ∀ x, inst.clone x = ok x) (h : fictionet_engine_ip.routes.Host4 L) :
    fictionet_engine_ip.routes.Host4.Insts.CoreCloneClone.clone inst h = ok h := by
  simp [fictionet_engine_ip.routes.Host4.Insts.CoreCloneClone.clone, hlaw, core.clone.impls.CloneBool.clone, lift]

theorem interface_clone_spec {A P K : Type} (ai : core.clone.Clone A)
    (pi : core.clone.Clone P) (ki : core.clone.Clone K)
    (ha : ∀ x, ai.clone x = ok x) (hp : ∀ x, pi.clone x = ok x)
    (hk : ∀ x, ki.clone x = ok x) (iface : fictionet_engine_ip.routes.Interface6 A P K) :
    fictionet_engine_ip.routes.Interface6.Insts.CoreCloneClone.clone ai pi ki iface = ok iface := by
  simp [fictionet_engine_ip.routes.Interface6.Insts.CoreCloneClone.clone, ha, hp, hk,
    core.clone.impls.CloneBool.clone, lift]

theorem node_clone_spec {I : Type} (inst : core.clone.Clone I)
    (hlaw : ∀ x, inst.clone x = ok x) (node : fictionet_engine_ip.routes.Node6 I) :
    fictionet_engine_ip.routes.Node6.Insts.CoreCloneClone.clone inst node = ok node := by
  simp [fictionet_engine_ip.routes.Node6.Insts.CoreCloneClone.clone, hlaw, core.clone.impls.CloneBool.clone, lift]

theorem address_eq_spec (a b : fictionet_core.addresses.Address) :
    ∃ result, fictionet_core.addresses.Address.Insts.CoreCmpPartialEqAddress.eq a b = ok result ∧
      (result = true ↔ a = b) := by
  classical
  refine ⟨decide (a = b), ?_, by simp⟩
  cases a <;> cases b <;>
    simp [fictionet_core.addresses.Address.Insts.CoreCmpPartialEqAddress.eq,
      fictionet_core.addresses.Address.read_discriminant, core.cmp.impls.PartialEqU32.eq,
      core.cmp.impls.PartialEqU128.eq, lift]

theorem prefix_eq_spec (a b : fictionet_core.addresses.Prefix) :
    ∃ result, fictionet_core.addresses.Prefix.Insts.CoreCmpPartialEqPrefix.eq a b = ok result ∧
      (result = true ↔ a = b) := by
  obtain ⟨result, he, hr⟩ := address_eq_spec a.address b.address
  unfold fictionet_core.addresses.Prefix.Insts.CoreCmpPartialEqPrefix.eq
  by_cases hl : a.length = b.length
  · refine ⟨result, by simp [hl, he], ?_⟩
    rw [hr]
    cases a; cases b
    simp_all
  · refine ⟨false, by simp [hl], ?_⟩
    simp only [Bool.false_eq_true, false_iff]
    exact fun h => hl (congrArg fictionet_core.addresses.Prefix.length h)

theorem class_eq_spec (a b : fictionet_engine_ip.routes.Class) :
    ∃ result, fictionet_engine_ip.routes.Class.Insts.CoreCmpPartialEqClass.eq a b = ok result ∧
      (result = true ↔ a = b) := by
  cases a <;> cases b <;>
    simp [fictionet_engine_ip.routes.Class.Insts.CoreCmpPartialEqClass.eq, fictionet_engine_ip.routes.Class.read_discriminant]

theorem action_eq_spec {T : Type} (inst : core.cmp.PartialEq T T)
    (hlaw : ∀ x y, ∃ result, inst.eq x y = ok result ∧ (result = true ↔ x = y))
    (a b : fictionet_engine_ip.routes.Action T) :
    ∃ result, fictionet_engine_ip.routes.Action.Insts.CoreCmpPartialEqAction.eq inst a b = ok result ∧
      (result = true ↔ a = b) := by
  cases a with
  | Discard => cases b <;>
      simp [fictionet_engine_ip.routes.Action.Insts.CoreCmpPartialEqAction.eq, fictionet_engine_ip.routes.Action.read_discriminant]
  | Forward x =>
    cases b with
    | Discard =>
      simp [fictionet_engine_ip.routes.Action.Insts.CoreCmpPartialEqAction.eq, fictionet_engine_ip.routes.Action.read_discriminant]
    | Forward y =>
      obtain ⟨result, he, hr⟩ := hlaw x y
      refine ⟨result, ?_, by simpa using hr⟩
      simpa [fictionet_engine_ip.routes.Action.Insts.CoreCmpPartialEqAction.eq,
        fictionet_engine_ip.routes.Action.read_discriminant, core.cmp.impls.PartialEqShared.eq] using he

theorem route_eq_spec {T : Type} (inst : core.cmp.PartialEq T T)
    (hlaw : ∀ x y, ∃ result, inst.eq x y = ok result ∧ (result = true ↔ x = y))
    (a b : fictionet_engine_ip.routes.Route T) :
    ∃ result, fictionet_engine_ip.routes.Route.Insts.CoreCmpPartialEqRoute.eq inst a b = ok result ∧
      (result = true ↔ a = b) := by
  obtain ⟨prefixResult, hp, hpiff⟩ := prefix_eq_spec a.prefix b.prefix
  unfold fictionet_engine_ip.routes.Route.Insts.CoreCmpPartialEqRoute.eq
  rw [hp, bind_ok]
  cases prefixResult with
  | false =>
    refine ⟨false, rfl, ?_⟩
    simp only [Bool.false_eq_true, false_iff]
    exact fun h => Bool.false_ne_true (hpiff.mpr (congrArg fictionet_engine_ip.routes.Route.prefix h))
  | true =>
    obtain ⟨result, he, hr⟩ := action_eq_spec inst hlaw a.action b.action
    refine ⟨result, he, ?_⟩
    rw [hr]
    have hp' := hpiff.mp rfl
    cases a; cases b
    simp_all

theorem address_eq_fields_spec (a : fictionet_core.addresses.Address) :
    fictionet_core.addresses.Address.Insts.CoreCmpEq.assert_fields_are_eq a = ok () := rfl

theorem prefix_eq_fields_spec (p : fictionet_core.addresses.Prefix) :
    fictionet_core.addresses.Prefix.Insts.CoreCmpEq.assert_fields_are_eq p = ok () := rfl

theorem action_eq_fields_spec {T : Type} (inst : core.cmp.Eq T) (a : fictionet_engine_ip.routes.Action T) :
    fictionet_engine_ip.routes.Action.Insts.CoreCmpEq.assert_fields_are_eq inst a = ok () := rfl

theorem route_eq_fields_spec {T : Type} (inst : core.cmp.Eq T) (r : fictionet_engine_ip.routes.Route T) :
    fictionet_engine_ip.routes.Route.Insts.CoreCmpEq.assert_fields_are_eq inst r = ok () := rfl

end RoutesStructural
