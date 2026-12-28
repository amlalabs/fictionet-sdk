import RouterProofs.Effect.Interface.Access
import RouterProofs.Effect.Kinds.Total
import FictionetRouter.Groups.interface_listed_loop
import FictionetRouter.Groups.interface_lists_anycast_loop
import FictionetRouter.Groups.interface_holds
import FictionetRouter.Groups.interface_owns_loop
import FictionetRouter.Groups.interface_has_unicast_loop
import FictionetRouter.Groups.interface_Used_network_of_loop
import FictionetRouter.Groups.interface_network_of
import FictionetRouter.Groups.interface_Used_is_shared_loop
import FictionetRouter.Groups.interface_Used_broadcasts_loop
import FictionetRouter.Groups.interface_broadcasts
import FictionetRouter.Groups.interface_Used_link_local_loop
import FictionetRouter.Groups.interface_Used_source_for
import FictionetRouter.Groups.interface_source_for
import IpLayer.Top.Given.Lists
import IpLayer.Top.Given.Routing
import IpLayer.Top.Given.Split
import IpLayer.Top.Routes.SelectSource4Loop
import IpLayer.Top.Routes.SelectSource6Loop
import CidrFacts
import CoreProofs.Lemmas.Loop.For

/-! # Totality lemmas for port and address scans in `interface`

Every scan over a port's addresses or the router's port slice returns without
panic for all inputs. -/

open Aeneas Aeneas.Std Result fictionet_router

set_option autoImplicit false

namespace RouterProofs.Effect.Interface

/-- Contract for the pure address-kind predicates in `kinds.rs`. -/
structure KindsTotal : Prop where
  same : ∀ a b, ∃ r, kinds.same a b = ok r
  anycast_of : ∀ c, ∃ r, kinds.anycast_of c = ok r
  is_link_local : ∀ a, ∃ r, kinds.is_link_local a = ok r
  is_v4 : ∀ a, ∃ r, kinds.is_v4 a = ok r
  is_broadcast_of : ∀ c a, ∃ r, kinds.is_broadcast_of c a = ok r

/-- Concrete `KindsTotal` witness discharged by `RouterProofs.Effect.Kinds`. -/
theorem kindsTotal : KindsTotal where
  same := Kinds.same_ok
  anycast_of := Kinds.anycast_of_ok
  is_link_local := Kinds.is_link_local_ok
  is_v4 := Kinds.is_v4_ok
  is_broadcast_of := Kinds.is_broadcast_of_ok

/-- `interface::listed_loop` always returns. -/
theorem listed_loop_ok (hk : KindsTotal) (list : Slice fictionet_core.addresses.Cidr)
    (address : fictionet_core.addresses.Address) (at_ : Usize) :
    ∃ r, interface.listed_loop list address at_ = ok r := by
  generalize hrem : (Slice.len list).val - at_.val = k
  induction k using Nat.strong_induction_on generalizing at_ with
  | _ k ih =>
    subst hrem
    rw [interface.listed_loop]
    by_cases hlt : at_ < Slice.len list
    · simp only [hlt, ↓reduceIte]
      have hlt' : at_.val < list.length := by scalar_tac
      have hidx : Slice.index_usize list at_ = ok list.val[at_.val] := by
        simp [Slice.index_usize, hlt']
      obtain ⟨b, hb⟩ := hk.same (list.val[at_.val]).address address
      simp only [hidx, CidrFacts.address_eq, Std.bind_ok, hb]
      cases b with
      | true => exact ⟨true, rfl⟩
      | false =>
        obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next at_ (Slice.len list) (by scalar_tac)
        simp only [hnxt, Std.bind_ok]
        exact ih _ (by scalar_tac) nxt rfl
    · simp only [hlt, ↓reduceIte]
      exact ⟨false, rfl⟩

/-- `interface::listed` always returns. -/
theorem listed_ok (hk : KindsTotal) (list : Slice fictionet_core.addresses.Cidr)
    (address : fictionet_core.addresses.Address) :
    ∃ r, interface.listed list address = ok r := by
  unfold interface.listed
  exact listed_loop_ok hk list address 0#usize

/-- `interface::lists_anycast_loop` always returns. -/
theorem lists_anycast_loop_ok (hk : KindsTotal) (list : Slice fictionet_core.addresses.Cidr)
    (address : fictionet_core.addresses.Address) (at_ : Usize) :
    ∃ r, interface.lists_anycast_loop list address at_ = ok r := by
  generalize hrem : (Slice.len list).val - at_.val = k
  induction k using Nat.strong_induction_on generalizing at_ with
  | _ k ih =>
    subst hrem
    rw [interface.lists_anycast_loop]
    by_cases hlt : at_ < Slice.len list
    · simp only [hlt, ↓reduceIte]
      have hlt' : at_.val < list.length := by scalar_tac
      have hidx : Slice.index_usize list at_ = ok list.val[at_.val] := by
        simp [Slice.index_usize, hlt']
      obtain ⟨o, ho⟩ := hk.anycast_of list.val[at_.val]
      simp only [hidx, Std.bind_ok, ho]
      cases o with
      | none =>
        obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next at_ (Slice.len list) (by scalar_tac)
        simp only [hnxt, Std.bind_ok]
        exact ih _ (by scalar_tac) nxt rfl
      | some anycast =>
        obtain ⟨b, hb⟩ := hk.same anycast address
        simp only [hb, Std.bind_ok]
        cases b with
        | true => exact ⟨true, rfl⟩
        | false =>
          obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next at_ (Slice.len list) (by scalar_tac)
          simp only [hnxt, Std.bind_ok]
          exact ih _ (by scalar_tac) nxt rfl
    · simp only [hlt, ↓reduceIte]
      exact ⟨false, rfl⟩

/-- `interface::lists_anycast` always returns. -/
theorem lists_anycast_ok (hk : KindsTotal) (list : Slice fictionet_core.addresses.Cidr)
    (address : fictionet_core.addresses.Address) :
    ∃ r, interface.lists_anycast list address = ok r := by
  unfold interface.lists_anycast
  exact lists_anycast_loop_ok hk list address 0#usize

/-- `interface::holds` always returns. -/
theorem holds_ok {D : Type _} (hk : KindsTotal) (ports : Slice (interface.Port D))
    (port : Usize) (address : fictionet_core.addresses.Address) :
    ∃ r, interface.holds ports port address = ok r := by
  unfold interface.holds
  rw [at_ok]
  simp only [Std.bind_ok]
  cases (ports.val[port.val]?).bind (·.used) with
  | none => exact ⟨false, rfl⟩
  | some used =>
    dsimp only
    rw [IpGiven.holds_ok]
    simp only [Std.bind_ok]
    by_cases h : used.own.list.any (fun c => IpGiven.sameAddr c.address address)
    · simp only [h]
      exact ⟨true, rfl⟩
    · simp only [h]
      obtain ⟨s, hs, _⟩ := IpGiven.given_addrs_as_slice used.own
      simp only [hs, Std.bind_ok]
      exact lists_anycast_ok hk s address

/-- `interface::owns_loop` always returns. -/
theorem owns_loop_ok {D : Type _} (hk : KindsTotal) (ports : Slice (interface.Port D))
    (address : fictionet_core.addresses.Address) (port : Usize) :
    ∃ r, interface.owns_loop ports address port = ok r := by
  generalize hrem : (Slice.len ports).val - port.val = k
  induction k using Nat.strong_induction_on generalizing port with
  | _ k ih =>
    subst hrem
    rw [interface.owns_loop]
    by_cases hlt : port < Slice.len ports
    · simp only [hlt, ↓reduceIte]
      obtain ⟨b, hb⟩ := holds_ok hk ports port address
      simp only [hb, Std.bind_ok]
      cases b with
      | true => exact ⟨true, rfl⟩
      | false =>
        obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next port (Slice.len ports) (by scalar_tac)
        simp only [hnxt, Std.bind_ok]
        exact ih _ (by scalar_tac) nxt rfl
    · simp only [hlt, ↓reduceIte]
      exact ⟨false, rfl⟩

/-- `interface::owns` always returns. -/
theorem owns_ok {D : Type _} (hk : KindsTotal) (ports : Slice (interface.Port D))
    (from_ : rules.Origin) (address : fictionet_core.addresses.Address) :
    ∃ r, interface.owns ports from_ address = ok r := by
  unfold interface.owns
  obtain ⟨ll, hll⟩ := hk.is_link_local address
  simp only [hll, Std.bind_ok]
  cases ll with
  | true =>
    simp only [↓reduceIte]
    cases from_ with
    | Host => exact ⟨false, rfl⟩
    | Port p => exact holds_ok hk ports p address
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact owns_loop_ok hk ports address 0#usize

/-- `interface::has_unicast_loop` always returns. -/
theorem has_unicast_loop_ok {D : Type _} (ports : Slice (interface.Port D))
    (address : fictionet_core.addresses.Address) (port : Usize) :
    ∃ r, interface.has_unicast_loop ports address port = ok r := by
  generalize hrem : (Slice.len ports).val - port.val = k
  induction k using Nat.strong_induction_on generalizing port with
  | _ k ih =>
    subst hrem
    rw [interface.has_unicast_loop]
    by_cases hlt : port < Slice.len ports
    · simp only [hlt, ↓reduceIte, at_ok, Std.bind_ok]
      cases (ports.val[port.val]?).bind (·.used) with
      | none =>
        obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next port (Slice.len ports) (by scalar_tac)
        simp only [hnxt, Std.bind_ok]
        exact ih _ (by scalar_tac) nxt rfl
      | some used =>
        dsimp only
        rw [IpGiven.holds_ok]
        simp only [Std.bind_ok]
        by_cases h : used.own.list.any (fun c => IpGiven.sameAddr c.address address)
        · simp only [h, ↓reduceIte]
          exact ⟨true, rfl⟩
        · obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next port (Slice.len ports) (by scalar_tac)
          simp only [h, hnxt, Std.bind_ok]
          exact ih _ (by scalar_tac) nxt rfl
    · simp only [hlt, ↓reduceIte]
      exact ⟨false, rfl⟩

/-- `interface::has_unicast` always returns. -/
theorem has_unicast_ok {D : Type _} (ports : Slice (interface.Port D))
    (address : fictionet_core.addresses.Address) :
    ∃ r, interface.has_unicast ports address = ok r := by
  unfold interface.has_unicast
  exact has_unicast_loop_ok ports address 0#usize

/-- `Used::network_of_loop` always returns. -/
theorem used_network_of_loop_ok (_hk : KindsTotal) (address : fictionet_core.addresses.Address)
    (own : Slice fictionet_core.addresses.Cidr) (longest : Option U8) (at_ : Usize) :
    ∃ r, interface.Used.network_of_loop address own longest at_ = ok r := by
  generalize hrem : (Slice.len own).val - at_.val = k
  induction k using Nat.strong_induction_on generalizing longest at_ with
  | _ k ih =>
    subst hrem
    rw [interface.Used.network_of_loop]
    by_cases hlt : at_ < Slice.len own
    · simp only [hlt, ↓reduceIte]
      have hlt' : at_.val < own.length := by scalar_tac
      have hidx : Slice.index_usize own at_ = ok own.val[at_.val] := by
        simp [Slice.index_usize, hlt']
      obtain ⟨b, hb⟩ := Kinds.cidr_contains_ok own.val[at_.val] address
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next at_ (Slice.len own) (by scalar_tac)
      simp only [hidx, CidrFacts.length_eq, Std.bind_ok, hb]
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte, Std.bind_ok, hnxt]
        exact ih _ (by scalar_tac) longest nxt rfl
      | true =>
        simp only [↓reduceIte]
        cases longest with
        | none =>
          simp only [Std.bind_ok, hnxt]
          exact ih _ (by scalar_tac) (some (own.val[at_.val]).length) nxt rfl
        | some other =>
          by_cases hge : other ≥ (own.val[at_.val]).length
          · simp only [hge, ↓reduceIte, Std.bind_ok, hnxt]
            exact ih _ (by scalar_tac) (some other) nxt rfl
          · simp only [hge, ↓reduceIte, Std.bind_ok, hnxt]
            exact ih _ (by scalar_tac) (some (own.val[at_.val]).length) nxt rfl
    · simp only [hlt, ↓reduceIte]
      exact ⟨longest, rfl⟩

/-- `Used::network_of` always returns. -/
theorem used_network_of_ok {D : Type _} (hk : KindsTotal) (self : interface.Used D)
    (address : fictionet_core.addresses.Address) :
    ∃ r, interface.Used.network_of self address = ok r := by
  unfold interface.Used.network_of
  obtain ⟨s, hs, _⟩ := IpGiven.given_addrs_as_slice self.own
  simp only [hs, Std.bind_ok]
  exact used_network_of_loop_ok hk address s none 0#usize

/-- `interface::network_of` always returns. -/
theorem network_of_ok {D : Type _} (hk : KindsTotal) (ports : Slice (interface.Port D))
    (port : Usize) (address : fictionet_core.addresses.Address) :
    ∃ r, interface.network_of ports port address = ok r := by
  unfold interface.network_of
  rw [at_ok]
  simp only [Std.bind_ok]
  cases (ports.val[port.val]?).bind (·.used) with
  | none => exact ⟨none, rfl⟩
  | some used => exact used_network_of_ok hk used address

/-- `Used::is_shared_loop` always returns. -/
theorem used_is_shared_loop_ok (_hk : KindsTotal) (a b : fictionet_core.addresses.Address)
    (own : Slice fictionet_core.addresses.Cidr) (at_ : Usize) :
    ∃ r, interface.Used.is_shared_loop a b own at_ = ok r := by
  generalize hrem : (Slice.len own).val - at_.val = k
  induction k using Nat.strong_induction_on generalizing at_ with
  | _ k ih =>
    subst hrem
    rw [interface.Used.is_shared_loop]
    by_cases hlt : at_ < Slice.len own
    · simp only [hlt, ↓reduceIte]
      have hlt' : at_.val < own.length := by scalar_tac
      have hidx : Slice.index_usize own at_ = ok own.val[at_.val] := by
        simp [Slice.index_usize, hlt']
      obtain ⟨b1, hb1⟩ := Kinds.cidr_contains_ok own.val[at_.val] a
      obtain ⟨b2, hb2⟩ := Kinds.cidr_contains_ok own.val[at_.val] b
      simp only [hidx, Std.bind_ok, hb1, hb2]
      by_cases hboth : b1 && b2
      · simp only [hboth, ↓reduceIte]
        exact ⟨true, rfl⟩
      · obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next at_ (Slice.len own) (by scalar_tac)
        simp only [hboth, hnxt, Std.bind_ok]
        exact ih _ (by scalar_tac) nxt rfl
    · simp only [hlt, ↓reduceIte]
      exact ⟨false, rfl⟩

/-- `Used::is_shared` always returns. -/
theorem used_is_shared_ok {D : Type _} (hk : KindsTotal) (self : interface.Used D)
    (a b : fictionet_core.addresses.Address) :
    ∃ r, interface.Used.is_shared self a b = ok r := by
  unfold interface.Used.is_shared
  obtain ⟨s, hs, _⟩ := IpGiven.given_addrs_as_slice self.own
  simp only [hs, Std.bind_ok]
  exact used_is_shared_loop_ok hk a b s 0#usize

/-- `Used::broadcasts_loop` always returns. -/
theorem used_broadcasts_loop_ok (hk : KindsTotal) (address : fictionet_core.addresses.Address)
    (own : Slice fictionet_core.addresses.Cidr) (at_ : Usize) :
    ∃ r, interface.Used.broadcasts_loop address own at_ = ok r := by
  generalize hrem : (Slice.len own).val - at_.val = k
  induction k using Nat.strong_induction_on generalizing at_ with
  | _ k ih =>
    subst hrem
    rw [interface.Used.broadcasts_loop]
    by_cases hlt : at_ < Slice.len own
    · simp only [hlt, ↓reduceIte]
      have hlt' : at_.val < own.length := by scalar_tac
      have hidx : Slice.index_usize own at_ = ok own.val[at_.val] := by
        simp [Slice.index_usize, hlt']
      obtain ⟨b, hb⟩ := hk.is_broadcast_of own.val[at_.val] address
      simp only [hidx, Std.bind_ok, hb]
      cases b with
      | true => exact ⟨true, rfl⟩
      | false =>
        obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next at_ (Slice.len own) (by scalar_tac)
        simp only [hnxt, Std.bind_ok]
        exact ih _ (by scalar_tac) nxt rfl
    · simp only [hlt, ↓reduceIte]
      exact ⟨false, rfl⟩

/-- `Used::broadcasts` always returns. -/
theorem used_broadcasts_ok {D : Type _} (hk : KindsTotal) (self : interface.Used D)
    (address : fictionet_core.addresses.Address) :
    ∃ r, interface.Used.broadcasts self address = ok r := by
  unfold interface.Used.broadcasts
  obtain ⟨s, hs, _⟩ := IpGiven.given_addrs_as_slice self.own
  simp only [hs, Std.bind_ok]
  exact used_broadcasts_loop_ok hk address s 0#usize

/-- `interface::broadcasts` always returns. -/
theorem broadcasts_ok {D : Type _} (hk : KindsTotal) (ports : Slice (interface.Port D))
    (port : Usize) (address : fictionet_core.addresses.Address) :
    ∃ r, interface.broadcasts ports port address = ok r := by
  unfold interface.broadcasts
  rw [at_ok]
  simp only [Std.bind_ok]
  cases (ports.val[port.val]?).bind (·.used) with
  | none => exact ⟨false, rfl⟩
  | some used => exact used_broadcasts_ok hk used address

/-- `Used::link_local_loop` always returns. -/
theorem used_link_local_loop_ok (hk : KindsTotal) (own : Slice fictionet_core.addresses.Cidr)
    (at_ : Usize) :
    ∃ r, interface.Used.link_local_loop own at_ = ok r := by
  generalize hrem : (Slice.len own).val - at_.val = k
  induction k using Nat.strong_induction_on generalizing at_ with
  | _ k ih =>
    subst hrem
    rw [interface.Used.link_local_loop]
    by_cases hlt : at_ < Slice.len own
    · simp only [hlt, ↓reduceIte]
      have hlt' : at_.val < own.length := by scalar_tac
      have hidx : Slice.index_usize own at_ = ok own.val[at_.val] := by
        simp [Slice.index_usize, hlt']
      obtain ⟨b4, hb4⟩ := hk.is_v4 (own.val[at_.val]).address
      obtain ⟨bll, hbll⟩ := hk.is_link_local (own.val[at_.val]).address
      simp only [hidx, CidrFacts.address_eq, Std.bind_ok, hb4, hbll]
      cases b4 <;> cases bll
      · obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next at_ (Slice.len own) (by scalar_tac)
        simp only [Bool.false_eq_true, not_false_eq_true, decide_true, Bool.true_and, ↓reduceIte,
          hnxt, Std.bind_ok]
        exact ih _ (by scalar_tac) nxt rfl
      · exact ⟨some (own.val[at_.val]).address, by simp⟩
      · obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next at_ (Slice.len own) (by scalar_tac)
        simp only [not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          hnxt, Std.bind_ok]
        exact ih _ (by scalar_tac) nxt rfl
      · obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next at_ (Slice.len own) (by scalar_tac)
        simp only [not_true_eq_false, decide_false, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
          hnxt, Std.bind_ok]
        exact ih _ (by scalar_tac) nxt rfl
    · simp only [hlt, ↓reduceIte]
      exact ⟨none, rfl⟩

/-- `Used::link_local` always returns. -/
theorem used_link_local_ok {D : Type _} (hk : KindsTotal) (self : interface.Used D) :
    ∃ r, interface.Used.link_local self = ok r := by
  unfold interface.Used.link_local
  obtain ⟨s, hs, _⟩ := IpGiven.given_addrs_as_slice self.own
  simp only [hs, Std.bind_ok]
  exact used_link_local_loop_ok hk s 0#usize

end RouterProofs.Effect.Interface
