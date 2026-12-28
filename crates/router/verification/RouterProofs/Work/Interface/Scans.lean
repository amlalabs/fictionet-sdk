import RouterProofs.Work.Interface.GivenAddrs
import RouterProofs.Work.Interface.Access
import FictionetRouterCounted.interface_listed_loop
import FictionetRouterCounted.interface_lists_anycast_loop
import FictionetRouterCounted.interface_holds
import FictionetRouterCounted.interface_owns_loop
import FictionetRouterCounted.interface_has_unicast_loop
import FictionetRouterCounted.interface_Used_network_of_loop
import FictionetRouterCounted.interface_network_of
import FictionetRouterCounted.interface_Used_is_shared_loop
import FictionetRouterCounted.interface_Used_broadcasts_loop
import FictionetRouterCounted.interface_broadcasts
import FictionetRouterCounted.interface_Used_link_local_loop
import FictionetCoreCounted.addresses_Cidr_contains
import FictionetCoreCounted.addresses_Cidr_impl_address
import FictionetCoreCounted.addresses_Cidr_impl_length
import FictionetRouterCounted.kinds_same
import FictionetRouterCounted.kinds_anycast_of
import FictionetRouterCounted.kinds_is_link_local
import FictionetRouterCounted.kinds_is_broadcast_of
import FictionetRouterCounted.kinds_is_v4
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For

/-! # Work bounds for port and address scans in `interface`

Step bounds for `listed`, `lists_anycast`, `holds`, `owns`, `has_unicast`,
`network_of`, `is_shared`, `broadcasts`, and `link_local`. -/

open Aeneas Aeneas.Std Result Counted fictionet_router

set_option autoImplicit false

namespace RouterProofs.Work.Interface

/-- Round bound for `interface::listed_loop`. -/
theorem listed_loop_rounds_le (list : Slice fictionet_core.addresses.Cidr)
    (address : fictionet_core.addresses.Address) (at_ : Usize) :
    Bounded (Counted.interface.listed_loop list address at_)
      (((Slice.len list).val - at_.val) *
        (1 + fictionet_core.Counted.addresses.Cidr.impl.address.cost + Counted.kinds.same.cost)) := by
  generalize hk : (Slice.len list).val - at_.val = k
  induction k using Nat.strong_induction_on generalizing at_ with
  | _ k ih =>
    subst hk
    rw [Counted.interface.listed_loop]
    bound_ite
    · rename_i h
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next at_ (Slice.len list) (by scalar_tac)
      have IH : Bounded (Counted.interface.listed_loop list address nxt)
          (((Slice.len list).val - nxt.val) *
            (1 + fictionet_core.Counted.addresses.Cidr.impl.address.cost +
              Counted.kinds.same.cost)) :=
        ih _ (by scalar_tac) nxt rfl
      clear ih
      have haddr := fictionet_core.Counted.addresses.Cidr.impl.address.bounded
      have hsame := Counted.kinds.same.bounded
      bound_done
    · bound_done

/-- Step bound for `interface::listed`. -/
theorem listed_work (list : Slice fictionet_core.addresses.Cidr)
    (address : fictionet_core.addresses.Address) :
    Bounded (Counted.interface.listed list address)
      (1 + list.length *
        (1 + fictionet_core.Counted.addresses.Cidr.impl.address.cost + Counted.kinds.same.cost)) := by
  unfold Counted.interface.listed
  apply Bounded.bind_tick
  exact (listed_loop_rounds_le list address 0#usize).mono (by simp)

/-- Round bound for `interface::lists_anycast_loop`. -/
theorem lists_anycast_loop_rounds_le (list : Slice fictionet_core.addresses.Cidr)
    (address : fictionet_core.addresses.Address) (at_ : Usize) :
    Bounded (Counted.interface.lists_anycast_loop list address at_)
      (((Slice.len list).val - at_.val) *
        (1 + Counted.kinds.anycast_of.cost + Counted.kinds.same.cost)) := by
  generalize hk : (Slice.len list).val - at_.val = k
  induction k using Nat.strong_induction_on generalizing at_ with
  | _ k ih =>
    subst hk
    rw [Counted.interface.lists_anycast_loop]
    bound_ite
    · rename_i h
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next at_ (Slice.len list) (by scalar_tac)
      have IH : Bounded (Counted.interface.lists_anycast_loop list address nxt)
          (((Slice.len list).val - nxt.val) *
            (1 + Counted.kinds.anycast_of.cost + Counted.kinds.same.cost)) :=
        ih _ (by scalar_tac) nxt rfl
      clear ih
      have hany := Counted.kinds.anycast_of.bounded
      have hsame := Counted.kinds.same.bounded
      bound_done_split
    · bound_done

/-- Step bound for `interface::lists_anycast`. -/
theorem lists_anycast_work (list : Slice fictionet_core.addresses.Cidr)
    (address : fictionet_core.addresses.Address) :
    Bounded (Counted.interface.lists_anycast list address)
      (1 + list.length * (1 + Counted.kinds.anycast_of.cost + Counted.kinds.same.cost)) := by
  unfold Counted.interface.lists_anycast
  apply Bounded.bind_tick
  exact (lists_anycast_loop_rounds_le list address 0#usize).mono (by simp)

/-- Constant step bound for `interface::holds`. -/
noncomputable def holdsCost : Nat :=
  1 + (Counted.interface.at.cost + givenAddrsHoldsCost +
    fictionet_layer_ip.Counted.given.GivenAddrs.as_slice.cost +
    (1 + 8 * (1 + Counted.kinds.anycast_of.cost + Counted.kinds.same.cost)))

theorem holds_work {D : Type _} (ports : Slice (interface.Port D)) (port : Usize)
    (address : fictionet_core.addresses.Address) :
    Bounded (Counted.interface.holds ports port address) holdsCost := by
  unfold Counted.interface.holds holdsCost
  apply Bounded.bind_tick
  refine Bounded.bind_sub (Counted.interface.at.bounded ports port) ?_ (by omega)
  intro o _ _
  cases o with
  | none => exact Bounded.pure_le _ _
  | some used =>
    refine Bounded.bind_sub (given_addrs_holds_work used.own address) ?_ (by omega)
    intro b _ _
    bound_ite
    · exact Bounded.pure_le _ _
    · refine Bounded.bind_sub
        (fictionet_layer_ip.Counted.given.GivenAddrs.as_slice.bounded used.own) ?_ (by omega)
      intro s c run
      have hlen := given_addrs_as_slice_len_le used.own s c run
      exact (lists_anycast_work s address).mono (by
        have := Nat.mul_le_mul_right (1 + Counted.kinds.anycast_of.cost + Counted.kinds.same.cost) hlen
        omega)

/-- Round bound for `interface::owns_loop`. -/
theorem owns_loop_rounds_le {D : Type _} (ports : Slice (interface.Port D))
    (address : fictionet_core.addresses.Address) (port : Usize) :
    Bounded (Counted.interface.owns_loop ports address port)
      (((Slice.len ports).val - port.val) * (1 + holdsCost)) := by
  generalize hk : (Slice.len ports).val - port.val = k
  induction k using Nat.strong_induction_on generalizing port with
  | _ k ih =>
    subst hk
    rw [Counted.interface.owns_loop]
    bound_ite
    · rename_i h
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next port (Slice.len ports) (by scalar_tac)
      have IH : Bounded (Counted.interface.owns_loop ports address nxt)
          (((Slice.len ports).val - nxt.val) * (1 + holdsCost)) :=
        ih _ (by scalar_tac) nxt rfl
      clear ih
      have hh := holds_work ports port address
      rw [show (Slice.len ports).val - port.val = 1 + ((Slice.len ports).val - nxt.val) by scalar_tac,
        Nat.add_mul, Nat.one_mul]
      bound_done
    · bound_done

/-- Linear step bound in `ports.length` for `interface::owns`. -/
theorem owns_work {D : Type _} (ports : Slice (interface.Port D)) (from_ : rules.Origin)
    (address : fictionet_core.addresses.Address) :
    Bounded (Counted.interface.owns ports from_ address)
      (1 + Counted.kinds.is_link_local.cost + (holdsCost + ports.length * (1 + holdsCost))) := by
  unfold Counted.interface.owns
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub (Counted.kinds.is_link_local.bounded address) ?_ (by omega)
  intro b _ _
  bound_ite
  · cases from_ with
    | Host => exact Bounded.pure_le _ _
    | Port p => exact (holds_work ports p address).mono (by omega)
  · exact (owns_loop_rounds_le ports address 0#usize).mono (by simp; omega)

/-- Round bound for `interface::has_unicast_loop`. -/
theorem has_unicast_loop_rounds_le {D : Type _} (ports : Slice (interface.Port D))
    (address : fictionet_core.addresses.Address) (port : Usize) :
    Bounded (Counted.interface.has_unicast_loop ports address port)
      (((Slice.len ports).val - port.val) * (1 + Counted.interface.at.cost + givenAddrsHoldsCost)) := by
  generalize hk : (Slice.len ports).val - port.val = k
  induction k using Nat.strong_induction_on generalizing port with
  | _ k ih =>
    subst hk
    rw [Counted.interface.has_unicast_loop]
    bound_ite
    · rename_i h
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next port (Slice.len ports) (by scalar_tac)
      have IH : Bounded (Counted.interface.has_unicast_loop ports address nxt)
          (((Slice.len ports).val - nxt.val) *
            (1 + Counted.interface.at.cost + givenAddrsHoldsCost)) :=
        ih _ (by scalar_tac) nxt rfl
      clear ih
      have hat := Counted.interface.at.bounded ports port
      have hh := fun (u : interface.Used D) => given_addrs_holds_work u.own address
      rw [show (Slice.len ports).val - port.val = 1 + ((Slice.len ports).val - nxt.val) by scalar_tac,
        Nat.add_mul, Nat.one_mul]
      bound_done_split
    · bound_done

/-- Linear step bound in `ports.length` for `interface::has_unicast`. -/
theorem has_unicast_work {D : Type _} (ports : Slice (interface.Port D))
    (address : fictionet_core.addresses.Address) :
    Bounded (Counted.interface.has_unicast ports address)
      (1 + ports.length * (1 + Counted.interface.at.cost + givenAddrsHoldsCost)) := by
  unfold Counted.interface.has_unicast
  apply Bounded.bind_tick
  exact (has_unicast_loop_rounds_le ports address 0#usize).mono (by simp)

/-- Round bound for `Used::network_of_loop`. -/
theorem network_of_loop_rounds_le (address : fictionet_core.addresses.Address)
    (own : Slice fictionet_core.addresses.Cidr) (longest : Option U8) (at_ : Usize) :
    Bounded (Counted.interface.Used.network_of_loop address own longest at_)
      (((Slice.len own).val - at_.val) *
        (1 + fictionet_core.Counted.addresses.Cidr.impl.length.cost +
          fictionet_core.Counted.addresses.Cidr.contains.cost)) := by
  generalize hk : (Slice.len own).val - at_.val = k
  induction k using Nat.strong_induction_on generalizing longest at_ with
  | _ k ih =>
    subst hk
    rw [Counted.interface.Used.network_of_loop]
    bound_ite
    · rename_i h
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next at_ (Slice.len own) (by scalar_tac)
      have IH : ∀ l, Bounded (Counted.interface.Used.network_of_loop address own l nxt)
          (((Slice.len own).val - nxt.val) *
            (1 + fictionet_core.Counted.addresses.Cidr.impl.length.cost +
              fictionet_core.Counted.addresses.Cidr.contains.cost)) :=
        fun l => ih _ (by scalar_tac) l nxt rfl
      clear ih
      have hlen := fictionet_core.Counted.addresses.Cidr.impl.length.bounded
      have hcov := fictionet_core.Counted.addresses.Cidr.contains.bounded
      bound_done_split
    · bound_done

/-- Constant step bound for `Used::network_of`. -/
noncomputable def usedNetworkOfCost : Nat :=
  1 + (fictionet_layer_ip.Counted.given.GivenAddrs.as_slice.cost +
    8 * (1 + fictionet_core.Counted.addresses.Cidr.impl.length.cost +
      fictionet_core.Counted.addresses.Cidr.contains.cost))

theorem used_network_of_work {D : Type _} (self : interface.Used D)
    (address : fictionet_core.addresses.Address) :
    Bounded (Counted.interface.Used.network_of self address) usedNetworkOfCost := by
  unfold Counted.interface.Used.network_of usedNetworkOfCost
  apply Bounded.bind_tick
  apply Bounded.bind_dep (fictionet_layer_ip.Counted.given.GivenAddrs.as_slice.bounded self.own)
  intro own c run
  have hlen := given_addrs_as_slice_len_le self.own own c run
  exact (network_of_loop_rounds_le address own none 0#usize).mono (by
    have hzero : (0#usize : Usize).val = 0 := rfl
    simp only [hzero, Nat.sub_zero]
    have hmul : (Slice.len own).val ≤ 8 := by simpa [Slice.len_val] using hlen
    have := Nat.mul_le_mul_right
      (1 + fictionet_core.Counted.addresses.Cidr.impl.length.cost +
        fictionet_core.Counted.addresses.Cidr.contains.cost) hmul
    omega)

/-- Constant step bound for `interface::network_of`. -/
theorem network_of_work {D : Type _} (ports : Slice (interface.Port D)) (port : Usize)
    (address : fictionet_core.addresses.Address) :
    Bounded (Counted.interface.network_of ports port address)
      (1 + Counted.interface.at.cost + usedNetworkOfCost) := by
  unfold Counted.interface.network_of
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub (Counted.interface.at.bounded ports port) ?_ (by omega)
  intro o _ _
  cases o with
  | none => exact Bounded.pure_le _ _
  | some used => exact (used_network_of_work used address).mono (by omega)

/-- Round bound for `Used::is_shared_loop`. -/
theorem is_shared_loop_rounds_le (a b : fictionet_core.addresses.Address)
    (own : Slice fictionet_core.addresses.Cidr) (at_ : Usize) :
    Bounded (Counted.interface.Used.is_shared_loop a b own at_)
      (((Slice.len own).val - at_.val) *
        (1 + fictionet_core.Counted.addresses.Cidr.contains.cost +
          fictionet_core.Counted.addresses.Cidr.contains.cost)) := by
  generalize hk : (Slice.len own).val - at_.val = k
  induction k using Nat.strong_induction_on generalizing at_ with
  | _ k ih =>
    subst hk
    rw [Counted.interface.Used.is_shared_loop]
    bound_ite
    · rename_i h
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next at_ (Slice.len own) (by scalar_tac)
      have IH : Bounded (Counted.interface.Used.is_shared_loop a b own nxt)
          (((Slice.len own).val - nxt.val) *
            (1 + fictionet_core.Counted.addresses.Cidr.contains.cost +
              fictionet_core.Counted.addresses.Cidr.contains.cost)) :=
        ih _ (by scalar_tac) nxt rfl
      clear ih
      have hcov := fictionet_core.Counted.addresses.Cidr.contains.bounded
      bound_done
    · bound_done

/-- Constant step bound for `Used::is_shared`. -/
noncomputable def usedIsSharedCost : Nat :=
  1 + (fictionet_layer_ip.Counted.given.GivenAddrs.as_slice.cost +
    8 * (1 + fictionet_core.Counted.addresses.Cidr.contains.cost +
      fictionet_core.Counted.addresses.Cidr.contains.cost))

theorem used_is_shared_work {D : Type _} (self : interface.Used D)
    (a b : fictionet_core.addresses.Address) :
    Bounded (Counted.interface.Used.is_shared self a b) usedIsSharedCost := by
  unfold Counted.interface.Used.is_shared usedIsSharedCost
  apply Bounded.bind_tick
  apply Bounded.bind_dep (fictionet_layer_ip.Counted.given.GivenAddrs.as_slice.bounded self.own)
  intro own c run
  have hlen := given_addrs_as_slice_len_le self.own own c run
  exact (is_shared_loop_rounds_le a b own 0#usize).mono (by
    have hzero : (0#usize : Usize).val = 0 := rfl
    simp only [hzero, Nat.sub_zero]
    have hmul : (Slice.len own).val ≤ 8 := by simpa [Slice.len_val] using hlen
    have := Nat.mul_le_mul_right
      (1 + fictionet_core.Counted.addresses.Cidr.contains.cost +
        fictionet_core.Counted.addresses.Cidr.contains.cost) hmul
    omega)

/-- Round bound for `Used::broadcasts_loop`. -/
theorem broadcasts_loop_rounds_le (address : fictionet_core.addresses.Address)
    (own : Slice fictionet_core.addresses.Cidr) (at_ : Usize) :
    Bounded (Counted.interface.Used.broadcasts_loop address own at_)
      (((Slice.len own).val - at_.val) * (1 + Counted.kinds.is_broadcast_of.cost)) := by
  generalize hk : (Slice.len own).val - at_.val = k
  induction k using Nat.strong_induction_on generalizing at_ with
  | _ k ih =>
    subst hk
    rw [Counted.interface.Used.broadcasts_loop]
    bound_ite
    · rename_i h
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next at_ (Slice.len own) (by scalar_tac)
      have IH : Bounded (Counted.interface.Used.broadcasts_loop address own nxt)
          (((Slice.len own).val - nxt.val) * (1 + Counted.kinds.is_broadcast_of.cost)) :=
        ih _ (by scalar_tac) nxt rfl
      clear ih
      have hbc := Counted.kinds.is_broadcast_of.bounded
      bound_done
    · bound_done

/-- Constant step bound for `Used::broadcasts`. -/
noncomputable def usedBroadcastsCost : Nat :=
  1 + (fictionet_layer_ip.Counted.given.GivenAddrs.as_slice.cost +
    8 * (1 + Counted.kinds.is_broadcast_of.cost))

theorem used_broadcasts_work {D : Type _} (self : interface.Used D)
    (address : fictionet_core.addresses.Address) :
    Bounded (Counted.interface.Used.broadcasts self address) usedBroadcastsCost := by
  unfold Counted.interface.Used.broadcasts usedBroadcastsCost
  apply Bounded.bind_tick
  apply Bounded.bind_dep (fictionet_layer_ip.Counted.given.GivenAddrs.as_slice.bounded self.own)
  intro own c run
  have hlen := given_addrs_as_slice_len_le self.own own c run
  exact (broadcasts_loop_rounds_le address own 0#usize).mono (by
    have hzero : (0#usize : Usize).val = 0 := rfl
    simp only [hzero, Nat.sub_zero]
    have hmul : (Slice.len own).val ≤ 8 := by simpa [Slice.len_val] using hlen
    have := Nat.mul_le_mul_right (1 + Counted.kinds.is_broadcast_of.cost) hmul
    omega)

/-- Constant step bound for `interface::broadcasts`. -/
theorem broadcasts_work {D : Type _} (ports : Slice (interface.Port D)) (port : Usize)
    (address : fictionet_core.addresses.Address) :
    Bounded (Counted.interface.broadcasts ports port address)
      (1 + Counted.interface.at.cost + usedBroadcastsCost) := by
  unfold Counted.interface.broadcasts
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub (Counted.interface.at.bounded ports port) ?_ (by omega)
  intro o _ _
  cases o with
  | none => exact Bounded.pure_le _ _
  | some used => exact (used_broadcasts_work used address).mono (by omega)

/-- Round bound for `Used::link_local_loop`. -/
theorem link_local_loop_rounds_le (own : Slice fictionet_core.addresses.Cidr) (at_ : Usize) :
    Bounded (Counted.interface.Used.link_local_loop own at_)
      (((Slice.len own).val - at_.val) *
        (1 + fictionet_core.Counted.addresses.Cidr.impl.address.cost +
          Counted.kinds.is_v4.cost + Counted.kinds.is_link_local.cost)) := by
  generalize hk : (Slice.len own).val - at_.val = k
  induction k using Nat.strong_induction_on generalizing at_ with
  | _ k ih =>
    subst hk
    rw [Counted.interface.Used.link_local_loop]
    bound_ite
    · rename_i h
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next at_ (Slice.len own) (by scalar_tac)
      have IH : Bounded (Counted.interface.Used.link_local_loop own nxt)
          (((Slice.len own).val - nxt.val) *
            (1 + fictionet_core.Counted.addresses.Cidr.impl.address.cost +
              Counted.kinds.is_v4.cost + Counted.kinds.is_link_local.cost)) :=
        ih _ (by scalar_tac) nxt rfl
      clear ih
      have haddr := fictionet_core.Counted.addresses.Cidr.impl.address.bounded
      have hv4 := Counted.kinds.is_v4.bounded
      have hll := Counted.kinds.is_link_local.bounded
      bound_done
    · bound_done

/-- Constant step bound for `Used::link_local`. -/
noncomputable def usedLinkLocalCost : Nat :=
  1 + (fictionet_layer_ip.Counted.given.GivenAddrs.as_slice.cost +
    8 * (1 + fictionet_core.Counted.addresses.Cidr.impl.address.cost +
      Counted.kinds.is_v4.cost + Counted.kinds.is_link_local.cost))

theorem used_link_local_work {D : Type _} (self : interface.Used D) :
    Bounded (Counted.interface.Used.link_local self) usedLinkLocalCost := by
  unfold Counted.interface.Used.link_local usedLinkLocalCost
  apply Bounded.bind_tick
  apply Bounded.bind_dep (fictionet_layer_ip.Counted.given.GivenAddrs.as_slice.bounded self.own)
  intro own c run
  have hlen := given_addrs_as_slice_len_le self.own own c run
  exact (link_local_loop_rounds_le own 0#usize).mono (by
    have hzero : (0#usize : Usize).val = 0 := rfl
    simp only [hzero, Nat.sub_zero]
    have hmul : (Slice.len own).val ≤ 8 := by simpa [Slice.len_val] using hlen
    have := Nat.mul_le_mul_right
      (1 + fictionet_core.Counted.addresses.Cidr.impl.address.cost +
        Counted.kinds.is_v4.cost + Counted.kinds.is_link_local.cost) hmul
    omega)

end RouterProofs.Work.Interface
