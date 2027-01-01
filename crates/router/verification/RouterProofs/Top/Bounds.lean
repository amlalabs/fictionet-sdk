import RouterAcceptance.Native
import FictionetRouterCounted.router_Router_device_mut
import FictionetRouterCounted.router_Router_counts
import FictionetRouterCounted.router_Router_Insts_Fictionet_stackDeviceDevice_release
import RouterProofs.Work.Router
import RouterProofs.Work.TableRest
import RouterProofs.Work.Kinds
import RouterProofs.Work.Interface.Scans
import RouterProofs.Work.Routes

/-! # Numeric step bounds against `RouterAccept.stepsOf`

Relates the counted step bounds proved in `RouterProofs.Work.*` to the public
`RouterAccept.stepsOf` budget for every public router call. -/

open Aeneas Aeneas.Std fictionet_router RouterAccept

set_option autoImplicit false

namespace RouterProofs.Top

/-! ## Lower bounds on `stepsOf` -/

/-- The inner factor of `stepsOf`. -/
def innerBudget (slots mtu : Nat) (n : Sizes) : Nat :=
  1024 * slots + 4096 * n.ports + 128 * (n.routes + mtu + n.length) + 131072

theorem stepsOf_eq (slots mtu : Nat) (n : Sizes) :
    stepsOf slots mtu n = (n.ports + 1) * (slots + 1) * innerBudget slots mtu n := rfl

theorem stepsOf_ge_inner (slots mtu : Nat) (n : Sizes) :
    innerBudget slots mtu n ≤ stepsOf slots mtu n := by
  rw [stepsOf_eq]
  have h1 : 1 ≤ (n.ports + 1) * (slots + 1) := by
    have hp : 1 ≤ n.ports + 1 := Nat.succ_le_succ (Nat.zero_le _)
    have hs : 1 ≤ slots + 1 := Nat.succ_le_succ (Nat.zero_le _)
    exact Nat.mul_le_mul hp hs
  calc innerBudget slots mtu n
      = 1 * innerBudget slots mtu n := (Nat.one_mul _).symm
    _ ≤ (n.ports + 1) * (slots + 1) * innerBudget slots mtu n := Nat.mul_le_mul_right _ h1

theorem stepsOf_ge_const (slots mtu : Nat) (n : Sizes) :
    8192 ≤ stepsOf slots mtu n :=
  Nat.le_trans (by unfold innerBudget; omega) (stepsOf_ge_inner slots mtu n)

theorem stepsOf_ge_ports_inner (slots mtu : Nat) (n : Sizes) :
    (n.ports + 1) * innerBudget slots mtu n ≤ stepsOf slots mtu n := by
  rw [stepsOf_eq]
  have hs : 1 ≤ slots + 1 := Nat.succ_le_succ (Nat.zero_le _)
  have hmul : n.ports + 1 ≤ (n.ports + 1) * (slots + 1) := by
    calc n.ports + 1 = (n.ports + 1) * 1 := (Nat.mul_one _).symm
      _ ≤ (n.ports + 1) * (slots + 1) := Nat.mul_le_mul_left _ hs
  exact Nat.mul_le_mul_right _ hmul

theorem stepsOf_ge_slots_inner (slots mtu : Nat) (n : Sizes) :
    (slots + 1) * innerBudget slots mtu n ≤ stepsOf slots mtu n := by
  rw [stepsOf_eq]
  have hp : 1 ≤ n.ports + 1 := Nat.succ_le_succ (Nat.zero_le _)
  have hmul : slots + 1 ≤ (n.ports + 1) * (slots + 1) := by
    calc slots + 1 = 1 * (slots + 1) := (Nat.one_mul _).symm
      _ ≤ (n.ports + 1) * (slots + 1) := Nat.mul_le_mul_right _ hp
  exact Nat.mul_le_mul_right _ hmul

theorem stepsOf_ge_ports_const (slots mtu : Nat) (n : Sizes) :
    (n.ports + 1) * 8192 ≤ stepsOf slots mtu n :=
  Nat.le_trans (Nat.mul_le_mul_left _ (by unfold innerBudget; omega))
    (stepsOf_ge_ports_inner slots mtu n)

theorem stepsOf_ge_slots_const (slots mtu : Nat) (n : Sizes) :
    (slots + 1) * 8192 ≤ stepsOf slots mtu n :=
  Nat.le_trans (Nat.mul_le_mul_left _ (by unfold innerBudget; omega))
    (stepsOf_ge_slots_inner slots mtu n)

theorem stepsOf_ge_linear (slots mtu : Nat) (n : Sizes) :
    1024 * slots + 128 * n.routes + 8192 * n.ports + 32 * (mtu + n.length) + 8192 ≤
      stepsOf slots mtu n := by
  have h1 := stepsOf_ge_ports_inner slots mtu n
  have h2 : (n.ports + 1) * innerBudget slots mtu n =
      n.ports * innerBudget slots mtu n + innerBudget slots mtu n := by
    rw [Nat.add_mul, Nat.one_mul]
  have h3 : n.ports * 8192 ≤ n.ports * innerBudget slots mtu n :=
    Nat.mul_le_mul_left _ (by unfold innerBudget; omega)
  have h4 : 8192 * n.ports = n.ports * 8192 := Nat.mul_comm _ _
  have h5 : 128 * (n.routes + mtu + n.length) = 128 * n.routes + 128 * mtu + 128 * n.length := by
    rw [Nat.mul_add, Nat.mul_add]
  have h6 : 32 * (mtu + n.length) = 32 * mtu + 32 * n.length := by rw [Nat.mul_add]
  unfold innerBudget at h1 h2 h3
  omega

theorem stepsOf_ge_slots_linear (slots mtu : Nat) (n : Sizes) :
    (slots + 1) * (1024 * slots + 128 * n.routes + 8192 * n.ports + 32 * (mtu + n.length) + 8192) ≤
      stepsOf slots mtu n := by
  rw [stepsOf_eq]
  have hinner :
      1024 * slots + 128 * n.routes + 8192 * n.ports + 32 * (mtu + n.length) + 8192 ≤
        (n.ports + 1) * innerBudget slots mtu n := by
    have h2 : (n.ports + 1) * innerBudget slots mtu n =
        n.ports * innerBudget slots mtu n + innerBudget slots mtu n := by
      rw [Nat.add_mul, Nat.one_mul]
    have h3 : n.ports * 8192 ≤ n.ports * innerBudget slots mtu n :=
      Nat.mul_le_mul_left _ (by unfold innerBudget; omega)
    have h4 : 8192 * n.ports = n.ports * 8192 := Nat.mul_comm _ _
    have h5 : 128 * (n.routes + mtu + n.length) = 128 * n.routes + 128 * mtu + 128 * n.length := by
      rw [Nat.mul_add, Nat.mul_add]
    have h6 : 32 * (mtu + n.length) = 32 * mtu + 32 * n.length := by rw [Nat.mul_add]
    unfold innerBudget at h2 h3 ⊢
    omega
  have hmul := Nat.mul_le_mul_left (slots + 1) hinner
  have hassoc : (slots + 1) * ((n.ports + 1) * innerBudget slots mtu n) =
      (n.ports + 1) * (slots + 1) * innerBudget slots mtu n := by
    rw [← Nat.mul_assoc, Nat.mul_comm (slots + 1) (n.ports + 1)]
  rw [← hassoc]
  exact hmul

/-! ## Concrete numeral bounds on per-step costs -/

theorem allFitStepCost_le : Counted.allFitStepCost ≤ 16 := by
  unfold Counted.allFitStepCost; cost_norm; omega

theorem pollAtStepCost_le : Counted.pollAtStepCost ≤ 16 := by
  unfold Counted.pollAtStepCost; cost_norm; omega

theorem pollAtTailCost_le : Counted.pollAtTailCost ≤ 64 := by
  unfold Counted.pollAtTailCost; cost_norm; omega

theorem setRuleStepCost_le : Counted.setRuleStepCost ≤ 64 := by
  unfold Counted.setRuleStepCost; cost_norm; omega

theorem emptyStepCost_le : Counted.emptyStepCost ≤ 128 := by
  unfold Counted.emptyStepCost; cost_norm; omega

theorem firstForHostStepCost_le : Counted.firstForHostStepCost ≤ 32 := by
  unfold Counted.firstForHostStepCost; cost_norm; omega

theorem addressesStepCost_le : Counted.addressesStepCost 8 ≤ 1024 := by
  unfold Counted.addressesStepCost Counted.listAddAllStepCost Counted.listAddMaxCost
    Counted.listAddStepCost Counted.listAddBaseCost
  cost_norm; omega

theorem routeForRoundCost_le : Work.routeForRoundCost ≤ 32 := by
  unfold Work.routeForRoundCost; omega

theorem areSoundRoundCost_le : Work.areSoundRoundCost Work.Kinds.isUnicastCost ≤ 64 := by
  unfold Work.areSoundRoundCost Work.Kinds.isUnicastCost; cost_norm; omega

theorem findExpiryRoundCost_le : Work.findExpiryRoundCost ≤ 16 := by
  unfold Work.findExpiryRoundCost; cost_norm; omega

theorem busiestRoundCost_le : Work.busiestRoundCost ≤ 16 := by
  unfold Work.busiestRoundCost; cost_norm; omega

theorem holdsCost_le : Work.Interface.holdsCost ≤ 128 := by
  unfold Work.Interface.holdsCost Work.Interface.givenAddrsHoldsCost
  cost_norm; omega

theorem usedBroadcastsCost_le : Work.Interface.usedBroadcastsCost ≤ 64 := by
  unfold Work.Interface.usedBroadcastsCost; cost_norm; omega

theorem usedNetworkOfCost_le : Work.Interface.usedNetworkOfCost ≤ 64 := by
  unfold Work.Interface.usedNetworkOfCost; cost_norm; omega

/-! ## Composed step budgets matching `RouterProofs.Work.*` -/

/-- Bound on `interface::owns` from `Work.Interface.owns_work`. -/
noncomputable abbrev ownsBound (P : Nat) : Nat :=
  1 + Counted.kinds.is_link_local.cost +
    (Work.Interface.holdsCost + P * (1 + Work.Interface.holdsCost))

/-- Bound on `interface::broadcasts` from `Work.Interface.broadcasts_work`. -/
noncomputable abbrev broadcastsBound : Nat :=
  1 + Counted.interface.at.cost + Work.Interface.usedBroadcastsCost

/-- Bound on `interface::network_of` from `Work.Interface.network_of_work`. -/
noncomputable abbrev networkOfBound : Nat :=
  1 + Counted.interface.at.cost + Work.Interface.usedNetworkOfCost

/-- Bound on `Table::way` from `Work.table_way_bounded`. -/
noncomputable abbrev wayBound (P R : Nat) : Nat :=
  14 + Counted.kinds.is_link_local.cost + Counted.kinds.is_v4.cost +
    2 * Counted.kinds.is_group.cost + Counted.kinds.is_group_of_link.cost +
    Work.Kinds.isUnicastCost + Counted.table.out_of.cost +
    fictionet_core.Counted.addresses.Cidr.impl.address.cost +
    fictionet_core.Counted.addresses.Cidr.impl.length.cost +
    2 * ownsBound P + (Work.routeForBaseCost + R * Work.routeForRoundCost) +
    P * (1 + broadcastsBound) + P * (1 + networkOfBound)

/-- Bound on `Table::still_finds` from `Work.table_still_finds_bounded`. -/
noncomputable abbrev stillFindsBound (P R : Nat) : Nat :=
  1 + wayBound P R + Counted.table.is_same_hop.cost

/-- Bound on `Router::drop_changed` from `router.Router.drop_changed.work_le`. -/
noncomputable abbrev dropChangedBound (P R S : Nat) : Nat :=
  1 + Counted.queue.Queue.impl.first.cost +
    S * Counted.dropChangedStepCost (stillFindsBound P R) +
    (1 + Counted.queue.Queue.len.cost)

/-- Bound on `Router::advance` from `router.Router.advance.work_le`. -/
noncomputable abbrev advanceBound (P R S : Nat) : Nat :=
  1 + Counted.table.Table.advance.cost + (2 + R * Work.findExpiryRoundCost) +
    dropChangedBound P R S

/-- Bound on `Table::default_port` from `Work.table_default_port_bounded`. -/
noncomputable abbrev defaultPortBound (R : Nat) : Nat :=
  1 + fictionet_core.Counted.addresses.Address.v4.cost +
    fictionet_core.Counted.addresses.Address.v6.cost +
    Counted.table.Table.port.cost +
    2 * (Work.routeForBaseCost + R * Work.routeForRoundCost)

/-- Bound on `Router::new` from `router.Router.new.work_le`. -/
noncomputable abbrev routerNewBound (P R S : Nat) : Nat :=
  4 + (1 + R * Work.areSoundRoundCost Work.Kinds.isUnicastCost) +
    (1 + P * Counted.allFitStepCost) +
    fictionet_stack.Counted.time.Instant.from_micros.cost +
    fictionet_layer_ip.Counted.icmp.Limit.new.cost +
    (4 + 33 * R + Work.sortCost R) +
    (2 + R * Work.findExpiryRoundCost) + (2 + S)

theorem wayBound_le (P R : Nat) : wayBound P R ≤ 4096 + 32 * R + 512 * P := by
  have hh := holdsCost_le
  have hb := usedBroadcastsCost_le
  have hn := usedNetworkOfCost_le
  have hr := routeForRoundCost_le
  have h1 : P * (1 + Work.Interface.holdsCost) ≤ P * 129 :=
    Nat.mul_le_mul_left P (by omega)
  have h2 : R * Work.routeForRoundCost ≤ R * 32 :=
    Nat.mul_le_mul_left R hr
  have h3 : P * (1 + broadcastsBound) ≤ P * 70 := by
    have hat : Counted.interface.at.cost ≤ 4 := by cost_norm; omega
    have hbc : broadcastsBound ≤ 69 := by unfold broadcastsBound; omega
    exact Nat.mul_le_mul_left P (by omega)
  have h4 : P * (1 + networkOfBound) ≤ P * 70 := by
    have hat : Counted.interface.at.cost ≤ 4 := by cost_norm; omega
    have hnc : networkOfBound ≤ 69 := by unfold networkOfBound; omega
    exact Nat.mul_le_mul_left P (by omega)
  have hbase : 14 + Counted.kinds.is_link_local.cost + Counted.kinds.is_v4.cost +
      2 * Counted.kinds.is_group.cost + Counted.kinds.is_group_of_link.cost +
      Work.Kinds.isUnicastCost + Counted.table.out_of.cost +
      fictionet_core.Counted.addresses.Cidr.impl.address.cost +
      fictionet_core.Counted.addresses.Cidr.impl.length.cost +
      2 * (1 + Counted.kinds.is_link_local.cost) ≤ 128 := by
    unfold Work.Kinds.isUnicastCost; cost_norm; omega
  unfold wayBound ownsBound Work.routeForBaseCost
  omega

theorem dropChangedStepCost_le (P R : Nat) :
    Counted.dropChangedStepCost (stillFindsBound P R) ≤ 4224 + 32 * R + 512 * P := by
  have hw := wayBound_le P R
  have hextra : 1 + Counted.queue.Queue.len.cost + Counted.queue.Queue.slot.cost +
      1 + Counted.table.is_same_hop.cost + Counted.router.Router.drop_for.cost +
      Counted.queue.Queue.after.cost ≤ 128 := by
    cost_norm; omega
  unfold Counted.dropChangedStepCost stillFindsBound
  omega

theorem dropChangedBound_le (P R S : Nat) :
    dropChangedBound P R S ≤ 64 + S * (4224 + 32 * R + 512 * P) := by
  have hstep := dropChangedStepCost_le P R
  have hmul := Nat.mul_le_mul_left S hstep
  have hfix : 1 + Counted.queue.Queue.impl.first.cost + (1 + Counted.queue.Queue.len.cost) ≤ 64 := by
    cost_norm; omega
  unfold dropChangedBound
  omega

theorem advanceBound_le (P R S : Nat) :
    advanceBound P R S ≤ 128 + 16 * R + S * (4224 + 32 * R + 512 * P) := by
  have hdc := dropChangedBound_le P R S
  have hexp : R * Work.findExpiryRoundCost ≤ 16 * R := by
    have := Nat.mul_le_mul_left R findExpiryRoundCost_le; omega
  have hfix : 1 + Counted.table.Table.advance.cost + 2 ≤ 64 := by
    cost_norm; omega
  unfold advanceBound
  omega

/-! ## Public call bounds against `stepsOf` -/

/-- `Router::device_mut` fits in `stepsOf`. -/
theorem device_mut_steps_le (slots mtu : Nat) (n : Sizes) :
    Counted.router.Router.device_mut.cost ≤ stepsOf slots mtu n := by
  have hc : Counted.router.Router.device_mut.cost ≤ 8192 := by cost_norm; omega
  exact Nat.le_trans hc (stepsOf_ge_const slots mtu n)

/-- `Router::counts` fits in `stepsOf`. -/
theorem counts_steps_le (slots mtu : Nat) (n : Sizes) :
    Counted.router.Router.counts.cost ≤ stepsOf slots mtu n := by
  have hc : Counted.router.Router.counts.cost ≤ 8192 := by cost_norm; omega
  exact Nat.le_trans hc (stepsOf_ge_const slots mtu n)

/-- `Device::release` fits in `stepsOf`. -/
theorem release_steps_le (slots mtu : Nat) (n : Sizes) :
    Counted.router.Router.Insts.Fictionet_stackDeviceDevice.release.cost ≤ stepsOf slots mtu n := by
  have hc : Counted.router.Router.Insts.Fictionet_stackDeviceDevice.release.cost ≤ 8192 := by
    cost_norm; omega
  exact Nat.le_trans hc (stepsOf_ge_const slots mtu n)

/-- `Router::poll_at` fits in `stepsOf`. -/
theorem poll_at_steps_le {P slots mtu : Nat} {n : Sizes} (hP : P ≤ n.ports) :
    P * Counted.pollAtStepCost + Counted.pollAtTailCost ≤ stepsOf slots mtu n := by
  have h1 : P * Counted.pollAtStepCost ≤ n.ports * 16 :=
    Nat.mul_le_mul hP pollAtStepCost_le
  have h2 := pollAtTailCost_le
  have h3 := stepsOf_ge_ports_const slots mtu n
  have h4 : (n.ports + 1) * 8192 = n.ports * 8192 + 8192 := by rw [Nat.add_mul, Nat.one_mul]
  omega

/-- `Router::set_rule` fits in `stepsOf`. -/
theorem set_rule_steps_le (S mtu : Nat) (n : Sizes) :
    1 + Counted.queue.Queue.impl.first.cost + S * Counted.setRuleStepCost +
      (1 + Counted.queue.Queue.len.cost) ≤ stepsOf S mtu n := by
  have h1 : S * Counted.setRuleStepCost ≤ S * 64 := Nat.mul_le_mul_left S setRuleStepCost_le
  have hfix : 1 + Counted.queue.Queue.impl.first.cost + (1 + Counted.queue.Queue.len.cost) ≤ 64 := by
    cost_norm; omega
  have h2 := stepsOf_ge_slots_const S mtu n
  have h3 : (S + 1) * 8192 = S * 8192 + 8192 := by rw [Nat.add_mul, Nat.one_mul]
  omega

/-- `Router::addresses` fits in `stepsOf`. -/
theorem addresses_steps_le {P R slots mtu : Nat} {n : Sizes}
    (hP : P ≤ n.ports) (hR : R ≤ n.routes) :
    1 + defaultPortBound R + (P + 1) * Counted.addressesStepCost 8 + 1 ≤
      stepsOf slots mtu n := by
  have hdef : defaultPortBound R ≤ 7116 + 64 * R := by
    have h1 : R * Work.routeForRoundCost ≤ R * 32 := Nat.mul_le_mul_left R routeForRoundCost_le
    have hfix : 1 + fictionet_core.Counted.addresses.Address.v4.cost +
        fictionet_core.Counted.addresses.Address.v6.cost +
        Counted.table.Table.port.cost ≤ 16 := by
      cost_norm; omega
    unfold defaultPortBound Work.routeForBaseCost
    omega
  have haddr : (P + 1) * Counted.addressesStepCost 8 ≤ (n.ports + 1) * 1024 :=
    Nat.mul_le_mul (Nat.succ_le_succ hP) addressesStepCost_le
  have hlin := stepsOf_ge_linear slots mtu n
  have hexp : (n.ports + 1) * 1024 = 1024 * n.ports + 1024 := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
  omega

/-- Sorting the routes stays within what `routeStepsOf` has for it. -/
theorem sortCost_le {R Rmax : Nat} (hR : R ≤ Rmax) :
    Work.sortCost R ≤ Rmax * (Nat.log 2 Rmax + 1) * (Nat.log 2 Rmax + 18) :=
  have hlog := Nat.log_mono_right (b := 2) hR
  Nat.mul_le_mul (Nat.mul_le_mul hR (Nat.add_le_add_right hlog 1)) (Nat.add_le_add_right hlog 18)

/-- `PortsMade` followed by `Router::new` fits in `routeStepsOf` whenever each
`Port::new` takes at most 4096 steps. -/
theorem made_steps_le {P R S mtu KportNew : Nat} {n : Sizes}
    (hP : P ≤ n.ports) (hR : R ≤ n.routes) (hK : KportNew ≤ 4096) :
    P * KportNew + routerNewBound P R S ≤ routeStepsOf S mtu n := by
  have hpk : P * KportNew ≤ n.ports * 4096 := Nat.mul_le_mul hP hK
  have hsound : R * Work.areSoundRoundCost Work.Kinds.isUnicastCost ≤ n.routes * 64 :=
    Nat.mul_le_mul hR areSoundRoundCost_le
  have hfit : P * Counted.allFitStepCost ≤ n.ports * 16 :=
    Nat.mul_le_mul hP allFitStepCost_le
  have hexp : R * Work.findExpiryRoundCost ≤ n.routes * 16 :=
    Nat.mul_le_mul hR findExpiryRoundCost_le
  have hprep := sortCost_le hR
  have hfix : 4 + 1 + 1 + fictionet_stack.Counted.time.Instant.from_micros.cost +
      fictionet_layer_ip.Counted.icmp.Limit.new.cost + 6 + 2 + 2 ≤ 64 := by
    cost_norm; omega
  have hlin := stepsOf_ge_linear S mtu n
  unfold routerNewBound routeStepsOf
  omega

/-- `Router::set_routes` fits in `routeStepsOf`. -/
theorem set_routes_steps_le {P R S mtu : Nat} {n : Sizes}
    (hP : P ≤ n.ports) (hR : R ≤ n.routes) :
    3 + (1 + R * Work.areSoundRoundCost Work.Kinds.isUnicastCost) +
      (4 + 33 * R + Work.sortCost R) +
      (2 + R * Work.findExpiryRoundCost) + dropChangedBound P R S ≤
      routeStepsOf S mtu n := by
  have hsound : R * Work.areSoundRoundCost Work.Kinds.isUnicastCost ≤ n.routes * 64 :=
    Nat.mul_le_mul hR areSoundRoundCost_le
  have hexp : R * Work.findExpiryRoundCost ≤ n.routes * 16 :=
    Nat.mul_le_mul hR findExpiryRoundCost_le
  have hprep := sortCost_le hR
  have hdc := dropChangedBound_le P R S
  have hslots : S * (4224 + 32 * R + 512 * P) ≤
      S * (1024 * S + 128 * n.routes + 8192 * n.ports + 32 * (mtu + n.length) + 8192) :=
    Nat.mul_le_mul_left S (by omega)
  have htot := stepsOf_ge_slots_linear S mtu n
  have hexpand :
      (S + 1) * (1024 * S + 128 * n.routes + 8192 * n.ports + 32 * (mtu + n.length) + 8192) =
        S * (1024 * S + 128 * n.routes + 8192 * n.ports + 32 * (mtu + n.length) + 8192) +
          (1024 * S + 128 * n.routes + 8192 * n.ports + 32 * (mtu + n.length) + 8192) := by
    rw [Nat.add_mul, Nat.one_mul]
  unfold routeStepsOf
  omega

/-- `Device::receive` fits in `stepsOf`. -/
theorem receive_steps_le {P R S mtu : Nat} {n : Sizes}
    (hP : P ≤ n.ports) (hR : R ≤ n.routes) :
    1 + Counted.router.Router.free_read.cost + advanceBound P R S +
      (1 + Counted.queue.Queue.impl.first.cost + S * Counted.firstForHostStepCost +
        (1 + Counted.queue.Queue.len.cost)) +
      Counted.queue.Queue.slot.cost + Counted.table.Table.one_goes.cost +
      Counted.queue.Queue.remove.cost + Counted.queue.Queue.slot.cost +
      Counted.memory.Slot.impl.octets.cost ≤ stepsOf S mtu n := by
  have hadv := advanceBound_le P R S
  have hfh : S * Counted.firstForHostStepCost ≤ S * 32 :=
    Nat.mul_le_mul_left S firstForHostStepCost_le
  have hfix : 1 + Counted.router.Router.free_read.cost +
      (1 + Counted.queue.Queue.impl.first.cost + (1 + Counted.queue.Queue.len.cost)) +
      Counted.queue.Queue.slot.cost + Counted.table.Table.one_goes.cost +
      Counted.queue.Queue.remove.cost + Counted.queue.Queue.slot.cost +
      Counted.memory.Slot.impl.octets.cost ≤ 128 := by
    cost_norm; omega
  have hsum : S * (4224 + 32 * R + 512 * P) + S * 32 ≤
      S * (1024 * S + 128 * n.routes + 8192 * n.ports + 32 * (mtu + n.length) + 8192) := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left S (by omega)
  have htot := stepsOf_ge_slots_linear S mtu n
  have hexpand :
      (S + 1) * (1024 * S + 128 * n.routes + 8192 * n.ports + 32 * (mtu + n.length) + 8192) =
        S * (1024 * S + 128 * n.routes + 8192 * n.ports + 32 * (mtu + n.length) + 8192) +
          (1024 * S + 128 * n.routes + 8192 * n.ports + 32 * (mtu + n.length) + 8192) := by
    rw [Nat.add_mul, Nat.one_mul]
  omega

/-- `Device::transmit` fits in `stepsOf`. -/
theorem transmit_steps_le {P R S mtu : Nat} {n : Sizes}
    (hP : P ≤ n.ports) (hR : R ≤ n.routes) :
    1 + advanceBound P R S + Counted.queue.Queue.has_free.cost +
      (2 + Counted.table.Table.impl.waiting.cost + P * Work.busiestRoundCost) +
      Counted.queue.Queue.at_hand_mut.cost + Counted.memory.Slot.begin.cost +
      Counted.memory.Slot.room.cost ≤ stepsOf S mtu n := by
  have hadv := advanceBound_le P R S
  have hbusy : P * Work.busiestRoundCost ≤ n.ports * 16 :=
    Nat.mul_le_mul hP busiestRoundCost_le
  have hfix : 1 + Counted.queue.Queue.has_free.cost +
      (2 + Counted.table.Table.impl.waiting.cost) +
      Counted.queue.Queue.at_hand_mut.cost + Counted.memory.Slot.begin.cost +
      Counted.memory.Slot.room.cost ≤ 64 := by
    cost_norm; omega
  have hslots : S * (4224 + 32 * R + 512 * P) ≤
      S * (1024 * S + 128 * n.routes + 8192 * n.ports + 32 * (mtu + n.length) + 8192) :=
    Nat.mul_le_mul_left S (by omega)
  have htot := stepsOf_ge_slots_linear S mtu n
  have hexpand :
      (S + 1) * (1024 * S + 128 * n.routes + 8192 * n.ports + 32 * (mtu + n.length) + 8192) =
        S * (1024 * S + 128 * n.routes + 8192 * n.ports + 32 * (mtu + n.length) + 8192) +
          (1024 * S + 128 * n.routes + 8192 * n.ports + 32 * (mtu + n.length) + 8192) := by
    rw [Nat.add_mul, Nat.one_mul]
  omega

/-- `Port::new` followed by `Router::set_port` fits in `stepsOf` whenever
`Port::new` takes at most 4096 steps. -/
theorem set_port_steps_le {P R S mtu KportNew : Nat} {n : Sizes}
    (hP : P ≤ n.ports) (hR : R ≤ n.routes) (hK : KportNew ≤ 4096) :
    KportNew + (3 + Counted.router.fits.cost +
      (1 + Counted.queue.Queue.impl.first.cost + S * Counted.emptyStepCost +
        (1 + Counted.queue.Queue.len.cost)) +
      dropChangedBound P R S) ≤ stepsOf S mtu n := by
  have hdc := dropChangedBound_le P R S
  have hemp : S * Counted.emptyStepCost ≤ S * 128 :=
    Nat.mul_le_mul_left S emptyStepCost_le
  have hfix : 3 + Counted.router.fits.cost +
      (1 + Counted.queue.Queue.impl.first.cost + (1 + Counted.queue.Queue.len.cost)) ≤ 64 := by
    cost_norm; omega
  have hsum : S * 128 + S * (4224 + 32 * R + 512 * P) ≤
      S * (1024 * S + 128 * n.routes + 8192 * n.ports + 32 * (mtu + n.length) + 8192) := by
    rw [← Nat.mul_add]
    exact Nat.mul_le_mul_left S (by omega)
  have htot := stepsOf_ge_slots_linear S mtu n
  have hexpand :
      (S + 1) * (1024 * S + 128 * n.routes + 8192 * n.ports + 32 * (mtu + n.length) + 8192) =
        S * (1024 * S + 128 * n.routes + 8192 * n.ports + 32 * (mtu + n.length) + 8192) +
          (1024 * S + 128 * n.routes + 8192 * n.ports + 32 * (mtu + n.length) + 8192) := by
    rw [Nat.add_mul, Nat.one_mul]
  omega

/-- `Router::set_ip_addrs` fits in `stepsOf` whenever `Used::set_ip_addrs`
takes at most 4096 steps. -/
theorem set_ip_addrs_steps_le {P R S mtu Kset : Nat} {n : Sizes}
    (hP : P ≤ n.ports) (hR : R ≤ n.routes) (hK : Kset ≤ 4096) :
    1 + Counted.table.Table.now_ms.cost + Counted.table.Table.port_mut.cost + Kset +
      dropChangedBound P R S ≤ stepsOf S mtu n := by
  have hdc := dropChangedBound_le P R S
  have hfix : 1 + Counted.table.Table.now_ms.cost + Counted.table.Table.port_mut.cost ≤ 64 := by
    cost_norm; omega
  have hslots : S * (4224 + 32 * R + 512 * P) ≤
      S * (1024 * S + 128 * n.routes + 8192 * n.ports + 32 * (mtu + n.length) + 8192) :=
    Nat.mul_le_mul_left S (by omega)
  have htot := stepsOf_ge_slots_linear S mtu n
  have hexpand :
      (S + 1) * (1024 * S + 128 * n.routes + 8192 * n.ports + 32 * (mtu + n.length) + 8192) =
        S * (1024 * S + 128 * n.routes + 8192 * n.ports + 32 * (mtu + n.length) + 8192) +
          (1024 * S + 128 * n.routes + 8192 * n.ports + 32 * (mtu + n.length) + 8192) := by
    rw [Nat.add_mul, Nat.one_mul]
  omega

/-- `Device::send` fits in `stepsOf` whenever `header::read` and `Router::pass`
together stay within the single-packet inner budget minus the 64-step wrapper
overhead. -/
theorem send_steps_le {S mtu Kread Kpass : Nat} {n : Sizes}
    (hsum : Kread + Kpass + 64 ≤ innerBudget S mtu n) :
    1 + Counted.queue.Queue.at_hand_mut.cost + Counted.memory.Slot.impl.octets.cost + Kread +
      Counted.memory.Slot.room.cost + Kpass ≤ stepsOf S mtu n := by
  have hfix : 1 + Counted.queue.Queue.at_hand_mut.cost +
      Counted.memory.Slot.impl.octets.cost + Counted.memory.Slot.room.cost ≤ 64 := by
    cost_norm; omega
  exact Nat.le_trans (by omega) (stepsOf_ge_inner S mtu n)

/-- `Router::poll` fits in `stepsOf` whenever the three per-port loops
(`run_timers`, `take_all`, `serve`) together stay within
`(S + 1) * (innerBudget S mtu n - 512)`. -/
theorem poll_steps_le {P R S mtu Ktimers KtakeAll Kserve : Nat} {n : Sizes}
    (hP : P ≤ n.ports) (hR : R ≤ n.routes)
    (hport : 3 + Ktimers + KtakeAll + Kserve + (S + 1) * 512 ≤
      (S + 1) * innerBudget S mtu n) :
    2 + Counted.router.Router.free_read.cost + advanceBound P R S +
      P * (1 + Ktimers) + P * (1 + KtakeAll) + P * (1 + Kserve) ≤ stepsOf S mtu n := by
  have hadv := advanceBound_le P R S
  have hfix : 2 + Counted.router.Router.free_read.cost ≤ 32 := by cost_norm; omega
  have hself : 160 + 16 * R + S * (4224 + 32 * R) ≤ (S + 1) * innerBudget S mtu n := by
    have hmulR : 128 * (n.routes + mtu + n.length) = 128 * n.routes + 128 * mtu + 128 * n.length := by
      rw [Nat.mul_add, Nat.mul_add]
    have h1 : 160 + 16 * R ≤ innerBudget S mtu n := by unfold innerBudget; omega
    have h2 : S * (4224 + 32 * R) ≤ S * innerBudget S mtu n :=
      Nat.mul_le_mul_left S (by unfold innerBudget; omega)
    have h3 : (S + 1) * innerBudget S mtu n =
        S * innerBudget S mtu n + innerBudget S mtu n := by
      rw [Nat.add_mul, Nat.one_mul]
    omega
  have hper : S * (512 * P) + P * (1 + Ktimers) + P * (1 + KtakeAll) + P * (1 + Kserve) ≤
      P * ((S + 1) * innerBudget S mtu n) := by
    have h1 : S * (512 * P) = P * (S * 512) := by
      rw [Nat.mul_comm 512 P, ← Nat.mul_assoc, Nat.mul_comm S P, Nat.mul_assoc]
    have h2 : P * (S * 512) + P * (1 + Ktimers) + P * (1 + KtakeAll) + P * (1 + Kserve) =
        P * (S * 512 + (1 + Ktimers) + (1 + KtakeAll) + (1 + Kserve)) := by
      rw [← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add]
    have h3 : S * 512 + (1 + Ktimers) + (1 + KtakeAll) + (1 + Kserve) ≤
        3 + Ktimers + KtakeAll + Kserve + (S + 1) * 512 := by
      have : (S + 1) * 512 = S * 512 + 512 := by rw [Nat.add_mul, Nat.one_mul]
      omega
    rw [h1, h2]
    exact Nat.mul_le_mul_left P (Nat.le_trans h3 hport)
  have hsplit : S * (4224 + 32 * R + 512 * P) = S * (4224 + 32 * R) + S * (512 * P) := by
    rw [Nat.mul_add]
  have hports : (P + 1) * ((S + 1) * innerBudget S mtu n) ≤ stepsOf S mtu n := by
    rw [stepsOf_eq, Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.succ_le_succ hP)
  have hexp : (P + 1) * ((S + 1) * innerBudget S mtu n) =
      P * ((S + 1) * innerBudget S mtu n) + (S + 1) * innerBudget S mtu n := by
    rw [Nat.add_mul, Nat.one_mul]
  omega

/-! ## Parameterized budget (`pCoeff`, `oCoeff`, `cConst`)

Parameterizes `innerBudget` and `stepsOf` over the port coefficient `pCoeff`,
octet coefficient `oCoeff`, and constant term `cConst` while keeping
`1024 * slots` and `128 * n.routes` fixed. At `(4096, 128, 131072)` this equals
`RouterAccept.stepsOf`, and every bound above lifts monotonically to any
`(pCoeff, oCoeff, cConst)` with `4096 ≤ pCoeff`, `128 ≤ oCoeff`, and
`131072 ≤ cConst`. -/

/-- Parameterized inner factor matching `innerBudget` with configurable port
coefficient `pCoeff`, octet coefficient `oCoeff`, and constant `cConst`. -/
def innerBudgetOf (pCoeff oCoeff cConst slots mtu : Nat) (n : Sizes) : Nat :=
  1024 * slots + pCoeff * n.ports + 128 * n.routes + oCoeff * (mtu + n.length) + cConst

/-- Parameterized total step budget matching `RouterAccept.stepsOf`. -/
def stepsOfWith (pCoeff oCoeff cConst slots mtu : Nat) (n : Sizes) : Nat :=
  (n.ports + 1) * (slots + 1) * innerBudgetOf pCoeff oCoeff cConst slots mtu n

/-- Parameterized route-building step budget matching `RouterAccept.routeStepsOf`. -/
def routeStepsOfWith (pCoeff oCoeff cConst slots mtu : Nat) (n : Sizes) : Nat :=
  stepsOfWith pCoeff oCoeff cConst slots mtu n +
    n.routes * (Nat.log 2 n.routes + 1) * (Nat.log 2 n.routes + 18)

theorem innerBudgetOf_default (slots mtu : Nat) (n : Sizes) :
    innerBudgetOf 4096 128 131072 slots mtu n = innerBudget slots mtu n := by
  unfold innerBudgetOf innerBudget
  rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]
  omega

theorem stepsOfWith_default (slots mtu : Nat) (n : Sizes) :
    stepsOfWith 4096 128 131072 slots mtu n = stepsOf slots mtu n := by
  unfold stepsOfWith
  rw [innerBudgetOf_default, stepsOf_eq]

theorem routeStepsOfWith_default (slots mtu : Nat) (n : Sizes) :
    routeStepsOfWith 4096 128 131072 slots mtu n = routeStepsOf slots mtu n := by
  unfold routeStepsOfWith routeStepsOf
  rw [stepsOfWith_default]

theorem innerBudgetOf_mono {p1 p2 o1 o2 c1 c2 slots mtu : Nat} {n : Sizes}
    (hp : p1 ≤ p2) (ho : o1 ≤ o2) (hc : c1 ≤ c2) :
    innerBudgetOf p1 o1 c1 slots mtu n ≤ innerBudgetOf p2 o2 c2 slots mtu n := by
  unfold innerBudgetOf
  have hmulP : p1 * n.ports ≤ p2 * n.ports := Nat.mul_le_mul_right n.ports hp
  have hmulO : o1 * (mtu + n.length) ≤ o2 * (mtu + n.length) :=
    Nat.mul_le_mul_right (mtu + n.length) ho
  omega

theorem stepsOfWith_mono {p1 p2 o1 o2 c1 c2 slots mtu : Nat} {n : Sizes}
    (hp : p1 ≤ p2) (ho : o1 ≤ o2) (hc : c1 ≤ c2) :
    stepsOfWith p1 o1 c1 slots mtu n ≤ stepsOfWith p2 o2 c2 slots mtu n :=
  Nat.mul_le_mul_left _ (innerBudgetOf_mono hp ho hc)

theorem stepsOf_le_stepsOfWith {pCoeff oCoeff cConst slots mtu : Nat} {n : Sizes}
    (hp : 4096 ≤ pCoeff) (ho : 128 ≤ oCoeff) (hc : 131072 ≤ cConst) :
    stepsOf slots mtu n ≤ stepsOfWith pCoeff oCoeff cConst slots mtu n := by
  rw [← stepsOfWith_default]
  exact stepsOfWith_mono hp ho hc

theorem routeStepsOf_le_routeStepsOfWith {pCoeff oCoeff cConst slots mtu : Nat} {n : Sizes}
    (hp : 4096 ≤ pCoeff) (ho : 128 ≤ oCoeff) (hc : 131072 ≤ cConst) :
    routeStepsOf slots mtu n ≤ routeStepsOfWith pCoeff oCoeff cConst slots mtu n :=
  Nat.add_le_add_right (stepsOf_le_stepsOfWith hp ho hc) _

theorem stepsOfWith_ge_inner (pCoeff oCoeff cConst slots mtu : Nat) (n : Sizes) :
    innerBudgetOf pCoeff oCoeff cConst slots mtu n ≤ stepsOfWith pCoeff oCoeff cConst slots mtu n := by
  unfold stepsOfWith
  have h1 : 1 ≤ (n.ports + 1) * (slots + 1) := by
    have hp : 1 ≤ n.ports + 1 := Nat.succ_le_succ (Nat.zero_le _)
    have hs : 1 ≤ slots + 1 := Nat.succ_le_succ (Nat.zero_le _)
    exact Nat.mul_le_mul hp hs
  calc innerBudgetOf pCoeff oCoeff cConst slots mtu n
      = 1 * innerBudgetOf pCoeff oCoeff cConst slots mtu n := (Nat.one_mul _).symm
    _ ≤ (n.ports + 1) * (slots + 1) * innerBudgetOf pCoeff oCoeff cConst slots mtu n :=
        Nat.mul_le_mul_right _ h1

/-- `Device::send` fits in `stepsOfWith pCoeff oCoeff cConst` whenever `header::read`
and `Router::pass` fit in `innerBudgetOf pCoeff oCoeff cConst` minus 64. -/
theorem send_steps_le_with {pCoeff oCoeff cConst S mtu Kread Kpass : Nat} {n : Sizes}
    (hsum : Kread + Kpass + 64 ≤ innerBudgetOf pCoeff oCoeff cConst S mtu n) :
    1 + Counted.queue.Queue.at_hand_mut.cost + Counted.memory.Slot.impl.octets.cost + Kread +
      Counted.memory.Slot.room.cost + Kpass ≤ stepsOfWith pCoeff oCoeff cConst S mtu n := by
  have hfix : 1 + Counted.queue.Queue.at_hand_mut.cost +
      Counted.memory.Slot.impl.octets.cost + Counted.memory.Slot.room.cost ≤ 64 := by
    cost_norm; omega
  exact Nat.le_trans (by omega) (stepsOfWith_ge_inner pCoeff oCoeff cConst S mtu n)

/-- `Router::poll` fits in `stepsOfWith pCoeff oCoeff cConst` whenever `4096 ≤ pCoeff`,
`128 ≤ oCoeff`, `131072 ≤ cConst`, and the three per-port loops stay within
`(S + 1) * (innerBudgetOf pCoeff oCoeff cConst S mtu n - 512)`. -/
theorem poll_steps_le_with {pCoeff oCoeff cConst P R S mtu Ktimers KtakeAll Kserve : Nat} {n : Sizes}
    (hp : 4096 ≤ pCoeff) (ho : 128 ≤ oCoeff) (hc : 131072 ≤ cConst)
    (hP : P ≤ n.ports) (hR : R ≤ n.routes)
    (hport : 3 + Ktimers + KtakeAll + Kserve + (S + 1) * 512 ≤
      (S + 1) * innerBudgetOf pCoeff oCoeff cConst S mtu n) :
    2 + Counted.router.Router.free_read.cost + advanceBound P R S +
      P * (1 + Ktimers) + P * (1 + KtakeAll) + P * (1 + Kserve) ≤
      stepsOfWith pCoeff oCoeff cConst S mtu n := by
  have hadv := advanceBound_le P R S
  have hfix : 2 + Counted.router.Router.free_read.cost ≤ 32 := by cost_norm; omega
  have hinner_ge : innerBudget S mtu n ≤ innerBudgetOf pCoeff oCoeff cConst S mtu n := by
    rw [← innerBudgetOf_default]; exact innerBudgetOf_mono hp ho hc
  have hself : 160 + 16 * R + S * (4224 + 32 * R) ≤
      (S + 1) * innerBudgetOf pCoeff oCoeff cConst S mtu n := by
    have hmulR : 128 * (n.routes + mtu + n.length) = 128 * n.routes + 128 * mtu + 128 * n.length := by
      rw [Nat.mul_add, Nat.mul_add]
    have h1 : 160 + 16 * R ≤ innerBudgetOf pCoeff oCoeff cConst S mtu n := by
      have : 160 + 16 * R ≤ innerBudget S mtu n := by unfold innerBudget; omega
      omega
    have h2 : S * (4224 + 32 * R) ≤ S * innerBudgetOf pCoeff oCoeff cConst S mtu n :=
      Nat.mul_le_mul_left S (by
        have : 4224 + 32 * R ≤ innerBudget S mtu n := by unfold innerBudget; omega
        omega)
    have h3 : (S + 1) * innerBudgetOf pCoeff oCoeff cConst S mtu n =
        S * innerBudgetOf pCoeff oCoeff cConst S mtu n + innerBudgetOf pCoeff oCoeff cConst S mtu n := by
      rw [Nat.add_mul, Nat.one_mul]
    omega
  have hper : S * (512 * P) + P * (1 + Ktimers) + P * (1 + KtakeAll) + P * (1 + Kserve) ≤
      P * ((S + 1) * innerBudgetOf pCoeff oCoeff cConst S mtu n) := by
    have h1 : S * (512 * P) = P * (S * 512) := by
      rw [Nat.mul_comm 512 P, ← Nat.mul_assoc, Nat.mul_comm S P, Nat.mul_assoc]
    have h2 : P * (S * 512) + P * (1 + Ktimers) + P * (1 + KtakeAll) + P * (1 + Kserve) =
        P * (S * 512 + (1 + Ktimers) + (1 + KtakeAll) + (1 + Kserve)) := by
      rw [← Nat.mul_add, ← Nat.mul_add, ← Nat.mul_add]
    have h3 : S * 512 + (1 + Ktimers) + (1 + KtakeAll) + (1 + Kserve) ≤
        3 + Ktimers + KtakeAll + Kserve + (S + 1) * 512 := by
      have : (S + 1) * 512 = S * 512 + 512 := by rw [Nat.add_mul, Nat.one_mul]
      omega
    rw [h1, h2]
    exact Nat.mul_le_mul_left P (Nat.le_trans h3 hport)
  have hsplit : S * (4224 + 32 * R + 512 * P) = S * (4224 + 32 * R) + S * (512 * P) := by
    rw [Nat.mul_add]
  have hports : (P + 1) * ((S + 1) * innerBudgetOf pCoeff oCoeff cConst S mtu n) ≤
      stepsOfWith pCoeff oCoeff cConst S mtu n := by
    unfold stepsOfWith
    rw [Nat.mul_assoc]
    exact Nat.mul_le_mul_right _ (Nat.succ_le_succ hP)
  have hexp : (P + 1) * ((S + 1) * innerBudgetOf pCoeff oCoeff cConst S mtu n) =
      P * ((S + 1) * innerBudgetOf pCoeff oCoeff cConst S mtu n) +
        (S + 1) * innerBudgetOf pCoeff oCoeff cConst S mtu n := by
    rw [Nat.add_mul, Nat.one_mul]
  omega

end RouterProofs.Top
