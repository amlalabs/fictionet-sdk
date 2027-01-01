import RouterProofs.Top.BridgeSimple
import RouterProofs.Work.Queue
import RouterProofs.Work.Routes

/-! # Top-level step-bound bridge for non-poll, non-send public router calls

Discharges all ten non-poll, non-send arms of `RemainingStepBounds` at
`stepsOfWith pCoeff oCoeff cConst` (`Port::new`, `Router::new`, `set_port`,
`set_ip_addrs`, `set_routes`, `set_rule`, `receive`, `transmit`, `addresses`,
and `poll_at`), leaving only `poll` and `send`. -/

open Aeneas Aeneas.Std Result Counted fictionet_router fictionet_router.interface RouterAccept

open RouterProofs.Effect.Interface (PlacesLinkInv)

set_option autoImplicit false

namespace RouterProofs.Top

/-! ## 1. Parameterized budget lemmas against `stepsOfWith` -/

private theorem stepsOfWith_ge_ports_inner (pCoeff oCoeff cConst S mtu : Nat) (n : Sizes) :
    (n.ports + 1) * innerBudgetOf pCoeff oCoeff cConst S mtu n ≤
      stepsOfWith pCoeff oCoeff cConst S mtu n := by
  unfold stepsOfWith
  exact Nat.mul_le_mul_right _ (by
    calc n.ports + 1 = (n.ports + 1) * 1 := (Nat.mul_one _).symm
      _ ≤ (n.ports + 1) * (S + 1) := Nat.mul_le_mul_left _ (Nat.succ_le_succ (Nat.zero_le _)))

private theorem stepsOfWith_ge_slots_plus_const {pCoeff oCoeff cConst S mtu : Nat} {n : Sizes}
    (hp : 4096 ≤ pCoeff) (ho : 128 ≤ oCoeff) (hc : 131072 ≤ cConst) :
    S * (1024 * S + 128 * n.routes + 8192 * n.ports + 32 * (mtu + n.length) + 8192) + cConst ≤
      stepsOfWith pCoeff oCoeff cConst S mtu n := by
  unfold stepsOfWith
  have h1 : 1024 * S + 128 * n.routes + 8192 * n.ports + 32 * (mtu + n.length) + 8192 ≤
      (n.ports + 1) * innerBudgetOf pCoeff oCoeff cConst S mtu n := by
    have h2 : (n.ports + 1) * innerBudgetOf pCoeff oCoeff cConst S mtu n =
        n.ports * innerBudgetOf pCoeff oCoeff cConst S mtu n +
          innerBudgetOf pCoeff oCoeff cConst S mtu n := by
      rw [Nat.add_mul, Nat.one_mul]
    have h3 : n.ports * 8192 ≤ n.ports * innerBudgetOf pCoeff oCoeff cConst S mtu n :=
      Nat.mul_le_mul_left _ (by unfold innerBudgetOf; omega)
    have h4 : 8192 * n.ports = n.ports * 8192 := Nat.mul_comm _ _
    have h5 : 4096 * n.ports ≤ pCoeff * n.ports := Nat.mul_le_mul_right _ hp
    have h5o : 32 * (mtu + n.length) ≤ oCoeff * (mtu + n.length) :=
      Nat.mul_le_mul_right _ (by omega)
    unfold innerBudgetOf at h2 h3 ⊢; omega
  have h6 : cConst ≤ (n.ports + 1) * innerBudgetOf pCoeff oCoeff cConst S mtu n := by
    have : innerBudgetOf pCoeff oCoeff cConst S mtu n ≤
        (n.ports + 1) * innerBudgetOf pCoeff oCoeff cConst S mtu n := by
      calc innerBudgetOf pCoeff oCoeff cConst S mtu n = 1 * _ := (Nat.one_mul _).symm
        _ ≤ _ := Nat.mul_le_mul_right _ (Nat.succ_le_succ (Nat.zero_le _))
    unfold innerBudgetOf at this ⊢; omega
  have hassoc : (n.ports + 1) * (S + 1) * innerBudgetOf pCoeff oCoeff cConst S mtu n =
      (S + 1) * ((n.ports + 1) * innerBudgetOf pCoeff oCoeff cConst S mtu n) := by
    rw [Nat.mul_comm (n.ports + 1) (S + 1), Nat.mul_assoc]
  rw [hassoc, Nat.add_mul, Nat.one_mul]
  exact Nat.add_le_add (Nat.mul_le_mul_left S h1) h6

private theorem made_steps_le_with {pCoeff oCoeff cConst P R S mtu KportNew : Nat} {n : Sizes}
    (hp : 4096 ≤ pCoeff) (hc : 131072 ≤ cConst) (hK : KportNew ≤ cConst)
    (hP : P ≤ n.ports) (hR : R ≤ n.routes) :
    P * KportNew + (1 + (1 + routerNewBound P R S)) ≤ routeStepsOfWith pCoeff oCoeff cConst S mtu n := by
  have hpk : P * KportNew ≤ n.ports * innerBudgetOf pCoeff oCoeff cConst S mtu n :=
    Nat.mul_le_mul hP (by unfold innerBudgetOf; omega)
  have hsound : R * Work.areSoundRoundCost Work.Kinds.isUnicastCost ≤ n.routes * 64 :=
    Nat.mul_le_mul hR areSoundRoundCost_le
  have hfit : P * Counted.allFitStepCost ≤ n.ports * 16 := Nat.mul_le_mul hP allFitStepCost_le
  have hexp : R * Work.findExpiryRoundCost ≤ n.routes * 16 := Nat.mul_le_mul hR findExpiryRoundCost_le
  have hprep := sortCost_le hR
  have hfix : 4 + 1 + 1 + fictionet_stack.Counted.time.Instant.from_micros.cost +
      fictionet_layer_ip.Counted.icmp.Limit.new.cost + 2 + 2 ≤ 64 := by cost_norm; omega
  have hp128 : 4096 * n.ports ≤ pCoeff * n.ports := Nat.mul_le_mul_right _ hp
  have hpi := stepsOfWith_ge_ports_inner pCoeff oCoeff cConst S mtu n
  rw [Nat.add_mul, Nat.one_mul] at hpi
  have hrn : 1 + (1 + routerNewBound P R S) ≤ innerBudgetOf pCoeff oCoeff cConst S mtu n +
      n.routes * (Nat.log 2 n.routes + 1) * (Nat.log 2 n.routes + 18) := by
    unfold routerNewBound innerBudgetOf; omega
  unfold routeStepsOfWith
  omega

private theorem set_port_steps_le_with {pCoeff oCoeff cConst P R S mtu KportNew : Nat} {n : Sizes}
    (hp : 4096 ≤ pCoeff) (ho : 128 ≤ oCoeff) (hc : 131072 ≤ cConst) (hK : KportNew + 128 ≤ cConst)
    (hP : P ≤ n.ports) (hR : R ≤ n.routes) :
    KportNew + (3 + Counted.router.fits.cost +
      (1 + Counted.queue.Queue.impl.first.cost + S * Counted.emptyStepCost +
        (1 + Counted.queue.Queue.len.cost)) + dropChangedBound P R S) ≤
      stepsOfWith pCoeff oCoeff cConst S mtu n := by
  have hdc := dropChangedBound_le P R S
  have hemp : S * Counted.emptyStepCost ≤ S * 128 := Nat.mul_le_mul_left S emptyStepCost_le
  have hfix : 3 + Counted.router.fits.cost +
      (1 + Counted.queue.Queue.impl.first.cost + (1 + Counted.queue.Queue.len.cost)) ≤ 64 := by
    cost_norm; omega
  have hsum : S * 128 + S * (4224 + 32 * R + 512 * P) ≤
      S * (1024 * S + 128 * n.routes + 8192 * n.ports + 32 * (mtu + n.length) + 8192) := by
    rw [← Nat.mul_add]; exact Nat.mul_le_mul_left S (by omega)
  have htot := stepsOfWith_ge_slots_plus_const (S := S) (mtu := mtu) (n := n) hp ho hc
  omega

private theorem set_ip_addrs_steps_le_with {pCoeff oCoeff cConst P R S mtu Kset : Nat} {n : Sizes}
    (hp : 4096 ≤ pCoeff) (ho : 128 ≤ oCoeff) (hc : 131072 ≤ cConst) (hK : Kset + 128 ≤ cConst)
    (hP : P ≤ n.ports) (hR : R ≤ n.routes) :
    1 + Counted.table.Table.now_ms.cost + Counted.table.Table.port_mut.cost + Kset +
      dropChangedBound P R S ≤ stepsOfWith pCoeff oCoeff cConst S mtu n := by
  have hdc := dropChangedBound_le P R S
  have hfix : 1 + Counted.table.Table.now_ms.cost + Counted.table.Table.port_mut.cost ≤ 64 := by
    cost_norm; omega
  have hslots : S * (4224 + 32 * R + 512 * P) ≤
      S * (1024 * S + 128 * n.routes + 8192 * n.ports + 32 * (mtu + n.length) + 8192) :=
    Nat.mul_le_mul_left S (by omega)
  have htot := stepsOfWith_ge_slots_plus_const (S := S) (mtu := mtu) (n := n) hp ho hc
  omega

/-! ## 2. `QStateInv`-guarded work bounds for queue loops and `advance` -/

section BoundsBridge

variable {D R Ports Routes Slots : Type} {MTU : Usize}
  (driver : fictionet_stack.device.Device D)
  (portRoom : room.Room Ports (Port (Recorded D)))
  (routeRoom : room.Room Routes RouteBy)
  (slotRoom : room.Room Slots (memory.Slot MTU))
  (portsIn : Ports → List (Port (Recorded D)))
  (routesIn : Routes → List RouteBy)
  (slotsIn : Slots → List (memory.Slot MTU))
  (slots : Slots)
  (rule : rules.Rule R)

private theorem queue_len_val_of_run (hSlots : Keeps slotRoom slotsIn)
    {q : queue.Queue Slots} {i : Usize} {c : Nat}
    (hrun : (Counted.queue.Queue.len slotRoom q).run = ok (i, c)) :
    i.val = (slotsIn q.slots).length := by
  have hnat := (Counted.queue.Queue.len.erase slotRoom q i).mpr ⟨c, hrun⟩
  obtain ⟨m, hm, hmv⟩ := Queue.len_spec hSlots q
  obtain rfl : i = m := Library.ok_inj (hnat.symm.trans hm)
  exact hmv

private theorem set_rule_loop_work_qinv
    (hPorts : Keeps portRoom portsIn) (hSlots : Keeps slotRoom slotsIn)
    {numPorts numRoutes : Nat} (next : Option queue.Place)
    (self : router.Router Ports Routes Slots R) (steps : Usize)
    (hs : QStateInv portsIn routesIn slotsIn numPorts numRoutes (slotsIn slots).length self)
    (hnext : ∀ p, next = some p → ValidPlace slotsIn self p) :
    Bounded (Counted.router.Router.set_rule_loop portRoom routeRoom slotRoom rule (recording driver)
        next self steps)
      (((slotsIn slots).length - steps.val) * Counted.setRuleStepCost +
        (1 + Counted.queue.Queue.len.cost)) := by
  obtain ⟨_, _, _, _, hlen0⟩ := Room.all_spec hSlots slots
  have hqc := queueStepContract driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
    (numPorts := numPorts) (numRoutes := numRoutes) hPorts hSlots hlen0
  generalize hk : (slotsIn slots).length - steps.val = k
  induction k using Nat.strong_induction_on generalizing next self steps with
  | _ k ih =>
    subst hk; rw [Counted.router.Router.set_rule_loop.eq_def]
    cases next with
    | none => dsimp only; exact Bounded.pure_le _ _
    | some place =>
      dsimp only
      refine Bounded.bind_tick_sub ?_ (by omega)
      refine Bounded.bind_sub (Counted.queue.Queue.len.bounded slotRoom self.queue)
        (fun i c hrun => ?_) (by omega)
      have hi : i.val = (slotsIn slots).length :=
        (queue_len_val_of_run slotRoom slotsIn hSlots hrun).trans hs.slots_len
      bound_ite
      · rename_i hlt
        obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next steps i (by scalar_tac)
        have hstep : (slotsIn slots).length - steps.val = ((slotsIn slots).length - nxt.val) + 1 := by scalar_tac
        refine Bounded.bind_sub (Counted.router.Router.drop_for.bounded portRoom routeRoom slotRoom rule
          (recording driver) self place table.End.Changed) (fun p c' hdrun => ?_) (by
            rw [hstep, Nat.add_mul, Nat.one_mul]; unfold Counted.setRuleStepCost; omega)
        obtain ⟨next1, self1⟩ := p
        have hnat := (Counted.router.Router.drop_for.erase portRoom routeRoom slotRoom rule
          (recording driver) self place table.End.Changed (next1, self1)).mpr ⟨c', hdrun⟩
        obtain ⟨_, _, hok0, hs0, hvp0⟩ := hqc.drop_for self place table.End.Changed hs (hnext place rfl)
        obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (hnat.symm.trans hok0)
        refine Bounded.lift_known hnxt ?_
        exact (ih _ (by omega) next1 self1 nxt hs0 hvp0 rfl).mono (by
          rw [hstep, Nat.add_mul, Nat.one_mul]; unfold Counted.setRuleStepCost; omega)
      · exact Bounded.pure_le _ _

private theorem empty_loop_work_qinv
    (hPorts : Keeps portRoom portsIn) (hSlots : Keeps slotRoom slotsIn)
    {numPorts numRoutes : Nat} (next : Option queue.Place)
    (self : router.Router Ports Routes Slots R) (port steps : Usize)
    (hs : QStateInv portsIn routesIn slotsIn numPorts numRoutes (slotsIn slots).length self)
    (hnext : ∀ p, next = some p → ValidPlace slotsIn self p) :
    Bounded (Counted.router.Router.empty_loop portRoom routeRoom slotRoom rule (recording driver)
        next self port steps)
      (((slotsIn slots).length - steps.val) * Counted.emptyStepCost +
        (1 + Counted.queue.Queue.len.cost)) := by
  obtain ⟨_, _, _, _, hlen0⟩ := Room.all_spec hSlots slots
  have hqc := queueStepContract driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
    (numPorts := numPorts) (numRoutes := numRoutes) hPorts hSlots hlen0
  generalize hk : (slotsIn slots).length - steps.val = k
  induction k using Nat.strong_induction_on generalizing next self steps with
  | _ k ih =>
    subst hk; rw [Counted.router.Router.empty_loop.eq_def]
    cases next with
    | none => dsimp only; exact Bounded.pure_le _ _
    | some place =>
      dsimp only
      refine Bounded.bind_tick_sub ?_ (by omega)
      refine Bounded.bind_sub (Counted.queue.Queue.len.bounded slotRoom self.queue)
        (fun i c hrun => ?_) (by omega)
      have hi : i.val = (slotsIn slots).length :=
        (queue_len_val_of_run slotRoom slotsIn hSlots hrun).trans hs.slots_len
      bound_ite
      · rename_i hlt
        obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next steps i (by scalar_tac)
        have hstep : (slotsIn slots).length - steps.val = ((slotsIn slots).length - nxt.val) + 1 := by scalar_tac
        have hvp : ValidPlace slotsIn self place := hnext place rfl
        refine Bounded.bind_sub (Counted.queue.Queue.slot.bounded slotRoom self.queue place.at)
          (fun sl _ _ => ?_) (by rw [hstep, Nat.add_mul, Nat.one_mul]; unfold Counted.emptyStepCost; omega)
        refine Bounded.bind_sub (Counted.router.leaves_by.bounded sl.held.hop port)
          (fun b _ _ => ?_) (by rw [hstep, Nat.add_mul, Nat.one_mul]; unfold Counted.emptyStepCost; omega)
        have hstep_drop : ∀ s1 next1 c',
            (Counted.router.Router.drop_for portRoom routeRoom slotRoom rule (recording driver)
              self place table.End.Changed).run = ok ((next1, s1), c') →
            QStateInv portsIn routesIn slotsIn numPorts numRoutes (slotsIn slots).length s1 ∧
              ∀ p, next1 = some p → ValidPlace slotsIn s1 p := fun s1 next1 c' hr => by
          have hnat := (Counted.router.Router.drop_for.erase portRoom routeRoom slotRoom rule
            (recording driver) self place table.End.Changed (next1, s1)).mpr ⟨c', hr⟩
          obtain ⟨_, _, hok0, hs0, hvp0⟩ := hqc.drop_for self place table.End.Changed hs hvp
          obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (hnat.symm.trans hok0)
          exact ⟨hs0, hvp0⟩
        cases b with
        | true =>
          simp only [↓reduceIte]; rw [Counted.c_bind_assoc]
          refine Bounded.bind_sub (Counted.router.Router.drop_for.bounded portRoom routeRoom slotRoom rule
            (recording driver) self place table.End.Changed) (fun pair c' hr => ?_) (by
              rw [hstep, Nat.add_mul, Nat.one_mul]; unfold Counted.emptyStepCost; omega)
          obtain ⟨next1, self1⟩ := pair; dsimp only
          rw [Counted.c_pure_bind_value]; dsimp only
          obtain ⟨hs1, hvp1⟩ := hstep_drop self1 next1 c' hr
          refine Bounded.lift_known hnxt ?_
          exact (ih _ (by omega) next1 self1 nxt hs1 hvp1 rfl).mono (by
            rw [hstep, Nat.add_mul, Nat.one_mul]; unfold Counted.emptyStepCost; omega)
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]; rw [Counted.c_bind_assoc]
          refine Bounded.bind_sub (Counted.router.is_same.bounded sl.origin (rules.Origin.Port port))
            (fun b1 _ _ => ?_) (by rw [hstep, Nat.add_mul, Nat.one_mul]; unfold Counted.emptyStepCost; omega)
          cases b1 with
          | true =>
            simp only [↓reduceIte]; rw [Counted.c_bind_assoc]
            refine Bounded.bind_sub (Counted.router.Router.drop_for.bounded portRoom routeRoom slotRoom rule
              (recording driver) self place table.End.Changed) (fun pair c' hr => ?_) (by
                rw [hstep, Nat.add_mul, Nat.one_mul]; unfold Counted.emptyStepCost; omega)
            obtain ⟨next1, self1⟩ := pair; dsimp only
            rw [Counted.c_pure_bind_value]; dsimp only
            obtain ⟨hs1, hvp1⟩ := hstep_drop self1 next1 c' hr
            refine Bounded.lift_known hnxt ?_
            exact (ih _ (by omega) next1 self1 nxt hs1 hvp1 rfl).mono (by
              rw [hstep, Nat.add_mul, Nat.one_mul]; unfold Counted.emptyStepCost; omega)
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]; rw [Counted.c_bind_assoc]
            refine Bounded.bind_sub (Counted.queue.Queue.after.bounded slotRoom self.queue place)
              (fun next1 c' hr => ?_) (by rw [hstep, Nat.add_mul, Nat.one_mul]; unfold Counted.emptyStepCost; omega)
            rw [Counted.c_pure_bind_value]; dsimp only
            have hnat := (Counted.queue.Queue.after.erase slotRoom self.queue place next1).mpr ⟨c', hr⟩
            obtain ⟨_, hok0, hvp0⟩ := hqc.after self place hs hvp
            obtain rfl := Library.ok_inj (hnat.symm.trans hok0)
            refine Bounded.lift_known hnxt ?_
            exact (ih _ (by omega) next1 self nxt hs hvp0 rfl).mono (by
              rw [hstep, Nat.add_mul, Nat.one_mul]; unfold Counted.emptyStepCost; omega)
      · exact Bounded.pure_le _ _

private theorem empty_work_qinv
    (hPorts : Keeps portRoom portsIn) (hSlots : Keeps slotRoom slotsIn)
    {numPorts numRoutes : Nat} (self : router.Router Ports Routes Slots R) (port : Usize)
    (hs : QStateInv portsIn routesIn slotsIn numPorts numRoutes (slotsIn slots).length self) :
    Bounded (Counted.router.Router.empty portRoom routeRoom slotRoom rule (recording driver) self port)
      (1 + Counted.queue.Queue.impl.first.cost + (slotsIn slots).length * Counted.emptyStepCost +
        (1 + Counted.queue.Queue.len.cost)) := by
  obtain ⟨_, _, _, _, hlen0⟩ := Room.all_spec hSlots slots
  have hqc := queueStepContract driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
    (numPorts := numPorts) (numRoutes := numRoutes) hPorts hSlots hlen0
  unfold Counted.router.Router.empty
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub (Counted.queue.Queue.impl.first.bounded slotRoom self.queue) (fun next c hr => ?_) (by omega)
  have hnat := (Counted.queue.Queue.impl.first.erase slotRoom self.queue next).mpr ⟨c, hr⟩
  obtain ⟨_, hok0, hvp0⟩ := hqc.first self hs
  obtain rfl := Library.ok_inj (hnat.symm.trans hok0)
  exact (empty_loop_work_qinv driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
    hPorts hSlots next self port 0#usize hs hvp0).mono (by
      have h0 : (0#usize : Usize).val = 0 := rfl; rw [h0, Nat.sub_zero]; omega)

private theorem drop_changed_loop_work_qinv
    (hPorts : Keeps portRoom portsIn) (hSlots : Keeps slotRoom slotsIn)
    {numPorts numRoutes : Nat}
    (hWay : ∀ t orig is_made to_,
      (portsIn t.ports).length = numPorts → (routesIn t.routes).length = numRoutes →
      Bounded (Counted.table.Table.way portRoom routeRoom t orig is_made to_) (wayBound numPorts numRoutes))
    (next : Option queue.Place) (self : router.Router Ports Routes Slots R) (steps : Usize)
    (hs : QStateInv portsIn routesIn slotsIn numPorts numRoutes (slotsIn slots).length self)
    (hnext : ∀ p, next = some p → ValidPlace slotsIn self p) :
    Bounded (Counted.router.Router.drop_changed_loop portRoom routeRoom slotRoom rule (recording driver)
        next self steps)
      (((slotsIn slots).length - steps.val) *
          Counted.dropChangedStepCost (stillFindsBound numPorts numRoutes) +
        (1 + Counted.queue.Queue.len.cost)) := by
  obtain ⟨_, _, _, _, hlen0⟩ := Room.all_spec hSlots slots
  have hqc := queueStepContract driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
    (numPorts := numPorts) (numRoutes := numRoutes) hPorts hSlots hlen0
  generalize hk : (slotsIn slots).length - steps.val = k
  induction k using Nat.strong_induction_on generalizing next self steps with
  | _ k ih =>
    subst hk; rw [Counted.router.Router.drop_changed_loop.eq_def]
    cases next with
    | none => dsimp only; exact Bounded.pure_le _ _
    | some place =>
      dsimp only
      refine Bounded.bind_tick_sub ?_ (by omega)
      refine Bounded.bind_sub (Counted.queue.Queue.len.bounded slotRoom self.queue) (fun i c hrun => ?_) (by omega)
      have hi : i.val = (slotsIn slots).length :=
        (queue_len_val_of_run slotRoom slotsIn hSlots hrun).trans hs.slots_len
      bound_ite
      · rename_i hlt
        obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next steps i (by scalar_tac)
        have hstep : (slotsIn slots).length - steps.val = ((slotsIn slots).length - nxt.val) + 1 := by scalar_tac
        have hvp := hnext place rfl
        refine Bounded.bind_sub (Counted.queue.Queue.slot.bounded slotRoom self.queue place.at)
          (fun sl _ _ => ?_) (by rw [hstep, Nat.add_mul, Nat.one_mul]; unfold Counted.dropChangedStepCost; omega)
        have hsf : Bounded (Counted.table.Table.still_finds portRoom routeRoom self.table sl.origin sl.held)
            (stillFindsBound numPorts numRoutes) :=
          Work.table_still_finds_bounded portRoom routeRoom self.table sl.origin sl.held
            (hWay self.table sl.origin sl.held.is_made sl.held.stop hs.ports_len hs.routes_len)
        refine Bounded.bind_sub hsf (fun b _ _ => ?_) (by
          rw [hstep, Nat.add_mul, Nat.one_mul]; unfold Counted.dropChangedStepCost; omega)
        cases b with
        | true =>
          simp only [↓reduceIte]; rw [Counted.c_bind_assoc]
          refine Bounded.bind_sub (Counted.queue.Queue.after.bounded slotRoom self.queue place)
            (fun next1 c' hr => ?_) (by
              rw [hstep, Nat.add_mul, Nat.one_mul]; unfold Counted.dropChangedStepCost; omega)
          rw [Counted.c_pure_bind_value]; dsimp only
          have hnat := (Counted.queue.Queue.after.erase slotRoom self.queue place next1).mpr ⟨c', hr⟩
          obtain ⟨_, hok0, hvp0⟩ := hqc.after self place hs hvp
          obtain rfl := Library.ok_inj (hnat.symm.trans hok0)
          refine Bounded.lift_known hnxt ?_
          exact (ih _ (by omega) next1 self nxt hs hvp0 rfl).mono (by
            rw [hstep, Nat.add_mul, Nat.one_mul]; unfold Counted.dropChangedStepCost; omega)
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]; rw [Counted.c_bind_assoc]
          refine Bounded.bind_sub (Counted.router.Router.drop_for.bounded portRoom routeRoom slotRoom rule
            (recording driver) self place table.End.Changed) (fun pair c' hr => ?_) (by
              rw [hstep, Nat.add_mul, Nat.one_mul]; unfold Counted.dropChangedStepCost; omega)
          obtain ⟨next1, self1⟩ := pair; dsimp only
          rw [Counted.c_pure_bind_value]; dsimp only
          have hnat := (Counted.router.Router.drop_for.erase portRoom routeRoom slotRoom rule
            (recording driver) self place table.End.Changed (next1, self1)).mpr ⟨c', hr⟩
          obtain ⟨_, _, hok0, hs0, hvp0⟩ := hqc.drop_for self place table.End.Changed hs hvp
          obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (hnat.symm.trans hok0)
          refine Bounded.lift_known hnxt ?_
          exact (ih _ (by omega) next1 self1 nxt hs0 hvp0 rfl).mono (by
            rw [hstep, Nat.add_mul, Nat.one_mul]; unfold Counted.dropChangedStepCost; omega)
      · exact Bounded.pure_le _ _

private theorem drop_changed_work_qinv
    (hPorts : Keeps portRoom portsIn) (hSlots : Keeps slotRoom slotsIn)
    {numPorts numRoutes : Nat}
    (hWay : ∀ t orig is_made to_,
      (portsIn t.ports).length = numPorts → (routesIn t.routes).length = numRoutes →
      Bounded (Counted.table.Table.way portRoom routeRoom t orig is_made to_) (wayBound numPorts numRoutes))
    (self : router.Router Ports Routes Slots R)
    (hs : QStateInv portsIn routesIn slotsIn numPorts numRoutes (slotsIn slots).length self) :
    Bounded (Counted.router.Router.drop_changed portRoom routeRoom slotRoom rule (recording driver) self)
      (dropChangedBound numPorts numRoutes (slotsIn slots).length) := by
  obtain ⟨_, _, _, _, hlen0⟩ := Room.all_spec hSlots slots
  have hqc := queueStepContract driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
    (numPorts := numPorts) (numRoutes := numRoutes) hPorts hSlots hlen0
  unfold Counted.router.Router.drop_changed dropChangedBound
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub (Counted.queue.Queue.impl.first.bounded slotRoom self.queue) (fun next c hr => ?_) (by omega)
  have hnat := (Counted.queue.Queue.impl.first.erase slotRoom self.queue next).mpr ⟨c, hr⟩
  obtain ⟨_, hok0, hvp0⟩ := hqc.first self hs
  obtain rfl := Library.ok_inj (hnat.symm.trans hok0)
  exact (drop_changed_loop_work_qinv driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
    hPorts hSlots hWay next self 0#usize hs hvp0).mono (by
      have h0 : (0#usize : Usize).val = 0 := rfl; rw [h0, Nat.sub_zero]; omega)

theorem advance_work_qinv
    (hPorts : Keeps portRoom portsIn) (hRoutes : Keeps routeRoom routesIn) (hSlots : Keeps slotRoom slotsIn)
    {numPorts numRoutes : Nat}
    (hWay : ∀ t orig is_made to_,
      (portsIn t.ports).length = numPorts → (routesIn t.routes).length = numRoutes →
      Bounded (Counted.table.Table.way portRoom routeRoom t orig is_made to_) (wayBound numPorts numRoutes))
    (self : router.Router Ports Routes Slots R) (now : Instant)
    (hs : QStateInv portsIn routesIn slotsIn numPorts numRoutes (slotsIn slots).length self) :
    Bounded (Counted.router.Router.advance portRoom routeRoom slotRoom rule (recording driver) self now)
      (advanceBound numPorts numRoutes (slotsIn slots).length) := by
  unfold Counted.router.Router.advance advanceBound
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub (Counted.table.Table.advance.bounded portRoom routeRoom self.table now)
    (fun pair c hr => ?_) (by omega)
  obtain ⟨b, t⟩ := pair
  have hnat := (Counted.table.Table.advance.erase portRoom routeRoom self.table now (b, t)).mpr ⟨c, hr⟩
  have hteq : t = { self.table with now := if now.micros > self.table.now.micros then now else self.table.now } :=
    (Library.ok_pair_inj (hnat.symm.trans (Table.advance_spec portRoom routeRoom self.table now))).2
  cases b with
  | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact Bounded.pure_le _ _
  | true =>
    simp only [↓reduceIte]
    have hfe : Bounded (Counted.table.Table.find_expiry portRoom routeRoom t)
        (2 + numRoutes * Work.findExpiryRoundCost) := by
      have hrt : (routesIn t.routes).length = numRoutes := by rw [hteq]; exact hs.routes_len
      simpa only [hrt] using Work.table_find_expiry_bounded portRoom hRoutes t
    refine Bounded.bind_sub hfe (fun t1 c1 hr1 => ?_) (by omega)
    have hnat1 := (Counted.table.Table.find_expiry.erase portRoom routeRoom t t1).mpr ⟨c1, hr1⟩
    obtain ⟨f1, hf1⟩ := Table.find_expiry_spec portRoom hRoutes t
    have ht1eq : t1 = { t with expiry := f1 } := Library.ok_inj (hnat1.symm.trans hf1)
    have hs1 : QStateInv portsIn routesIn slotsIn numPorts numRoutes (slotsIn slots).length { self with table := t1 } :=
      ⟨by rw [ht1eq, hteq]; exact hs.ports_len, by rw [ht1eq, hteq]; exact hs.routes_len,
        hs.slots_len, hs.queue_valid⟩
    exact (drop_changed_work_qinv driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
      hPorts hSlots hWay { self with table := t1 } hs1).mono (by omega)

/-! ## 3. Assembled `RemainingStepBounds` for all 10 non-poll, non-send calls -/

/-- Discharges all 10 non-poll, non-send arms of `RemainingStepBounds` at
`(pCoeff, oCoeff, cConst)`, leaving only `poll` and `send`. -/
theorem remainingStepBounds_of_poll_send
    {pCoeff oCoeff cConst KportNew Kset : Nat}
    (hp : 4096 ≤ pCoeff) (ho : 128 ≤ oCoeff) (hc : 131072 ≤ cConst)
    (hKp : KportNew + 128 ≤ cConst) (hKs : Kset + 128 ≤ cConst)
    (hPorts : Keeps portRoom portsIn)
    (hRoutes : Keeps routeRoom routesIn)
    (hSlots : Keeps slotRoom slotsIn)
    (hPlaces : SimplePlacesContract driver KportNew Kset)
    (hWay : ∀ t orig is_made to_,
      Bounded (Counted.table.Table.way portRoom routeRoom t orig is_made to_)
        (wayBound (portsIn t.ports).length (routesIn t.routes).length))
    {Inv : router.Router Ports Routes Slots R → Prop}
    (hInvBase : ∀ s, Inv s → RouterBaseInv portsIn slotsIn slots s)
    (hpoll : ∀ {s now after steps n},
      Inv s → RouterSizedInv portsIn routesIn n s →
      (Counted.router.Router.poll portRoom routeRoom slotRoom rule (recording driver) s now).run =
        ok (after, steps) →
      (∃ came went : Nat → List Octets,
        (∀ p, recordAt (portsIn after.table.ports) p =
          ((recordAt (portsIn s.table.ports) p).1 ++ came p,
           (recordAt (portsIn s.table.ports) p).2 ++ went p)) ∧
        (∀ p frame, frame ∈ came p → frame.length ≤ n.length)) →
      steps ≤ stepsOfWith pCoeff oCoeff cConst (slotsIn slots).length MTU.val n)
    (hsend : ∀ {s after steps n},
      Inv s → RouterSizedInv portsIn routesIn n s →
      Alone (Counted.router.Router.Insts.Fictionet_stackDeviceDevice.send
        portRoom routeRoom slotRoom rule · s) after steps →
      steps ≤ stepsOfWith pCoeff oCoeff cConst (slotsIn slots).length MTU.val n) :
    RemainingStepBounds driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
      pCoeff oCoeff cConst Inv (RouterSizedInv portsIn routesIn) where
  portNew := fun {new port steps n} _ hpm => by
    have hK : KportNew ≤ stepsOfWith pCoeff oCoeff cConst (slotsIn slots).length MTU.val n :=
      Nat.le_trans (by unfold innerBudgetOf; omega)
        (stepsOfWith_ge_inner pCoeff oCoeff cConst (slotsIn slots).length MTU.val n)
    cases hpm with
    | unused => exact Nat.zero_le _
    | used hcap hsame hnew =>
      exact Nat.le_trans ((hPlaces.port_new_work _ _ _ hcap hsame).run_le hnew) hK
  routerNew := fun {ports routes program made taken n} hmade hsmall => by
    have hpm_le : ∀ {ps m c}, PortsMade driver ps m c → c ≤ ps.length * KportNew := fun h =>
      portsMade_steps_le h (fun new _ _ _ h1 => by
        cases h1 with
        | unused => exact Nat.zero_le _
        | used hcap hsame hnew => exact (hPlaces.port_new_work _ _ _ hcap hsame).run_le hnew)
    cases hmade with
    | noPort href =>
      exact Nat.le_trans (Nat.le_trans (hpm_le href) (Nat.le_add_right _ _))
        (made_steps_le_with hp hc (by omega) hsmall.1 hsmall.2.1)
    | @new held listed _ result steps asked more hpm hsame hset hcalled =>
      obtain ⟨rfl, hasked⟩ := put_eq hset
      have h1 := hpm_le hpm
      have hPlen : (portsIn held).length = _ := portsMade_length hpm
      obtain ⟨sR, hR, _, hRlen, _⟩ := Room.all_spec hRoutes listed
      obtain ⟨sP, hP, _, hPlenS, _⟩ := Room.all_spec hPorts held
      obtain ⟨sS, hS, _, _, _⟩ := Room.all_spec hSlots slots
      have hnewB : Bounded (Counted.router.Router.new portRoom routeRoom slotRoom rule (recording driver)
          held listed program slots) (routerNewBound (portsIn held).length (routesIn listed).length (slotsIn slots).length) := by
        unfold Counted.router.Router.new routerNewBound
        refine Bounded.bind_tick_sub ?_ (by omega)
        refine Bounded.storage_known_sub hR ?_ (by omega)
        refine Bounded.storage_known_sub hP ?_ (by omega)
        refine Bounded.bind_sub ((Work.table_are_sound_bounded sR (Slice.len sP) Work.Kinds.is_unicast_work).mono
          (by rw [hRlen])) (fun _ _ _ => ?_) (by omega)
        refine Bounded.bind_lift fun cf _ => ?_
        cases cf with
        | Break _ => exact (Bounded.lift _).mono (Nat.zero_le _)
        | Continue _ =>
          refine Bounded.storage_known_sub hS ?_ (by omega)
          dsimp only; bound_ite
          · exact Bounded.pure_le _ _
          · refine Bounded.bind_sub ((Counted.router.all_fit.work_le sP MTU).mono (by rw [hPlenS]))
              (fun b _ _ => ?_) (by omega)
            cases b with
            | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact Bounded.pure_le _ _
            | true =>
              simp only [↓reduceIte]
              refine Bounded.bind_sub (fictionet_stack.Counted.time.Instant.from_micros.bounded 0#i64)
                (fun _ _ _ => ?_) (by omega)
              refine Bounded.bind_sub fictionet_layer_ip.Counted.icmp.Limit.new.bounded
                (fun _ _ _ => ?_) (by omega)
              refine Bounded.bind_sub (Work.table_prepare_routes_bounded portRoom hRoutes _)
                (fun t1 c1 hr1 => ?_) (by dsimp only; omega)
              have hnat1 := (Counted.table.Table.prepare_routes.erase portRoom routeRoom _ t1).mpr ⟨c1, hr1⟩
              obtain ⟨t1', ht1', _, _, _, _, _, _, _, hidx1⟩ := RouterProofs.Routes.table_prepare_routes_spec portRoom hRoutes _
              obtain rfl := Library.ok_inj (hnat1.symm.trans ht1')
              have hrlen1 : (routesIn t1.routes).length = (routesIn listed).length := hidx1.stableSorted.length_eq
              refine Bounded.bind_sub ((Work.table_find_expiry_bounded portRoom hRoutes t1).mono
                (by rw [hrlen1])) (fun _ _ _ => ?_) (by dsimp only; omega)
              exact Bounded.bind_sub (Work.queue_new_bounded hSlots slots)
                (fun _ _ _ => Bounded.pure_le _ _) (by dsimp only; omega)
      have h2 := (Bounded.bind_tick hnewB).run_le hcalled
      rw [hPlen, hsame] at h2
      rw [Nat.add_assoc]
      exact Nat.le_trans (Nat.add_le_add h1 (Nat.add_le_add hasked h2)) (made_steps_le_with hp hc (by omega) hsmall.1 hsmall.2.1)
  setPort := fun {s p new port res after steps more n} hs hsz _ hpm halone => by
    have h1 : steps ≤ KportNew := by
      generalize hpOpt : (some port : Option (Port (Recorded D))) = opt at hpm
      cases hpm with
      | unused => exact Nat.zero_le _
      | used hcap hsame hnew => exact (hPlaces.port_new_work _ _ _ hcap hsame).run_le hnew
    have hq := qStateInv_of_base portsIn routesIn slotsIn slots (hInvBase _ hs)
    have hsp : Bounded (Counted.router.Router.set_port portRoom routeRoom slotRoom rule (recording driver) s p port)
        (3 + Counted.router.fits.cost +
          (1 + Counted.queue.Queue.impl.first.cost + (slotsIn slots).length * Counted.emptyStepCost +
            (1 + Counted.queue.Queue.len.cost)) +
          dropChangedBound (portsIn s.table.ports).length (routesIn s.table.routes).length (slotsIn slots).length) := by
      obtain ⟨sl, hsl, _, hslLen, _⟩ := Room.all_spec hPorts s.table.ports
      unfold Counted.router.Router.set_port
      refine Bounded.bind_tick_sub ?_ (by omega)
      refine Bounded.storage_known_sub hsl ?_ (by omega)
      dsimp only; bound_ite
      · exact Bounded.pure_le _ _
      · rename_i hlt_ge
        have hlt : p.val < (portsIn s.table.ports).length := by
          have : ¬ p.val ≥ (Slice.len sl).val := hlt_ge; rw [Slice.len_val, hslLen] at this; omega
        refine Bounded.bind_sub (Counted.router.fits.bounded port MTU) (fun b _ _ => ?_) (by omega)
        cases b with
        | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact Bounded.pure_le _ _
        | true =>
          simp only [↓reduceIte]
          refine Bounded.bind_sub (empty_work_qinv driver portRoom routeRoom slotRoom portsIn routesIn
            slotsIn slots rule hPorts hSlots s p hq) (fun s1 c1 hr1 => ?_) (by omega)
          have hnat1 := (Counted.router.Router.empty.erase portRoom routeRoom slotRoom rule
            (recording driver) s p s1).mpr ⟨c1, hr1⟩
          obtain ⟨_, hs1', hq1⟩ := empty_qinv driver portRoom routeRoom slotRoom portsIn routesIn
            slotsIn slots rule hPorts hSlots p hq
          obtain rfl := Library.ok_inj (hnat1.symm.trans hs1')
          obtain ⟨s1sl, back, hmut, _, hs1len, _, hback⟩ := Room.change_spec hPorts s1.table.ports
          refine Bounded.storage_known_sub hmut ?_ (by omega)
          have hlt1 : p.val < s1sl.length := by rw [hs1len, hq1.ports_len]; exact hlt
          refine Bounded.bind_lift fun pr hidx => ?_
          rcases pr with ⟨oldP, idxBack⟩; dsimp only
          obtain ⟨⟨_, _⟩, hidx0, _, hb0⟩ := Library.ok_of_spec (Slice.index_mut_usize_spec s1sl p hlt1)
          obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (hidx.symm.trans hidx0)
          have hlen2 : p.val < (idxBack oldP).length := by
            rw [hb0]; simp [Slice.length, Slice.set_val_eq, List.length_set, hlt1]
          refine Bounded.bind_lift fun s3 hupd => ?_
          obtain ⟨_, hupd', hs3eq⟩ := Library.ok_of_spec (Slice.update_spec (idxBack oldP) p port hlen2)
          obtain rfl := Library.ok_inj (hupd.symm.trans hupd')
          have hs3len : s3.length = s1sl.length := by
            rw [hs3eq, hb0]; simp [Slice.length, Slice.set_val_eq, List.length_set]
          have hplen3 : (portsIn (back s3)).length = (portsIn s.table.ports).length := by
            rw [hback s3 hs3len, ← Slice.length, hs3len, hs1len, hq1.ports_len]
          exact Bounded.bind_sub (drop_changed_work_qinv driver portRoom routeRoom slotRoom portsIn routesIn
            slotsIn slots rule hPorts hSlots (fun t o m a h1 h2 => h1 ▸ h2 ▸ hWay t o m a)
            { s1 with table := { s1.table with ports := back s3 } }
            ⟨hplen3, hq1.routes_len, hq1.slots_len, hq1.queue_valid⟩)
            (fun _ _ _ => Bounded.pure_le _ _) (by omega)
    exact Nat.le_trans (Nat.add_le_add h1 (hsp.run_le (halone (recording driver))))
      (set_port_steps_le_with hp ho hc hKp hsz.1 hsz.2.1)
  setIpAddrs := fun {s p addrs res after steps n} hs hsz _ halone => by
    have hsB := hInvBase _ hs
    have hsi : Bounded (Counted.router.Router.set_ip_addrs portRoom routeRoom slotRoom rule (recording driver) s p addrs)
        (1 + Counted.table.Table.now_ms.cost + Counted.table.Table.port_mut.cost + Kset +
          dropChangedBound (portsIn s.table.ports).length (routesIn s.table.routes).length (slotsIn slots).length) := by
      unfold Counted.router.Router.set_ip_addrs
      refine Bounded.bind_tick_sub ?_ (by omega)
      refine Bounded.bind_sub (Counted.table.Table.now_ms.bounded portRoom routeRoom s.table) (fun now _ _ => ?_) (by omega)
      refine Bounded.bind_sub (Counted.table.Table.port_mut.bounded portRoom routeRoom s.table p) (fun pair c hr => ?_) (by omega)
      obtain ⟨o, back⟩ := pair
      have hnat := (Counted.table.Table.port_mut.erase portRoom routeRoom s.table p (o, back)).mpr ⟨c, hr⟩
      obtain ⟨sl, all_back, cur, at_back, _, hslVal, hat_ok, hpm, hpm_back⟩ :=
        Table.port_mut_spec hPorts routeRoom s.table p (fun sl' => at_mut_len_ok sl' p)
      obtain ⟨rfl, rfl⟩ := Library.ok_pair_inj (hnat.symm.trans hpm)
      dsimp only
      cases ho : o with
      | none => exact Bounded.pure_le _ _
      | some used =>
        obtain ⟨c1, _, hok1, hc1, _⟩ := Effect.Interface.at_mut_ok sl p
        have hcur_eq : o = ((portsIn s.table.ports)[p.val]?).bind (·.used) := by
          rw [(Library.ok_pair_inj (hat_ok.symm.trans hok1)).1, hc1, hslVal]
        have hlink : PlacesLinkInv used.link := by
          rw [ho] at hcur_eq
          cases hg : (portsIn s.table.ports)[p.val]? with
          | none => rw [hg] at hcur_eq; cases hcur_eq
          | some prt =>
            rw [hg, Option.bind_some] at hcur_eq
            exact (hsB.ports_inv prt (List.mem_of_getElem? hg) used hcur_eq.symm).2
        refine Bounded.bind_sub (hPlaces.set_ip_addrs_work used now addrs hlink) (fun pr _ _ => ?_) (by omega)
        obtain ⟨b, used1⟩ := pr
        cases b with
        | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact Bounded.pure_le _ _
        | true =>
          simp only [↓reduceIte]
          exact Bounded.bind_sub (drop_changed_work_qinv driver portRoom routeRoom slotRoom portsIn routesIn
            slotsIn slots rule hPorts hSlots (fun t o m a h1 h2 => h1 ▸ h2 ▸ hWay t o m a)
            { s with table := { s.table with ports := all_back (at_back (some used1)) } }
            ⟨(hpm_back (some used1)).2, rfl, hsB.slots_len, hsB.queue_valid⟩)
            (fun _ _ _ => Bounded.pure_le _ _) (by dsimp only; omega)
    exact Nat.le_trans (hsi.run_le (halone (recording driver))) (set_ip_addrs_steps_le_with hp ho hc hKs hsz.1 hsz.2.1)
  setRoutes := fun {s listed res after steps n} hs hsz hlisted halone => by
    have hsB := hInvBase _ hs
    obtain ⟨sR, hR, _, hRlen, _⟩ := Room.all_spec hRoutes listed
    obtain ⟨sP, hP, _, _, _⟩ := Room.all_spec hPorts s.table.ports
    have hsr : Bounded (Counted.router.Router.set_routes portRoom routeRoom slotRoom rule (recording driver) s listed)
        (3 + (1 + (routesIn listed).length * Work.areSoundRoundCost Work.Kinds.isUnicastCost) +
          (4 + 33 * (routesIn listed).length + Work.sortCost (routesIn listed).length) +
          (2 + (routesIn listed).length * Work.findExpiryRoundCost) +
          dropChangedBound (portsIn s.table.ports).length (routesIn listed).length (slotsIn slots).length) := by
      unfold Counted.router.Router.set_routes
      refine Bounded.bind_tick_sub ?_ (by omega)
      refine Bounded.storage_known_sub hR ?_ (by omega)
      refine Bounded.storage_known_sub hP ?_ (by omega)
      refine Bounded.bind_sub ((Work.table_are_sound_bounded sR (Slice.len sP) Work.Kinds.is_unicast_work).mono
        (by rw [hRlen])) (fun _ _ _ => ?_) (by omega)
      refine Bounded.bind_lift fun cf _ => ?_
      cases cf with
      | Break _ => exact Bounded.bind_lift fun _ _ => Bounded.pure_le _ _
      | Continue _ =>
        refine Bounded.bind_sub (Work.table_prepare_routes_bounded portRoom hRoutes { s.table with routes := listed })
          (fun t0 c0 hr0 => ?_) (by dsimp only; omega)
        have hnat0 := (Counted.table.Table.prepare_routes.erase portRoom routeRoom { s.table with routes := listed } t0).mpr ⟨c0, hr0⟩
        obtain ⟨t0', ht0', hp0, _, _, _, _, _, _, hidx0⟩ := RouterProofs.Routes.table_prepare_routes_spec portRoom hRoutes { s.table with routes := listed }
        obtain rfl := Library.ok_inj (hnat0.symm.trans ht0')
        have hrlen0 : (routesIn t0.routes).length = (routesIn listed).length := hidx0.stableSorted.length_eq
        refine Bounded.bind_sub ((Work.table_find_expiry_bounded portRoom hRoutes t0).mono (by rw [hrlen0]))
          (fun t c hr => ?_) (by dsimp only; omega)
        have hp0' : t0.ports = s.table.ports := hp0
        have hnat := (Counted.table.Table.find_expiry.erase portRoom routeRoom t0 t).mpr ⟨c, hr⟩
        obtain ⟨f, hf⟩ := Table.find_expiry_spec portRoom hRoutes t0
        obtain rfl := Library.ok_inj (hnat.symm.trans hf)
        exact Bounded.bind_sub (drop_changed_work_qinv driver portRoom routeRoom slotRoom portsIn routesIn
          slotsIn slots rule hPorts hSlots (fun t' o m a h1 h2 => h1 ▸ h2 ▸ hWay t' o m a)
          { s with table := { t0 with expiry := f } }
          ⟨rfl, hrlen0, hsB.slots_len, hsB.queue_valid⟩)
          (fun _ _ _ => Bounded.pure_le _ _) (by dsimp only; rw [hp0']; omega)
    exact Nat.le_trans (hsr.run_le (halone (recording driver)))
      (Nat.le_trans (set_routes_steps_le hsz.1 hlisted) (routeStepsOf_le_routeStepsOfWith hp ho hc))
  setRule := fun {s program after steps n} hs _ halone => by
    have hq := qStateInv_of_base portsIn routesIn slotsIn slots (hInvBase _ hs)
    obtain ⟨_, _, _, _, hlen0⟩ := Room.all_spec hSlots slots
    have hqc := queueStepContract driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
      (numPorts := (portsIn s.table.ports).length) (numRoutes := (routesIn s.table.routes).length)
      hPorts hSlots hlen0
    have hsr : Bounded (Counted.router.Router.set_rule portRoom routeRoom slotRoom rule (recording driver) s program)
        (1 + Counted.queue.Queue.impl.first.cost + (slotsIn slots).length * Counted.setRuleStepCost +
          (1 + Counted.queue.Queue.len.cost)) := by
      unfold Counted.router.Router.set_rule
      refine Bounded.bind_tick_sub ?_ (by omega)
      refine Bounded.bind_sub (Counted.queue.Queue.impl.first.bounded slotRoom s.queue) (fun next c hr => ?_) (by omega)
      have hnat := (Counted.queue.Queue.impl.first.erase slotRoom s.queue next).mpr ⟨c, hr⟩
      obtain ⟨_, hok0, hvp0⟩ := hqc.first s hq
      obtain rfl := Library.ok_inj (hnat.symm.trans hok0)
      exact (set_rule_loop_work_qinv driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
        hPorts hSlots next { s with rule := program } 0#usize
        ⟨hq.ports_len, hq.routes_len, hq.slots_len, hq.queue_valid⟩ hvp0).mono (by
          have h0 : (0#usize : Usize).val = 0 := rfl; rw [h0, Nat.sub_zero]; omega)
    exact Nat.le_trans (hsr.run_le (halone (recording driver)))
      (Nat.le_trans (set_rule_steps_le (slotsIn slots).length MTU.val n) (stepsOf_le_stepsOfWith hp ho hc))
  poll := hpoll
  receive := fun {s now pkt after steps n} hs hsz halone => by
    have hsB := hInvBase _ hs
    have h0 : QStateInv portsIn routesIn slotsIn
        (portsIn s.table.ports).length (routesIn s.table.routes).length (slotsIn slots).length
        { s with table := { s.table with has_net := true } } := ⟨rfl, rfl, hsB.slots_len, hsB.queue_valid⟩
    have hrx : Bounded (Counted.router.Router.Insts.Fictionet_stackDeviceDevice.receive
        portRoom routeRoom slotRoom rule (recording driver) s now)
        (1 + Counted.router.Router.free_read.cost +
          advanceBound (portsIn s.table.ports).length (routesIn s.table.routes).length (slotsIn slots).length +
          (1 + Counted.queue.Queue.impl.first.cost + (slotsIn slots).length * Counted.firstForHostStepCost +
            (1 + Counted.queue.Queue.len.cost)) +
          Counted.queue.Queue.slot.cost + Counted.table.Table.one_goes.cost +
          Counted.queue.Queue.remove.cost + Counted.queue.Queue.slot.cost +
          Counted.memory.Slot.impl.octets.cost) := by
      unfold Counted.router.Router.Insts.Fictionet_stackDeviceDevice.receive
      refine Bounded.bind_tick_sub ?_ (by omega)
      refine Bounded.bind_sub (Counted.router.Router.free_read.bounded portRoom routeRoom slotRoom rule
        (recording driver) _) (fun s1 c1 hr1 => ?_) (by omega)
      have hnat1 := (Counted.router.Router.free_read.erase portRoom routeRoom slotRoom rule
        (recording driver) _ s1).mpr ⟨c1, hr1⟩
      obtain ⟨_, hfr', hs1⟩ := free_read_qinv driver portRoom routeRoom slotRoom portsIn routesIn
        slotsIn slots rule hSlots h0
      obtain rfl := Library.ok_inj (hnat1.symm.trans hfr')
      refine Bounded.bind_sub (advance_work_qinv driver portRoom routeRoom slotRoom portsIn routesIn
        slotsIn slots rule hPorts hRoutes hSlots (fun t o m a h1 h2 => h1 ▸ h2 ▸ hWay t o m a) s1 now hs1)
        (fun s2 c2 hr2 => ?_) (by omega)
      have hnat2 := (Counted.router.Router.advance.erase portRoom routeRoom slotRoom rule
        (recording driver) s1 now s2).mpr ⟨c2, hr2⟩
      obtain ⟨_, hadv', hs2⟩ := advance_qinv driver portRoom routeRoom slotRoom portsIn routesIn
        slotsIn slots rule hPorts hRoutes hSlots now hs1
      obtain rfl := Library.ok_inj (hnat2.symm.trans hadv')
      refine Bounded.bind_sub (Counted.host.Router.first_for_host.work_le portRoom routeRoom slotRoom rule
        (recording driver) s2 (fun i c hr => by rw [queue_len_val_of_run slotRoom slotsIn hSlots hr, hs2.slots_len]))
        (fun o _ _ => ?_) (by omega)
      cases o with
      | none => exact Bounded.pure_le _ _
      | some place =>
        refine Bounded.bind_sub (Counted.queue.Queue.slot.bounded slotRoom s2.queue place.at) (fun sl _ _ => ?_) (by omega)
        refine Bounded.bind_sub (Counted.table.Table.one_goes.bounded portRoom routeRoom s2.table sl.origin) (fun _ _ _ => ?_) (by omega)
        refine Bounded.bind_sub (Counted.queue.Queue.remove.bounded slotRoom s2.queue place) (fun pair _ _ => ?_) (by omega)
        obtain ⟨_, q⟩ := pair
        refine Bounded.bind_sub (Counted.queue.Queue.slot.bounded slotRoom q place.at) (fun sl1 _ _ => ?_) (by omega)
        exact Bounded.bind_sub (Counted.memory.Slot.impl.octets.bounded sl1) (fun _ _ _ => Bounded.pure_le _ _) (by omega)
    exact Nat.le_trans (hrx.run_le (halone (recording driver)))
      (Nat.le_trans (receive_steps_le hsz.1 hsz.2.1) (stepsOf_le_stepsOfWith hp ho hc))
  transmit := fun {s now len lent back steps n} hs hsz _ halone => by
    have hq := qStateInv_of_base portsIn routesIn slotsIn slots (hInvBase _ hs)
    have htx : Bounded (Counted.router.Router.Insts.Fictionet_stackDeviceDevice.transmit
        portRoom routeRoom slotRoom rule (recording driver) s now len)
        (1 + advanceBound (portsIn s.table.ports).length (routesIn s.table.routes).length (slotsIn slots).length +
          Counted.queue.Queue.has_free.cost +
          (2 + Counted.table.Table.impl.waiting.cost + (portsIn s.table.ports).length * Work.busiestRoundCost) +
          Counted.queue.Queue.at_hand_mut.cost + Counted.memory.Slot.begin.cost + Counted.memory.Slot.room.cost) := by
      unfold Counted.router.Router.Insts.Fictionet_stackDeviceDevice.transmit
      refine Bounded.bind_tick_sub ?_ (by omega)
      refine Bounded.bind_sub (advance_work_qinv driver portRoom routeRoom slotRoom portsIn routesIn
        slotsIn slots rule hPorts hRoutes hSlots (fun t o m a h1 h2 => h1 ▸ h2 ▸ hWay t o m a) s now hq)
        (fun s1 c1 hr1 => ?_) (by omega)
      have hnat1 := (Counted.router.Router.advance.erase portRoom routeRoom slotRoom rule
        (recording driver) s now s1).mpr ⟨c1, hr1⟩
      obtain ⟨_, hadv', hs1⟩ := advance_qinv driver portRoom routeRoom slotRoom portsIn routesIn
        slotsIn slots rule hPorts hRoutes hSlots now hq
      obtain rfl := Library.ok_inj (hnat1.symm.trans hadv')
      refine Bounded.bind_sub (Counted.queue.Queue.has_free.bounded slotRoom s1.queue) (fun b _ _ => ?_) (by omega)
      refine Bounded.bind_sub (K₁ := 2 + Counted.table.Table.impl.waiting.cost +
          (portsIn s.table.ports).length * Work.busiestRoundCost) ?_ (fun _ _ _ => ?_) (by omega)
      · cases b with
        | true => simp only [↓reduceIte]; exact Bounded.pure_le _ _
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          have hbb := Work.table_busiest_bounded hPorts routeRoom s1.table rules.Origin.Host
          rw [hs1.ports_len] at hbb
          exact Bounded.bind_sub hbb (fun o _ _ => by cases o <;> exact Bounded.pure_le _ _) (by omega)
      · bound_ite
        · refine Bounded.bind_sub (Counted.queue.Queue.at_hand_mut.bounded slotRoom s1.queue) (fun pair _ _ => ?_) (by omega)
          obtain ⟨slot, _⟩ := pair
          refine Bounded.bind_sub (Counted.memory.Slot.begin.bounded slot rules.Origin.Host s1.table.now) (fun slot1 _ _ => ?_) (by omega)
          exact Bounded.bind_sub (Counted.memory.Slot.room.bounded slot1 len) (fun _ _ _ => Bounded.pure_le _ _) (by omega)
        · exact Bounded.pure_le _ _
    exact Nat.le_trans (htx.run_le (halone (recording driver)))
      (Nat.le_trans (transmit_steps_le hsz.1 hsz.2.1) (stepsOf_le_stepsOfWith hp ho hc))
  send := hsend
  addresses := fun {s res steps n} _ hsz halone => by
    have haddr := Counted.host.Router.addresses.work_le portRoom routeRoom slotRoom rule (recording driver) s
      (P := (portsIn s.table.ports).length) (A := 8)
      (Work.table_default_port_bounded portRoom hRoutes s.table)
      (fun sl hsl => by
        obtain ⟨sl0, hsl0, _, hl0, _⟩ := Room.all_spec hPorts s.table.ports
        obtain rfl := Library.ok_inj (hsl.symm.trans hsl0); exact Nat.le_of_eq hl0)
      used_own_len_le
    exact Nat.le_trans (haddr.run_le (halone (recording driver)))
      (Nat.le_trans (addresses_steps_le hsz.1 hsz.2.1) (stepsOf_le_stepsOfWith hp ho hc))
  pollAt := fun {s now at_ took n} _ hsz halone => by
    have hpa := Counted.router.Router.poll_at.work_le portRoom routeRoom slotRoom rule (recording driver) s now
      (P := (portsIn s.table.ports).length)
      (fun sl hsl => by
        obtain ⟨sl0, hsl0, _, hl0, _⟩ := Room.all_spec hPorts s.table.ports
        obtain rfl := Library.ok_inj (hsl.symm.trans hsl0); exact Nat.le_of_eq hl0)
    exact Nat.le_trans (hpa.run_le (halone (recording driver)))
      (Nat.le_trans (poll_at_steps_le hsz.1) (stepsOf_le_stepsOfWith hp ho hc))

end BoundsBridge

end RouterProofs.Top
