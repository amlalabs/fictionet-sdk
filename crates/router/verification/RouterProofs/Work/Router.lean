import FictionetRouterCounted.router_all_fit_loop
import FictionetRouterCounted.router_Router_poll_at_loop
import FictionetRouterCounted.router_copy
import FictionetRouterCounted.router_keep
import FictionetRouterCounted.router_Router_set_rule_loop
import FictionetRouterCounted.router_Router_empty_loop
import FictionetRouterCounted.router_Router_make_room_loop
import FictionetRouterCounted.router_Router_drop_changed_loop
import FictionetRouterCounted.router_Router_end_waits_loop
import FictionetRouterCounted.router_Router_new
import FictionetRouterCounted.router_Router_set_port
import FictionetRouterCounted.router_Router_set_ip_addrs
import FictionetRouterCounted.router_Router_set_routes
import FictionetRouterCounted.router_Router_advance
import FictionetRouterCounted.router_Router_Insts_Fictionet_stackDeviceDevice_receive
import FictionetRouterCounted.router_Router_Insts_Fictionet_stackDeviceDevice_transmit
import FictionetRouterCounted.router_Router_Insts_Fictionet_stackDeviceDevice_send
import RouterProofs.Work.Host
import CoreProofs.Lemmas.CountedBound
import CoreProofs.Lemmas.Loop.For

/-! # Step bounds for `router/src/router.rs`

Counted bounds for `all_fit`, `poll_at`, `copy`, `keep`, `set_rule`, `empty`,
`make_room`, `drop_changed`, `end_waits`, `new`, `set_port`, `set_ip_addrs`,
`set_routes`, `advance`, `receive`, `transmit`, and `send`. -/

open Aeneas Aeneas.Std Result Counted

set_option autoImplicit false

namespace fictionet_router.Counted

/-- Steps for one round of `router.all_fit_loop`. -/
noncomputable abbrev allFitStepCost : Nat := 1 + router.fits.cost

theorem router.all_fit_loop.work_le {D : Type} (ports : Slice (interface.Port D))
    (len «at» : Usize) :
    Bounded (router.all_fit_loop ports len «at») ((ports.length - «at».val) * allFitStepCost) := by
  generalize hk : ports.length - «at».val = k
  induction k using Nat.strong_induction_on generalizing «at» with
  | _ k ih =>
    subst hk
    rw [router.all_fit_loop.eq_def]
    dsimp only
    bound_ite
    · rename_i h
      have hlenP : (Slice.len ports).val = ports.length := by simp [Slice.len]
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next «at» (Slice.len ports) (by scalar_tac)
      have hstep : ports.length - «at».val = (ports.length - nxt.val) + 1 := by scalar_tac
      have IH : Bounded (router.all_fit_loop ports len nxt)
          ((ports.length - nxt.val) * allFitStepCost) :=
        ih _ (by scalar_tac) nxt rfl
      clear ih
      refine Bounded.bind_tick_sub ?_ (by
        rw [hstep, Nat.add_mul, Nat.one_mul]; unfold allFitStepCost; omega)
      refine Bounded.bind_lift fun p _ => ?_
      refine Bounded.bind_sub (router.fits.bounded p len) (fun b _ _ => ?_) (by
        rw [hstep, Nat.add_mul, Nat.one_mul]; unfold allFitStepCost; omega)
      cases b with
      | true =>
        simp only [↓reduceIte]
        refine Bounded.lift_known hnxt ?_
        exact IH.mono (by
          rw [hstep, Nat.add_mul, Nat.one_mul]; unfold allFitStepCost; omega)
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact Bounded.pure_le _ _
    · exact Bounded.pure_le _ _

theorem router.all_fit.work_le {D : Type} (ports : Slice (interface.Port D)) (len : Usize) :
    Bounded (router.all_fit ports len) (1 + ports.length * allFitStepCost) := by
  unfold router.all_fit
  refine Bounded.bind_tick_sub ?_ (by omega)
  exact (router.all_fit_loop.work_le ports len 0#usize).mono (by
    have h0 : (0#usize : Usize).val = 0 := rfl
    rw [h0, Nat.sub_zero]; omega)

/-- Steps for one round of `router.Router.poll_at_loop`. -/
noncomputable abbrev pollAtStepCost : Nat := 1 + interface.Used.next_poll.cost

theorem router.Router.poll_at_loop.work_le {D : Type} (ports : Slice (interface.Port D))
    (earliest : U64) («at» : Usize) :
    Bounded (router.Router.poll_at_loop ports earliest «at»)
      ((ports.length - «at».val) * pollAtStepCost) := by
  generalize hk : ports.length - «at».val = k
  induction k using Nat.strong_induction_on generalizing earliest «at» with
  | _ k ih =>
    subst hk
    rw [router.Router.poll_at_loop.eq_def]
    dsimp only
    bound_ite
    · rename_i h
      have hlenP : (Slice.len ports).val = ports.length := by simp [Slice.len]
      obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next «at» (Slice.len ports) (by scalar_tac)
      have hstep : ports.length - «at».val = (ports.length - nxt.val) + 1 := by scalar_tac
      have IH : ∀ e, Bounded (router.Router.poll_at_loop ports e nxt)
          ((ports.length - nxt.val) * pollAtStepCost) :=
        fun e => ih _ (by scalar_tac) e nxt rfl
      clear ih
      refine Bounded.bind_tick_sub ?_ (by
        rw [hstep, Nat.add_mul, Nat.one_mul]; unfold pollAtStepCost; omega)
      refine Bounded.bind_lift fun p _ => ?_
      refine Bounded.bind_sub (K₁ := interface.Used.next_poll.cost) ?_ (fun e1 _ _ => ?_) (by
        rw [hstep, Nat.add_mul, Nat.one_mul]; unfold pollAtStepCost; omega)
      · cases p.used with
        | none => exact Bounded.pure_le _ _
        | some used =>
          exact Bounded.bind_sub (interface.Used.next_poll.bounded used)
            (fun _ _ _ => Bounded.pure_le _ _) (by omega)
      · refine Bounded.lift_known hnxt ?_
        exact (IH e1).mono (by
          rw [hstep, Nat.add_mul, Nat.one_mul]; unfold pollAtStepCost; omega)
    · exact Bounded.pure_le _ _

/-- Steps after `poll_at_loop` finishes inside `router.Router.poll_at`. -/
noncomputable abbrev pollAtTailCost : Nat :=
  2 + router.LAST_MS.cost +
    fictionet_stack.Counted.time.Instant.total_micros.cost +
    fictionet_core.Counted.clock.micros_to_ms.cost +
    fictionet_stack.Counted.time.Instant.from_millis.cost

theorem router.Router.poll_at.work_le {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (dev : fictionet_stack.device.Device D)
    (self : router.Router Ports Routes Slots R) (now : fictionet_stack.time.Instant) {P : Nat}
    (hports : ∀ s, portRoom.all self.table.ports = ok s → s.length ≤ P) :
    Bounded (router.Router.poll_at portRoom routeRoom slotRoom rule dev self now)
      (P * pollAtStepCost + pollAtTailCost) := by
  unfold router.Router.poll_at
  refine Bounded.bind_tick_sub ?_ (by unfold pollAtTailCost; omega)
  refine Bounded.bind_storage_sub (fun s hs => ?_) (by unfold pollAtTailCost; omega)
  have hps : s.length ≤ P := hports s hs
  have hloop : Bounded (router.Router.poll_at_loop s core.num.U64.MAX 0#usize) (P * pollAtStepCost) :=
    (router.Router.poll_at_loop.work_le s core.num.U64.MAX 0#usize).mono (by
      have h0 : (0#usize : Usize).val = 0 := rfl
      rw [h0, Nat.sub_zero]
      exact Nat.mul_le_mul_right pollAtStepCost hps)
  refine Bounded.bind_sub hloop (fun earliest _ _ => ?_) (by unfold pollAtTailCost; omega)
  refine Bounded.bind_sub router.LAST_MS.bounded (fun lastMs _ _ => ?_) (by unfold pollAtTailCost; omega)
  bound_ite
  · exact Bounded.pure_le _ _
  · refine Bounded.bind_sub (fictionet_stack.Counted.time.Instant.total_micros.bounded now)
      (fun i1 _ _ => ?_) (by unfold pollAtTailCost; omega)
    refine Bounded.bind_sub (fictionet_core.Counted.clock.micros_to_ms.bounded i1)
      (fun i2 _ _ => ?_) (by unfold pollAtTailCost; omega)
    bound_ite
    · exact Bounded.pure_le _ _
    · refine Bounded.bind_lift fun i3 _ => ?_
      exact Bounded.bind_sub (fictionet_stack.Counted.time.Instant.from_millis.bounded i3)
        (fun _ _ _ => Bounded.pure_le _ _) (by unfold pollAtTailCost; omega)

theorem router.copy.work_le {MTU : Usize} (slot : memory.Slot MTU) (bytes : Slice U8)
    (version : U8) (isForOne : Bool) {Kread Kfill : Nat}
    (hread : Bounded (header.read bytes) Kread)
    (hfill : ∀ octets : Slice U8, octets.length ≤ MTU.val →
      Bounded (memory.Slot.fill slot octets) Kfill) :
    Bounded (router.copy slot bytes version isForOne) (1 + Kread + Kfill) := by
  unfold router.copy
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub hread (fun o _ _ => ?_) (by omega)
  cases o with
  | none => exact Bounded.pure_le _ _
  | some s =>
    refine Bounded.bind_lift fun _ _ => Bounded.bind_lift fun _ _ => ?_
    dsimp only
    bound_ite
    · rename_i hcond
      have hfit : s.octets.length ≤ MTU.val := by
        have h1 : (Slice.len s.octets).val ≤ MTU.val := by
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          scalar_tac
        have h2 : (Slice.len s.octets).val = s.octets.length := by simp [Slice.len]
        omega
      exact Bounded.bind_sub (hfill s.octets hfit) (fun _ _ _ => Bounded.pure_le _ _) (by omega)
    · exact Bounded.pure_le _ _

theorem router.keep.work_le {R : Type} {MTU : Usize} (slot : memory.Slot MTU)
    (arrival : fictionet_core.layer.Arrival (fictionet_interface_packets.ToIp (Slice U8)) R)
    {Kread Kfill : Nat}
    (hread : ∀ bytes : Slice U8, Bounded (header.read bytes) Kread)
    (hfill : ∀ octets : Slice U8, octets.length ≤ MTU.val →
      Bounded (memory.Slot.fill slot octets) Kfill) :
    Bounded (router.keep slot arrival) (2 + router.is_to_one.cost + Kread + Kfill) := by
  unfold router.keep
  refine Bounded.bind_tick_sub ?_ (by omega)
  cases arrival with
  | Done | Held | Refused _ => exact Bounded.pure_le _ _
  | Up ti =>
    cases ti with
    | Address _ | Unreachable _ | Parameters _ => exact Bounded.pure_le _ _
    | Packet ii =>
      cases ii with
      | Failure _ => exact Bounded.pure_le _ _
      | Ipv4 bytes link =>
        exact Bounded.bind_sub (router.is_to_one.bounded link) (fun b _ _ =>
          (router.copy.work_le slot bytes 4#u8 b (hread bytes) hfill).mono (by omega)) (by omega)
      | Ipv6 bytes _ =>
        exact (router.copy.work_le slot bytes 6#u8 _ (hread bytes) hfill).mono (by omega)

/-- Steps for one round of `router.Router.set_rule_loop`. -/
noncomputable abbrev setRuleStepCost : Nat := 1 + queue.Queue.len.cost + router.Router.drop_for.cost

theorem router.Router.set_rule_loop.work_le {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (dev : fictionet_stack.device.Device D)
    (next : Option queue.Place) (self : router.Router Ports Routes Slots R) (steps : Usize) {S : Nat}
    (hlen : ∀ s : router.Router Ports Routes Slots R, ∀ i c,
      (queue.Queue.len slotRoom s.queue).run = ok (i, c) → i.val ≤ S) :
    Bounded (router.Router.set_rule_loop portRoom routeRoom slotRoom rule dev next self steps)
      ((S - steps.val) * setRuleStepCost + (1 + queue.Queue.len.cost)) := by
  generalize hk : S - steps.val = k
  induction k using Nat.strong_induction_on generalizing next self steps with
  | _ k ih =>
    subst hk
    rw [router.Router.set_rule_loop.eq_def]
    cases next with
    | none => dsimp only; exact Bounded.pure_le _ _
    | some place =>
      dsimp only
      refine Bounded.bind_tick_sub ?_ (by omega)
      refine Bounded.bind_sub (queue.Queue.len.bounded slotRoom self.queue)
        (fun i c hrun => ?_) (by omega)
      have hi : i.val ≤ S := hlen self i c hrun
      bound_ite
      · rename_i hlt
        obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next steps i (by scalar_tac)
        have hltS : steps.val < S := by scalar_tac
        have hstep : S - steps.val = (S - nxt.val) + 1 := by omega
        refine Bounded.bind_sub (router.Router.drop_for.bounded portRoom routeRoom slotRoom rule dev
          self place table.End.Changed) (fun p _ _ => ?_) (by
            rw [hstep, Nat.add_mul, Nat.one_mul]; unfold setRuleStepCost; omega)
        obtain ⟨next1, self1⟩ := p
        refine Bounded.lift_known hnxt ?_
        exact (ih _ (by omega) next1 self1 nxt rfl).mono (by
          rw [hstep, Nat.add_mul, Nat.one_mul]; unfold setRuleStepCost; omega)
      · exact Bounded.pure_le _ _

theorem router.Router.set_rule.work_le {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (dev : fictionet_stack.device.Device D)
    (self : router.Router Ports Routes Slots R) (newRule : R) {S : Nat}
    (hlen : ∀ s : router.Router Ports Routes Slots R, ∀ i c,
      (queue.Queue.len slotRoom s.queue).run = ok (i, c) → i.val ≤ S) :
    Bounded (router.Router.set_rule portRoom routeRoom slotRoom rule dev self newRule)
      (1 + queue.Queue.impl.first.cost + S * setRuleStepCost + (1 + queue.Queue.len.cost)) := by
  unfold router.Router.set_rule
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub (queue.Queue.impl.first.bounded slotRoom self.queue)
    (fun next _ _ => ?_) (by omega)
  exact (router.Router.set_rule_loop.work_le portRoom routeRoom slotRoom rule dev next
    { self with rule := newRule } 0#usize hlen).mono (by
    have h0 : (0#usize : Usize).val = 0 := rfl
    rw [h0, Nat.sub_zero]; omega)

/-- Steps for one round of `router.Router.empty_loop`. -/
noncomputable abbrev emptyStepCost : Nat :=
  1 + queue.Queue.len.cost + queue.Queue.slot.cost + router.leaves_by.cost +
    router.is_same.cost + router.Router.drop_for.cost + queue.Queue.after.cost

theorem router.Router.empty_loop.work_le {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (dev : fictionet_stack.device.Device D)
    (next : Option queue.Place) (self : router.Router Ports Routes Slots R) (port steps : Usize) {S : Nat}
    (hlen : ∀ s : router.Router Ports Routes Slots R, ∀ i c,
      (queue.Queue.len slotRoom s.queue).run = ok (i, c) → i.val ≤ S) :
    Bounded (router.Router.empty_loop portRoom routeRoom slotRoom rule dev next self port steps)
      ((S - steps.val) * emptyStepCost + (1 + queue.Queue.len.cost)) := by
  generalize hk : S - steps.val = k
  induction k using Nat.strong_induction_on generalizing next self steps with
  | _ k ih =>
    subst hk
    rw [router.Router.empty_loop.eq_def]
    cases next with
    | none => dsimp only; exact Bounded.pure_le _ _
    | some place =>
      dsimp only
      refine Bounded.bind_tick_sub ?_ (by omega)
      refine Bounded.bind_sub (queue.Queue.len.bounded slotRoom self.queue)
        (fun i c hrun => ?_) (by omega)
      have hi : i.val ≤ S := hlen self i c hrun
      bound_ite
      · rename_i hlt
        obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next steps i (by scalar_tac)
        have hltS : steps.val < S := by scalar_tac
        have hstep : S - steps.val = (S - nxt.val) + 1 := by omega
        have IH : ∀ n1 s1, Bounded (router.Router.empty_loop portRoom routeRoom slotRoom rule dev n1 s1 port nxt)
            ((S - nxt.val) * emptyStepCost + (1 + queue.Queue.len.cost)) :=
          fun n1 s1 => ih _ (by omega) n1 s1 nxt rfl
        refine Bounded.bind_sub (queue.Queue.slot.bounded slotRoom self.queue place.at)
          (fun sl _ _ => ?_) (by
            rw [hstep, Nat.add_mul, Nat.one_mul]; unfold emptyStepCost; omega)
        refine Bounded.bind_sub (router.leaves_by.bounded sl.held.hop port)
          (fun b _ _ => ?_) (by
            rw [hstep, Nat.add_mul, Nat.one_mul]; unfold emptyStepCost; omega)
        refine Bounded.bind_sub
          (K₁ := router.is_same.cost + router.Router.drop_for.cost + queue.Queue.after.cost)
          ?_ (fun pair _ _ => ?_) (by
            rw [hstep, Nat.add_mul, Nat.one_mul]; unfold emptyStepCost; omega)
        · cases b with
          | true =>
            simp only [↓reduceIte]
            exact Bounded.bind_sub (router.Router.drop_for.bounded portRoom routeRoom slotRoom rule dev
              self place table.End.Changed) (fun _ _ _ => Bounded.pure_le _ _) (by omega)
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            refine Bounded.bind_sub (router.is_same.bounded sl.origin (rules.Origin.Port port))
              (fun b1 _ _ => ?_) (by omega)
            cases b1 with
            | true =>
              simp only [↓reduceIte]
              exact Bounded.bind_sub (router.Router.drop_for.bounded portRoom routeRoom slotRoom rule dev
                self place table.End.Changed) (fun _ _ _ => Bounded.pure_le _ _) (by omega)
            | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              exact Bounded.bind_sub (queue.Queue.after.bounded slotRoom self.queue place)
                (fun _ _ _ => Bounded.pure_le _ _) (by omega)
        · obtain ⟨self1, next1⟩ := pair
          refine Bounded.lift_known hnxt ?_
          exact (IH next1 self1).mono (by
            rw [hstep, Nat.add_mul, Nat.one_mul]; unfold emptyStepCost; omega)
      · exact Bounded.pure_le _ _

theorem router.Router.empty.work_le {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (dev : fictionet_stack.device.Device D)
    (self : router.Router Ports Routes Slots R) (port : Usize) {S : Nat}
    (hlen : ∀ s : router.Router Ports Routes Slots R, ∀ i c,
      (queue.Queue.len slotRoom s.queue).run = ok (i, c) → i.val ≤ S) :
    Bounded (router.Router.empty portRoom routeRoom slotRoom rule dev self port)
      (1 + queue.Queue.impl.first.cost + S * emptyStepCost + (1 + queue.Queue.len.cost)) := by
  unfold router.Router.empty
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub (queue.Queue.impl.first.bounded slotRoom self.queue)
    (fun next _ _ => ?_) (by omega)
  exact (router.Router.empty_loop.work_le portRoom routeRoom slotRoom rule dev next self port 0#usize hlen).mono (by
    have h0 : (0#usize : Usize).val = 0 := rfl
    rw [h0, Nat.sub_zero]; omega)

/-- Steps for one round of `router.Router.drop_changed_loop`. -/
noncomputable abbrev dropChangedStepCost (Kstill : Nat) : Nat :=
  1 + queue.Queue.len.cost + queue.Queue.slot.cost + Kstill +
    router.Router.drop_for.cost + queue.Queue.after.cost

theorem router.Router.drop_changed_loop.work_le {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (dev : fictionet_stack.device.Device D)
    (next : Option queue.Place) (self : router.Router Ports Routes Slots R) (steps : Usize)
    {S Kstill : Nat}
    (hlen : ∀ s : router.Router Ports Routes Slots R, ∀ i c,
      (queue.Queue.len slotRoom s.queue).run = ok (i, c) → i.val ≤ S)
    (hstill : ∀ s : router.Router Ports Routes Slots R, ∀ orig held,
      Bounded (table.Table.still_finds portRoom routeRoom s.table orig held) Kstill) :
    Bounded (router.Router.drop_changed_loop portRoom routeRoom slotRoom rule dev next self steps)
      ((S - steps.val) * dropChangedStepCost Kstill + (1 + queue.Queue.len.cost)) := by
  generalize hk : S - steps.val = k
  induction k using Nat.strong_induction_on generalizing next self steps with
  | _ k ih =>
    subst hk
    rw [router.Router.drop_changed_loop.eq_def]
    cases next with
    | none => dsimp only; exact Bounded.pure_le _ _
    | some place =>
      dsimp only
      refine Bounded.bind_tick_sub ?_ (by omega)
      refine Bounded.bind_sub (queue.Queue.len.bounded slotRoom self.queue)
        (fun i c hrun => ?_) (by omega)
      have hi : i.val ≤ S := hlen self i c hrun
      bound_ite
      · rename_i hlt
        obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next steps i (by scalar_tac)
        have hltS : steps.val < S := by scalar_tac
        have hstep : S - steps.val = (S - nxt.val) + 1 := by omega
        have IH : ∀ n1 s1, Bounded (router.Router.drop_changed_loop portRoom routeRoom slotRoom rule dev n1 s1 nxt)
            ((S - nxt.val) * dropChangedStepCost Kstill + (1 + queue.Queue.len.cost)) :=
          fun n1 s1 => ih _ (by omega) n1 s1 nxt rfl
        refine Bounded.bind_sub (queue.Queue.slot.bounded slotRoom self.queue place.at)
          (fun sl _ _ => ?_) (by
            rw [hstep, Nat.add_mul, Nat.one_mul]; unfold dropChangedStepCost; omega)
        refine Bounded.bind_sub (hstill self sl.origin sl.held)
          (fun b _ _ => ?_) (by
            rw [hstep, Nat.add_mul, Nat.one_mul]; unfold dropChangedStepCost; omega)
        refine Bounded.bind_sub (K₁ := router.Router.drop_for.cost + queue.Queue.after.cost)
          ?_ (fun pair _ _ => ?_) (by
            rw [hstep, Nat.add_mul, Nat.one_mul]; unfold dropChangedStepCost; omega)
        · cases b with
          | true =>
            simp only [↓reduceIte]
            exact Bounded.bind_sub (queue.Queue.after.bounded slotRoom self.queue place)
              (fun _ _ _ => Bounded.pure_le _ _) (by omega)
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte]
            exact Bounded.bind_sub (router.Router.drop_for.bounded portRoom routeRoom slotRoom rule dev
              self place table.End.Changed) (fun _ _ _ => Bounded.pure_le _ _) (by omega)
        · obtain ⟨self1, next1⟩ := pair
          refine Bounded.lift_known hnxt ?_
          exact (IH next1 self1).mono (by
            rw [hstep, Nat.add_mul, Nat.one_mul]; unfold dropChangedStepCost; omega)
      · exact Bounded.pure_le _ _

theorem router.Router.drop_changed.work_le {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (dev : fictionet_stack.device.Device D)
    (self : router.Router Ports Routes Slots R) {S Kstill : Nat}
    (hlen : ∀ s : router.Router Ports Routes Slots R, ∀ i c,
      (queue.Queue.len slotRoom s.queue).run = ok (i, c) → i.val ≤ S)
    (hstill : ∀ s : router.Router Ports Routes Slots R, ∀ orig held,
      Bounded (table.Table.still_finds portRoom routeRoom s.table orig held) Kstill) :
    Bounded (router.Router.drop_changed portRoom routeRoom slotRoom rule dev self)
      (1 + queue.Queue.impl.first.cost + S * dropChangedStepCost Kstill + (1 + queue.Queue.len.cost)) := by
  unfold router.Router.drop_changed
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub (queue.Queue.impl.first.bounded slotRoom self.queue)
    (fun next _ _ => ?_) (by omega)
  exact (router.Router.drop_changed_loop.work_le portRoom routeRoom slotRoom rule dev next self 0#usize
    hlen hstill).mono (by
    have h0 : (0#usize : Usize).val = 0 := rfl
    rw [h0, Nat.sub_zero]; omega)

/-- Steps for one round of `router.Router.make_room_loop`. -/
noncomputable abbrev makeRoomStepCost : Nat :=
  1 + queue.Queue.len.cost + queue.Queue.slot.cost + router.is_same.cost +
    router.Router.drop_for.cost + queue.Queue.take_free.cost + queue.Queue.after.cost

theorem router.Router.make_room_loop.work_le {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (dev : fictionet_stack.device.Device D)
    (next : Option queue.Place) (t : table.Table Ports Routes) (q : queue.Queue Slots)
    (t1 : R) (b : Bool) (o : Option Usize) (busiest : rules.Origin) (steps : Usize) {S : Nat}
    (hlen : ∀ i c, (queue.Queue.len slotRoom q).run = ok (i, c) → i.val ≤ S) :
    Bounded (router.Router.make_room_loop portRoom routeRoom slotRoom rule dev next t q t1 b o busiest steps)
      ((S - steps.val) * makeRoomStepCost + (1 + queue.Queue.len.cost)) := by
  generalize hk : S - steps.val = k
  induction k using Nat.strong_induction_on generalizing next steps with
  | _ k ih =>
    subst hk
    rw [router.Router.make_room_loop.eq_def]
    cases next with
    | none => dsimp only; exact Bounded.pure_le _ _
    | some place =>
      dsimp only
      refine Bounded.bind_tick_sub ?_ (by omega)
      refine Bounded.bind_sub (queue.Queue.len.bounded slotRoom q)
        (fun i c hrun => ?_) (by omega)
      have hi : i.val ≤ S := hlen i c hrun
      bound_ite
      · rename_i hlt
        obtain ⟨nxt, hnxt, hnxtv⟩ := Loop.loopIndex_next steps i (by scalar_tac)
        have hltS : steps.val < S := by scalar_tac
        have hstep : S - steps.val = (S - nxt.val) + 1 := by omega
        have IH : ∀ n1, Bounded (router.Router.make_room_loop portRoom routeRoom slotRoom rule dev
            n1 t q t1 b o busiest nxt)
            ((S - nxt.val) * makeRoomStepCost + (1 + queue.Queue.len.cost)) :=
          fun n1 => ih _ (by omega) n1 nxt rfl
        refine Bounded.bind_sub (queue.Queue.slot.bounded slotRoom q place.at)
          (fun sl _ _ => ?_) (by
            rw [hstep, Nat.add_mul, Nat.one_mul]; unfold makeRoomStepCost; omega)
        refine Bounded.bind_sub (router.is_same.bounded sl.origin busiest)
          (fun b1 _ _ => ?_) (by
            rw [hstep, Nat.add_mul, Nat.one_mul]; unfold makeRoomStepCost; omega)
        cases b1 with
        | true =>
          simp only [↓reduceIte]
          refine Bounded.bind_sub (router.Router.drop_for.bounded portRoom routeRoom slotRoom rule dev
            { table := t, queue := q, rule := t1, is_lent := b, read_by_net := o } place table.End.Full)
            (fun pair _ _ => ?_) (by
              rw [hstep, Nat.add_mul, Nat.one_mul]; unfold makeRoomStepCost; omega)
          obtain ⟨_, self'⟩ := pair
          exact Bounded.bind_sub (queue.Queue.take_free.bounded slotRoom self'.queue)
            (fun _ _ _ => Bounded.pure_le _ _) (by
              rw [hstep, Nat.add_mul, Nat.one_mul]; unfold makeRoomStepCost; omega)
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
          refine Bounded.bind_sub (queue.Queue.after.bounded slotRoom q place)
            (fun next1 _ _ => ?_) (by
              rw [hstep, Nat.add_mul, Nat.one_mul]; unfold makeRoomStepCost; omega)
          refine Bounded.lift_known hnxt ?_
          exact (IH next1).mono (by
            rw [hstep, Nat.add_mul, Nat.one_mul]; unfold makeRoomStepCost; omega)
      · exact Bounded.pure_le _ _

theorem router.Router.make_room.work_le {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (dev : fictionet_stack.device.Device D)
    (self : router.Router Ports Routes Slots R) («from» : rules.Origin) {S Kbusy : Nat}
    (hbusy : Bounded (table.Table.busiest portRoom routeRoom self.table «from») Kbusy)
    (hlen : ∀ q : queue.Queue Slots, ∀ i c, (queue.Queue.len slotRoom q).run = ok (i, c) → i.val ≤ S) :
    Bounded (router.Router.make_room portRoom routeRoom slotRoom rule dev self «from»)
      (1 + queue.Queue.take_free.cost + Kbusy + queue.Queue.impl.first.cost +
        S * makeRoomStepCost + (1 + queue.Queue.len.cost)) := by
  unfold router.Router.make_room
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub (queue.Queue.take_free.bounded slotRoom self.queue)
    (fun pair _ _ => ?_) (by omega)
  obtain ⟨o, q⟩ := pair
  cases o with
  | some _ => exact Bounded.pure_le _ _
  | none =>
    refine Bounded.bind_sub hbusy (fun busiest _ _ => ?_) (by omega)
    refine Bounded.bind_sub (queue.Queue.impl.first.bounded slotRoom q)
      (fun next _ _ => ?_) (by omega)
    have hloop : Bounded (router.Router.make_room_loop portRoom routeRoom slotRoom rule dev
        next self.table q self.rule self.is_lent self.read_by_net busiest 0#usize)
        (S * makeRoomStepCost + (1 + queue.Queue.len.cost)) := by
      simpa [show (0#usize : Usize).val = 0 from rfl] using
        router.Router.make_room_loop.work_le portRoom routeRoom slotRoom rule dev
          next self.table q self.rule self.is_lent self.read_by_net busiest 0#usize (hlen q)
    exact Bounded.bind_sub hloop (fun _ _ _ => Bounded.pure_le _ _) (by omega)

theorem router.Router.advance.work_le {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (dev : fictionet_stack.device.Device D)
    (self : router.Router Ports Routes Slots R) (now : fictionet_stack.time.Instant)
    {S Kexp Kstill : Nat}
    (hexp : ∀ t : table.Table Ports Routes, Bounded (table.Table.find_expiry portRoom routeRoom t) Kexp)
    (hlen : ∀ s : router.Router Ports Routes Slots R, ∀ i c,
      (queue.Queue.len slotRoom s.queue).run = ok (i, c) → i.val ≤ S)
    (hstill : ∀ s : router.Router Ports Routes Slots R, ∀ orig held,
      Bounded (table.Table.still_finds portRoom routeRoom s.table orig held) Kstill) :
    Bounded (router.Router.advance portRoom routeRoom slotRoom rule dev self now)
      (1 + table.Table.advance.cost + Kexp +
        (1 + queue.Queue.impl.first.cost + S * dropChangedStepCost Kstill + (1 + queue.Queue.len.cost))) := by
  unfold router.Router.advance
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub (table.Table.advance.bounded portRoom routeRoom self.table now)
    (fun pair _ _ => ?_) (by omega)
  obtain ⟨b, t⟩ := pair
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact Bounded.pure_le _ _
  | true =>
    simp only [↓reduceIte]
    refine Bounded.bind_sub (hexp t) (fun t1 _ _ => ?_) (by omega)
    exact (router.Router.drop_changed.work_le portRoom routeRoom slotRoom rule dev
      { self with table := t1 } hlen hstill).mono (by omega)

theorem router.Router.new.work_le {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (dev : fictionet_stack.device.Device D)
    (ports : Ports) (routes : Routes) (program : R) (slots : Slots)
    {P Ksound Kprep Kexp Kqnew : Nat}
    (hports : ∀ s, portRoom.all ports = ok s → s.length ≤ P)
    (hsound : ∀ sRoutes n, Bounded (table.are_sound sRoutes n) Ksound)
    (hprep : ∀ t : table.Table Ports Routes, Bounded (table.Table.prepare_routes portRoom routeRoom t) Kprep)
    (hexp : ∀ t : table.Table Ports Routes, Bounded (table.Table.find_expiry portRoom routeRoom t) Kexp)
    (hqnew : Bounded (queue.Queue.new slotRoom slots) Kqnew) :
    Bounded (router.Router.new portRoom routeRoom slotRoom rule dev ports routes program slots)
      (4 + Ksound + (1 + P * allFitStepCost) +
        fictionet_stack.Counted.time.Instant.from_micros.cost +
        fictionet_layer_ip.Counted.icmp.Limit.new.cost + Kprep + Kexp + Kqnew) := by
  unfold router.Router.new
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_storage_sub (fun s _ => ?_) (by omega)
  refine Bounded.bind_storage_sub (fun s1 hs1 => ?_) (by omega)
  have hps : s1.length ≤ P := hports s1 hs1
  refine Bounded.bind_sub (hsound s (Slice.len s1)) (fun r _ _ => ?_) (by omega)
  refine Bounded.bind_lift fun cf _ => ?_
  cases cf with
  | Break _ => exact (Bounded.lift _).mono (by omega)
  | Continue _ =>
    refine Bounded.bind_storage_sub (fun s2 _ => ?_) (by omega)
    dsimp only
    bound_ite
    · exact Bounded.pure_le _ _
    · have hfit : Bounded (router.all_fit s1 MTU) (1 + P * allFitStepCost) :=
        (router.all_fit.work_le s1 MTU).mono (by
          have := Nat.mul_le_mul_right allFitStepCost hps; omega)
      refine Bounded.bind_sub hfit (fun b _ _ => ?_) (by omega)
      cases b with
      | false =>
        simp only [Bool.false_eq_true, ↓reduceIte]
        exact Bounded.pure_le _ _
      | true =>
        simp only [↓reduceIte]
        refine Bounded.bind_sub (fictionet_stack.Counted.time.Instant.from_micros.bounded 0#i64)
          (fun _ _ _ => ?_) (by omega)
        refine Bounded.bind_sub fictionet_layer_ip.Counted.icmp.Limit.new.bounded
          (fun _ _ _ => ?_) (by omega)
        refine Bounded.bind_sub (hprep _) (fun built _ _ => ?_) (by omega)
        refine Bounded.bind_sub (hexp built) (fun _ _ _ => ?_) (by omega)
        exact Bounded.bind_sub hqnew (fun _ _ _ => Bounded.pure_le _ _) (by omega)

theorem router.Router.set_port.work_le {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (dev : fictionet_stack.device.Device D)
    (self : router.Router Ports Routes Slots R) (port : Usize) (new : interface.Port D)
    {S Kstill : Nat}
    (hlen : ∀ s : router.Router Ports Routes Slots R, ∀ i c,
      (queue.Queue.len slotRoom s.queue).run = ok (i, c) → i.val ≤ S)
    (hstill : ∀ s : router.Router Ports Routes Slots R, ∀ orig held,
      Bounded (table.Table.still_finds portRoom routeRoom s.table orig held) Kstill) :
    Bounded (router.Router.set_port portRoom routeRoom slotRoom rule dev self port new)
      (3 + router.fits.cost +
        (1 + queue.Queue.impl.first.cost + S * emptyStepCost + (1 + queue.Queue.len.cost)) +
        (1 + queue.Queue.impl.first.cost + S * dropChangedStepCost Kstill + (1 + queue.Queue.len.cost))) := by
  unfold router.Router.set_port
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_storage_sub (fun s _ => ?_) (by omega)
  dsimp only
  bound_ite
  · exact Bounded.pure_le _ _
  · refine Bounded.bind_sub (router.fits.bounded new MTU) (fun b _ _ => ?_) (by omega)
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact Bounded.pure_le _ _
    | true =>
      simp only [↓reduceIte]
      refine Bounded.bind_sub (router.Router.empty.work_le portRoom routeRoom slotRoom rule dev self port hlen)
        (fun self1 _ _ => ?_) (by omega)
      refine Bounded.bind_storage_sub (fun pair _ => ?_) (by omega)
      obtain ⟨s1, all_mut_back⟩ := pair
      refine Bounded.bind_lift fun _ _ => ?_
      refine Bounded.bind_lift fun s3 _ => ?_
      exact Bounded.bind_sub (router.Router.drop_changed.work_le portRoom routeRoom slotRoom rule dev
        { self1 with table := { self1.table with ports := all_mut_back s3 } } hlen hstill)
        (fun _ _ _ => Bounded.pure_le _ _) (by omega)

theorem router.Router.set_ip_addrs.work_le {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (dev : fictionet_stack.device.Device D)
    (self : router.Router Ports Routes Slots R) (port : Usize) (ipAddrs : Slice fictionet_core.addresses.Cidr)
    {S Kset Kstill : Nat}
    (hset : ∀ (used : interface.Used D) now, Bounded (interface.Used.set_ip_addrs used now ipAddrs) Kset)
    (hlen : ∀ s : router.Router Ports Routes Slots R, ∀ i c,
      (queue.Queue.len slotRoom s.queue).run = ok (i, c) → i.val ≤ S)
    (hstill : ∀ s : router.Router Ports Routes Slots R, ∀ orig held,
      Bounded (table.Table.still_finds portRoom routeRoom s.table orig held) Kstill) :
    Bounded (router.Router.set_ip_addrs portRoom routeRoom slotRoom rule dev self port ipAddrs)
      (1 + table.Table.now_ms.cost + table.Table.port_mut.cost + Kset +
        (1 + queue.Queue.impl.first.cost + S * dropChangedStepCost Kstill + (1 + queue.Queue.len.cost))) := by
  unfold router.Router.set_ip_addrs
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub (table.Table.now_ms.bounded portRoom routeRoom self.table)
    (fun now _ _ => ?_) (by omega)
  refine Bounded.bind_sub (table.Table.port_mut.bounded portRoom routeRoom self.table port)
    (fun pair _ _ => ?_) (by omega)
  obtain ⟨o, back⟩ := pair
  cases o with
  | none => exact Bounded.pure_le _ _
  | some used =>
    refine Bounded.bind_sub (hset used now) (fun res _ _ => ?_) (by omega)
    obtain ⟨b, used1⟩ := res
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact Bounded.pure_le _ _
    | true =>
      simp only [↓reduceIte]
      exact Bounded.bind_sub (router.Router.drop_changed.work_le portRoom routeRoom slotRoom rule dev
        { self with table := back (some used1) } hlen hstill)
        (fun _ _ _ => Bounded.pure_le _ _) (by omega)

theorem router.Router.set_routes.work_le {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (dev : fictionet_stack.device.Device D)
    (self : router.Router Ports Routes Slots R) (routes : Routes)
    {S Ksound Kprep Kexp Kstill : Nat}
    (hsound : ∀ sRoutes n, Bounded (table.are_sound sRoutes n) Ksound)
    (hprep : Bounded (table.Table.prepare_routes portRoom routeRoom { self.table with routes }) Kprep)
    (hexp : ∀ t : table.Table Ports Routes, Bounded (table.Table.find_expiry portRoom routeRoom t) Kexp)
    (hlen : ∀ s : router.Router Ports Routes Slots R, ∀ i c,
      (queue.Queue.len slotRoom s.queue).run = ok (i, c) → i.val ≤ S)
    (hstill : ∀ s : router.Router Ports Routes Slots R, ∀ orig held,
      Bounded (table.Table.still_finds portRoom routeRoom s.table orig held) Kstill) :
    Bounded (router.Router.set_routes portRoom routeRoom slotRoom rule dev self routes)
      (3 + Ksound + Kprep + Kexp +
        (1 + queue.Queue.impl.first.cost + S * dropChangedStepCost Kstill + (1 + queue.Queue.len.cost))) := by
  unfold router.Router.set_routes
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_storage_sub (fun s _ => ?_) (by omega)
  refine Bounded.bind_storage_sub (fun s1 _ => ?_) (by omega)
  refine Bounded.bind_sub (hsound s (Slice.len s1)) (fun r _ _ => ?_) (by omega)
  refine Bounded.bind_lift fun cf _ => ?_
  cases cf with
  | Break _ => exact Bounded.bind_lift fun _ _ => Bounded.pure_le _ _
  | Continue _ =>
    refine Bounded.bind_sub hprep (fun t0 _ _ => ?_) (by omega)
    refine Bounded.bind_sub (hexp t0) (fun t _ _ => ?_) (by omega)
    exact Bounded.bind_sub (router.Router.drop_changed.work_le portRoom routeRoom slotRoom rule dev
      { self with table := t } hlen hstill) (fun _ _ _ => Bounded.pure_le _ _) (by omega)

theorem router.Router.Insts.Fictionet_stackDeviceDevice.receive.work_le
    {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (dev : fictionet_stack.device.Device D)
    (self : router.Router Ports Routes Slots R) (now : fictionet_stack.time.Instant)
    {S Kadv : Nat}
    (hadv : ∀ s1, Bounded (router.Router.advance portRoom routeRoom slotRoom rule dev s1 now) Kadv)
    (hlen : ∀ s : router.Router Ports Routes Slots R, ∀ i c,
      (queue.Queue.len slotRoom s.queue).run = ok (i, c) → i.val ≤ S) :
    Bounded (router.Router.Insts.Fictionet_stackDeviceDevice.receive portRoom routeRoom slotRoom rule dev self now)
      (1 + router.Router.free_read.cost + Kadv +
        (1 + queue.Queue.impl.first.cost + S * firstForHostStepCost + (1 + queue.Queue.len.cost)) +
        queue.Queue.slot.cost + table.Table.one_goes.cost + queue.Queue.remove.cost +
        queue.Queue.slot.cost + memory.Slot.impl.octets.cost) := by
  unfold router.Router.Insts.Fictionet_stackDeviceDevice.receive
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub (router.Router.free_read.bounded portRoom routeRoom slotRoom rule dev _)
    (fun s1 _ _ => ?_) (by omega)
  refine Bounded.bind_sub (hadv s1) (fun s2 _ _ => ?_) (by omega)
  refine Bounded.bind_sub (host.Router.first_for_host.work_le portRoom routeRoom slotRoom rule dev s2 (hlen s2))
    (fun o _ _ => ?_) (by omega)
  cases o with
  | none => exact Bounded.pure_le _ _
  | some place =>
    refine Bounded.bind_sub (queue.Queue.slot.bounded slotRoom s2.queue place.at)
      (fun sl _ _ => ?_) (by omega)
    refine Bounded.bind_sub (table.Table.one_goes.bounded portRoom routeRoom s2.table sl.origin)
      (fun t _ _ => ?_) (by omega)
    refine Bounded.bind_sub (queue.Queue.remove.bounded slotRoom s2.queue place)
      (fun pair _ _ => ?_) (by omega)
    obtain ⟨_, q⟩ := pair
    refine Bounded.bind_sub (queue.Queue.slot.bounded slotRoom q place.at)
      (fun sl1 _ _ => ?_) (by omega)
    exact Bounded.bind_sub (memory.Slot.impl.octets.bounded sl1)
      (fun _ _ _ => Bounded.pure_le _ _) (by omega)

theorem router.Router.Insts.Fictionet_stackDeviceDevice.transmit.work_le
    {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (dev : fictionet_stack.device.Device D)
    (self : router.Router Ports Routes Slots R) (now : fictionet_stack.time.Instant) (len : Usize)
    {Kadv Kbusy : Nat}
    (hadv : Bounded (router.Router.advance portRoom routeRoom slotRoom rule dev self now) Kadv)
    (hbusy : ∀ s1 : router.Router Ports Routes Slots R, Bounded (table.Table.busiest portRoom routeRoom s1.table rules.Origin.Host) Kbusy) :
    Bounded (router.Router.Insts.Fictionet_stackDeviceDevice.transmit portRoom routeRoom slotRoom rule dev self now len)
      (1 + Kadv + queue.Queue.has_free.cost + Kbusy +
        queue.Queue.at_hand_mut.cost + memory.Slot.begin.cost + memory.Slot.room.cost) := by
  unfold router.Router.Insts.Fictionet_stackDeviceDevice.transmit
  refine Bounded.bind_tick_sub ?_ (by omega)
  refine Bounded.bind_sub hadv (fun s1 _ _ => ?_) (by omega)
  refine Bounded.bind_sub (queue.Queue.has_free.bounded slotRoom s1.queue) (fun b _ _ => ?_) (by omega)
  refine Bounded.bind_sub (K₁ := Kbusy) ?_ (fun hr _ _ => ?_) (by omega)
  · cases b with
    | true =>
      simp only [↓reduceIte]
      exact Bounded.pure_le _ _
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact Bounded.bind_sub (hbusy s1) (fun o _ _ => by cases o <;> exact Bounded.pure_le _ _) (by omega)
  bound_ite
  · refine Bounded.bind_sub (queue.Queue.at_hand_mut.bounded slotRoom s1.queue)
      (fun pair _ _ => ?_) (by omega)
    obtain ⟨slot, _⟩ := pair
    refine Bounded.bind_sub (memory.Slot.begin.bounded slot rules.Origin.Host s1.table.now)
      (fun slot1 _ _ => ?_) (by omega)
    exact Bounded.bind_sub (memory.Slot.room.bounded slot1 len)
      (fun _ _ _ => Bounded.pure_le _ _) (by omega)
  · exact Bounded.pure_le _ _

theorem router.Router.Insts.Fictionet_stackDeviceDevice.send.work_le
    {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (dev : fictionet_stack.device.Device D)
    (self : router.Router Ports Routes Slots R) {Kread Kpass : Nat}
    (hread : ∀ s, Bounded (header.read s) Kread)
    (hpass : ∀ q, Bounded (router.Router.pass portRoom routeRoom slotRoom rule dev
      { self with queue := q, is_lent := false } false) Kpass) :
    Bounded (router.Router.Insts.Fictionet_stackDeviceDevice.send portRoom routeRoom slotRoom rule dev self)
      (1 + queue.Queue.at_hand_mut.cost + memory.Slot.impl.octets.cost + Kread +
        memory.Slot.room.cost + Kpass) := by
  unfold router.Router.Insts.Fictionet_stackDeviceDevice.send
  refine Bounded.bind_tick_sub ?_ (by omega)
  cases self.is_lent with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact Bounded.pure_le _ _
  | true =>
    simp only [↓reduceIte]
    refine Bounded.bind_sub (queue.Queue.at_hand_mut.bounded slotRoom self.queue)
      (fun pair _ _ => ?_) (by omega)
    obtain ⟨slot, back⟩ := pair
    refine Bounded.bind_sub (memory.Slot.impl.octets.bounded slot) (fun s _ _ => ?_) (by omega)
    refine Bounded.bind_sub (hread s) (fun o _ _ => ?_) (by omega)
    cases o with
    | none => exact Bounded.pure_le _ _
    | some seen =>
      refine Bounded.bind_sub (memory.Slot.room.bounded slot (Slice.len seen.octets))
        (fun pr _ _ => ?_) (by omega)
      exact (hpass (back (pr.2 pr.1))).mono (by omega)

end fictionet_router.Counted
