import FictionetRouter.Groups.router_Router_set_rule_loop
import FictionetRouter.Groups.router_Router_empty_loop
import FictionetRouter.Groups.router_Router_make_room_loop
import FictionetRouter.Groups.router_Router_drop_changed_loop
import FictionetRouter.Groups.router_Router_end_waits_loop
import FictionetRouterCounted.router_Router_set_rule_loop
import RouterProofs.Effect.Router.Basic
import CoreProofs.Lemmas.Loop.For
import RouterAcceptance.Native

/-! # Queue-walking loops of `router::Router`

Totality and invariant preservation for `set_rule`, `empty`, `make_room`,
`drop_changed`, and `end_waits`, parameterized by a state invariant `Inv` and
place validity `Valid`. -/

open Aeneas Aeneas.Std Result fictionet_router

set_option autoImplicit false

namespace RouterProofs.Effect.Router

section Common

variable {Ports Routes Slots R D : Type} {MTU : Usize}
  (portRoom : room.Room Ports (interface.Port D))
  (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
  (slotRoom : room.Room Slots (memory.Slot MTU))
  (rule : rules.Rule R) (dev : fictionet_stack.device.Device D)

/-- Operations a queue-walking loop needs at every step. -/
structure QueueStepContract
    (Inv : router.Router Ports Routes Slots R → Prop)
    (Valid : router.Router Ports Routes Slots R → queue.Place → Prop)
    (n : Usize) : Prop where
  len : ∀ s, Inv s → queue.Queue.len slotRoom s.queue = ok n
  first : ∀ s, Inv s → ∃ next, queue.Queue.impl.first slotRoom s.queue = ok next ∧
    ∀ p, next = some p → Valid s p
  slot : ∀ s place, Inv s → Valid s place → ∃ sl, queue.Queue.slot slotRoom s.queue place.at = ok sl
  after : ∀ s place, Inv s → Valid s place → ∃ next, queue.Queue.after slotRoom s.queue place = ok next ∧
    ∀ p, next = some p → Valid s p
  drop_for : ∀ s place end_, Inv s → Valid s place →
    ∃ next s', router.Router.drop_for portRoom routeRoom slotRoom rule dev s place end_ = ok (next, s') ∧
      Inv s' ∧ ∀ p, next = some p → Valid s' p

theorem set_rule_loop_ok {Inv Valid n}
    (hc : QueueStepContract portRoom routeRoom slotRoom rule dev Inv Valid n)
    (next : Option queue.Place) (self : router.Router Ports Routes Slots R) (steps : Usize)
    (hinv : Inv self) (hnext : ∀ p, next = some p → Valid self p) :
    ∃ after, router.Router.set_rule_loop portRoom routeRoom slotRoom rule dev next self steps = ok after ∧
      Inv after := by
  generalize hk : n.val - steps.val = k
  induction k using Nat.strong_induction_on generalizing next self steps with
  | _ k ih =>
    subst hk
    rw [router.Router.set_rule_loop.eq_def]
    cases next with
    | none => exact ⟨self, rfl, hinv⟩
    | some place =>
      dsimp only
      rw [hc.len self hinv, Std.bind_ok]
      by_cases hlt : steps < n
      · rw [ite_eq_left hlt]
        obtain ⟨next1, self1, hdrop, hinv1, hnext1⟩ :=
          hc.drop_for self place table.End.Changed hinv (hnext place rfl)
        obtain ⟨steps1, hsteps1, hsteps1v⟩ := Loop.loopIndex_next steps n hlt
        obtain ⟨after, hih, hinvA⟩ := ih (n.val - steps1.val) (by scalar_tac) next1 self1 steps1 hinv1 hnext1 rfl
        exact ⟨after, by simp [hdrop, hsteps1, hih], hinvA⟩
      · rw [ite_eq_right hlt]
        exact ⟨self, rfl, hinv⟩

theorem set_rule_ok {Inv Valid n}
    (hc : QueueStepContract portRoom routeRoom slotRoom rule dev Inv Valid n)
    (self : router.Router Ports Routes Slots R) (newRule : R)
    (hinv : Inv self)
    (hrule : Inv { self with rule := newRule })
    (hvalid : ∀ p, Valid self p → Valid { self with rule := newRule } p) :
    ∃ after, router.Router.set_rule portRoom routeRoom slotRoom rule dev self newRule = ok after ∧
      Inv after := by
  unfold router.Router.set_rule
  obtain ⟨first, hfirst, hv⟩ := hc.first self hinv
  rw [hfirst, Std.bind_ok]
  exact set_rule_loop_ok portRoom routeRoom slotRoom rule dev hc first { self with rule := newRule } 0#usize
    hrule (fun p hp => hvalid p (hv p hp))

theorem empty_loop_ok {Inv Valid n}
    (hc : QueueStepContract portRoom routeRoom slotRoom rule dev Inv Valid n)
    (next : Option queue.Place) (self : router.Router Ports Routes Slots R) (port steps : Usize)
    (hinv : Inv self) (hnext : ∀ p, next = some p → Valid self p) :
    ∃ after, router.Router.empty_loop portRoom routeRoom slotRoom rule dev next self port steps = ok after ∧
      Inv after := by
  generalize hk : n.val - steps.val = k
  induction k using Nat.strong_induction_on generalizing next self steps with
  | _ k ih =>
    subst hk
    rw [router.Router.empty_loop.eq_def]
    cases next with
    | none => exact ⟨self, rfl, hinv⟩
    | some place =>
      dsimp only
      rw [hc.len self hinv, Std.bind_ok]
      by_cases hlt : steps < n
      · rw [ite_eq_left hlt]
        have hv : Valid self place := hnext place rfl
        obtain ⟨sl, hsl⟩ := hc.slot self place hinv hv
        obtain ⟨steps1, hsteps1, hsteps1v⟩ := Loop.loopIndex_next steps n hlt
        obtain ⟨b, hb⟩ : ∃ b, router.leaves_by sl.held.hop port = ok b := ⟨_, leaves_by_ok _ _⟩
        rw [hsl, Std.bind_ok, hb, Std.bind_ok]
        cases b with
        | true =>
          obtain ⟨next2, self2, hdrop, hinv2, hnext2⟩ := hc.drop_for self place table.End.Changed hinv hv
          obtain ⟨after, hih, hinvA⟩ := ih (n.val - steps1.val) (by scalar_tac) next2 self2 steps1 hinv2 hnext2 rfl
          exact ⟨after, by simp [hdrop, hsteps1, hih], hinvA⟩
        | false =>
          obtain ⟨b1, hb1⟩ : ∃ b1, router.is_same sl.origin (rules.Origin.Port port) = ok b1 := ⟨_, is_same_ok _ _⟩
          cases b1 with
          | true =>
            obtain ⟨next2, self2, hdrop, hinv2, hnext2⟩ := hc.drop_for self place table.End.Changed hinv hv
            obtain ⟨after, hih, hinvA⟩ := ih (n.val - steps1.val) (by scalar_tac) next2 self2 steps1 hinv2 hnext2 rfl
            exact ⟨after, by simp [hb1, hdrop, hsteps1, hih], hinvA⟩
          | false =>
            obtain ⟨next2, hafter, hnext2⟩ := hc.after self place hinv hv
            obtain ⟨after, hih, hinvA⟩ := ih (n.val - steps1.val) (by scalar_tac) next2 self steps1 hinv hnext2 rfl
            exact ⟨after, by simp [hb1, hafter, hsteps1, hih], hinvA⟩
      · rw [ite_eq_right hlt]
        exact ⟨self, rfl, hinv⟩

theorem empty_ok {Inv Valid n}
    (hc : QueueStepContract portRoom routeRoom slotRoom rule dev Inv Valid n)
    (self : router.Router Ports Routes Slots R) (port : Usize) (hinv : Inv self) :
    ∃ after, router.Router.empty portRoom routeRoom slotRoom rule dev self port = ok after ∧
      Inv after := by
  unfold router.Router.empty
  obtain ⟨first, hfirst, hv⟩ := hc.first self hinv
  rw [hfirst, Std.bind_ok]
  exact empty_loop_ok portRoom routeRoom slotRoom rule dev hc first self port 0#usize hinv hv

theorem drop_changed_loop_ok {Inv Valid n}
    (hc : QueueStepContract portRoom routeRoom slotRoom rule dev Inv Valid n)
    (hstill : ∀ s (sl : memory.Slot MTU), Inv s → ∃ b, table.Table.still_finds portRoom routeRoom s.table sl.origin sl.held = ok b)
    (next : Option queue.Place) (self : router.Router Ports Routes Slots R) (steps : Usize)
    (hinv : Inv self) (hnext : ∀ p, next = some p → Valid self p) :
    ∃ after, router.Router.drop_changed_loop portRoom routeRoom slotRoom rule dev next self steps = ok after ∧
      Inv after := by
  generalize hk : n.val - steps.val = k
  induction k using Nat.strong_induction_on generalizing next self steps with
  | _ k ih =>
    subst hk
    rw [router.Router.drop_changed_loop.eq_def]
    cases next with
    | none => exact ⟨self, rfl, hinv⟩
    | some place =>
      dsimp only
      rw [hc.len self hinv, Std.bind_ok]
      by_cases hlt : steps < n
      · rw [ite_eq_left hlt]
        have hv : Valid self place := hnext place rfl
        obtain ⟨sl, hsl⟩ := hc.slot self place hinv hv
        obtain ⟨b, hb⟩ := hstill self sl hinv
        obtain ⟨steps1, hsteps1, hsteps1v⟩ := Loop.loopIndex_next steps n hlt
        rw [hsl, Std.bind_ok, hb, Std.bind_ok]
        cases b with
        | true =>
          obtain ⟨next2, hafter, hnext2⟩ := hc.after self place hinv hv
          obtain ⟨after, hih, hinvA⟩ := ih (n.val - steps1.val) (by scalar_tac) next2 self steps1 hinv hnext2 rfl
          exact ⟨after, by simp [hafter, hsteps1, hih], hinvA⟩
        | false =>
          obtain ⟨next2, self2, hdrop, hinv2, hnext2⟩ := hc.drop_for self place table.End.Changed hinv hv
          obtain ⟨after, hih, hinvA⟩ := ih (n.val - steps1.val) (by scalar_tac) next2 self2 steps1 hinv2 hnext2 rfl
          exact ⟨after, by simp [hdrop, hsteps1, hih], hinvA⟩
      · rw [ite_eq_right hlt]
        exact ⟨self, rfl, hinv⟩

theorem drop_changed_ok {Inv Valid n}
    (hc : QueueStepContract portRoom routeRoom slotRoom rule dev Inv Valid n)
    (hstill : ∀ s (sl : memory.Slot MTU), Inv s → ∃ b, table.Table.still_finds portRoom routeRoom s.table sl.origin sl.held = ok b)
    (self : router.Router Ports Routes Slots R) (hinv : Inv self) :
    ∃ after, router.Router.drop_changed portRoom routeRoom slotRoom rule dev self = ok after ∧
      Inv after := by
  unfold router.Router.drop_changed
  obtain ⟨first, hfirst, hv⟩ := hc.first self hinv
  rw [hfirst, Std.bind_ok]
  exact drop_changed_loop_ok portRoom routeRoom slotRoom rule dev hc hstill first self 0#usize hinv hv

theorem make_room_loop_ok {Inv Valid n}
    (hc : QueueStepContract portRoom routeRoom slotRoom rule dev Inv Valid n)
    (htake : ∀ s, Inv s → ∃ o q', queue.Queue.take_free slotRoom s.queue = ok (o, q') ∧
      Inv { s with queue := q' })
    (next : Option queue.Place) (t : table.Table Ports Routes) (q : queue.Queue Slots)
    (t1 : R) (b : Bool) (o : Option Usize) (busiest : rules.Origin) (steps : Usize)
    (hinv : Inv { table := t, queue := q, rule := t1, is_lent := b, read_by_net := o })
    (hnext : ∀ p, next = some p → Valid { table := t, queue := q, rule := t1, is_lent := b, read_by_net := o } p) :
    ∃ res t' q' t1' b' o',
      router.Router.make_room_loop portRoom routeRoom slotRoom rule dev
        next t q t1 b o busiest steps = ok (res, t', q', t1', b', o') ∧
      Inv { table := t', queue := q', rule := t1', is_lent := b', read_by_net := o' } := by
  generalize hk : n.val - steps.val = k
  induction k using Nat.strong_induction_on generalizing next steps with
  | _ k ih =>
    subst hk
    rw [router.Router.make_room_loop.eq_def]
    cases next with
    | none => exact ⟨none, t, q, t1, b, o, rfl, hinv⟩
    | some place =>
      dsimp only
      let s0 : router.Router Ports Routes Slots R :=
        { table := t, queue := q, rule := t1, is_lent := b, read_by_net := o }
      have hlen : queue.Queue.len slotRoom q = ok n := hc.len s0 hinv
      rw [hlen, Std.bind_ok]
      by_cases hlt : steps < n
      · rw [ite_eq_left hlt]
        have hv : Valid s0 place := hnext place rfl
        obtain ⟨sl, hsl⟩ := hc.slot s0 place hinv hv
        obtain ⟨b1, hb1⟩ : ∃ b1, router.is_same sl.origin busiest = ok b1 := ⟨_, is_same_ok _ _⟩
        rw [hsl, Std.bind_ok, hb1, Std.bind_ok]
        cases b1 with
        | true =>
          obtain ⟨_, s1, hdrop, hinv1, _⟩ := hc.drop_for s0 place table.End.Full hinv hv
          obtain ⟨o1, q1, htake1, hinv2⟩ := htake s1 hinv1
          exact ⟨o1, s1.table, q1, s1.rule, s1.is_lent, s1.read_by_net, by simp [s0, hdrop, htake1], hinv2⟩
        | false =>
          obtain ⟨next1, hafter, hnext1⟩ := hc.after s0 place hinv hv
          obtain ⟨steps1, hsteps1, hsteps1v⟩ := Loop.loopIndex_next steps n hlt
          obtain ⟨res, t', q', t1', b', o', hih, hinv'⟩ :=
            ih (n.val - steps1.val) (by scalar_tac) next1 steps1 hnext1 rfl
          exact ⟨res, t', q', t1', b', o', by simp [s0, hafter, hsteps1, hih], hinv'⟩
      · rw [ite_eq_right hlt]
        exact ⟨none, t, q, t1, b, o, rfl, hinv⟩

theorem make_room_ok {Inv Valid n}
    (hc : QueueStepContract portRoom routeRoom slotRoom rule dev Inv Valid n)
    (htake : ∀ s, Inv s → ∃ o q', queue.Queue.take_free slotRoom s.queue = ok (o, q') ∧
      Inv { s with queue := q' })
    (hbusy : ∀ s from_, Inv s → ∃ b, table.Table.busiest portRoom routeRoom s.table from_ = ok b)
    (self : router.Router Ports Routes Slots R) («from» : rules.Origin) (hinv : Inv self) :
    ∃ res after, router.Router.make_room portRoom routeRoom slotRoom rule dev self «from» = ok (res, after) ∧
      Inv after := by
  unfold router.Router.make_room
  obtain ⟨o, q, htake0, hinv0⟩ := htake self hinv
  rw [htake0, Std.bind_ok]
  cases o with
  | some at_ => exact ⟨some at_, { self with queue := q }, by simp, hinv0⟩
  | none =>
    obtain ⟨busiest, hbusiest⟩ := hbusy { self with queue := q } «from» hinv0
    obtain ⟨first, hfirst, hfv⟩ := hc.first { self with queue := q } hinv0
    obtain ⟨res, t', q', t1', b', o', hloop, hinv'⟩ :=
      make_room_loop_ok portRoom routeRoom slotRoom rule dev hc htake first self.table q self.rule
        self.is_lent self.read_by_net busiest 0#usize hinv0 hfv
    exact ⟨res, { table := t', queue := q', rule := t1', is_lent := b', read_by_net := o' },
      by simp [hbusiest, hfirst, hloop], hinv'⟩

theorem end_waits_loop_ok {Inv Valid n}
    (hc : QueueStepContract portRoom routeRoom slotRoom rule dev Inv Valid n)
    (hleads : ∀ hop lost, ∃ b, table.leads_to hop lost = ok b)
    (hfail : ∀ s place wasAsked, Inv s → Valid s place →
      ∃ next s', router.Router.fail portRoom routeRoom slotRoom rule dev s place wasAsked = ok (next, s') ∧
        Inv s' ∧ ∀ p, next = some p → Valid s' p)
    (next : Option queue.Place) (self : router.Router Ports Routes Slots R)
    (port : Usize) (lost : fictionet_core.addresses.Address) (wasAsked : Bool) (steps : Usize)
    (hinv : Inv self) (hnext : ∀ p, next = some p → Valid self p) :
    ∃ after, router.Router.end_waits_loop portRoom routeRoom slotRoom rule dev
        next self port lost wasAsked steps = ok after ∧ Inv after := by
  generalize hk : n.val - steps.val = k
  induction k using Nat.strong_induction_on generalizing next self steps with
  | _ k ih =>
    subst hk
    rw [router.Router.end_waits_loop.eq_def]
    cases next with
    | none => exact ⟨self, rfl, hinv⟩
    | some place =>
      dsimp only
      rw [hc.len self hinv, Std.bind_ok]
      by_cases hlt : steps < n
      · rw [ite_eq_left hlt]
        have hv : Valid self place := hnext place rfl
        obtain ⟨sl, hsl⟩ := hc.slot self place hinv hv
        obtain ⟨steps1, hsteps1, hsteps1v⟩ := Loop.loopIndex_next steps n hlt
        obtain ⟨b, hb⟩ : ∃ b, router.leaves_by sl.held.hop port = ok b := ⟨_, leaves_by_ok _ _⟩
        rw [hsl, Std.bind_ok, hb, Std.bind_ok]
        cases hcond : (sl.held.is_asked && b) with
        | false =>
          obtain ⟨next2, hafter, hnext2⟩ := hc.after self place hinv hv
          obtain ⟨after, hih, hinvA⟩ := ih (n.val - steps1.val) (by scalar_tac) next2 self steps1 hinv hnext2 rfl
          exact ⟨after, by simp [hafter, hsteps1, hih], hinvA⟩
        | true =>
          obtain ⟨b1, hb1⟩ := hleads sl.held.hop lost
          cases b1 with
          | true =>
            obtain ⟨next2, self2, hfail2, hinv2, hnext2⟩ := hfail self place wasAsked hinv hv
            obtain ⟨after, hih, hinvA⟩ := ih (n.val - steps1.val) (by scalar_tac) next2 self2 steps1 hinv2 hnext2 rfl
            exact ⟨after, by simp [hb1, hfail2, hsteps1, hih], hinvA⟩
          | false =>
            obtain ⟨next2, hafter, hnext2⟩ := hc.after self place hinv hv
            obtain ⟨after, hih, hinvA⟩ := ih (n.val - steps1.val) (by scalar_tac) next2 self steps1 hinv hnext2 rfl
            exact ⟨after, by simp [hb1, hafter, hsteps1, hih], hinvA⟩
      · rw [ite_eq_right hlt]
        exact ⟨self, rfl, hinv⟩

theorem end_waits_ok {Inv Valid n}
    (hc : QueueStepContract portRoom routeRoom slotRoom rule dev Inv Valid n)
    (hmay : ∀ s port lost, Inv s →
      ∃ wa, router.Router.may_ask portRoom routeRoom slotRoom rule dev s port lost = ok wa)
    (hns : ∀ s port, Inv s →
      ∃ wa, router.Router.no_source6 portRoom routeRoom slotRoom rule dev s port = ok wa)
    (hleads : ∀ hop lost, ∃ b, table.leads_to hop lost = ok b)
    (hfail : ∀ s place wasAsked, Inv s → Valid s place →
      ∃ next s', router.Router.fail portRoom routeRoom slotRoom rule dev s place wasAsked = ok (next, s') ∧
        Inv s' ∧ ∀ p, next = some p → Valid s' p)
    (self : router.Router Ports Routes Slots R)
    (port : Usize) (lost : fictionet_core.addresses.Address)
    (reason : fictionet_interface_packets.UnreachableReason)
    (hinv : Inv self) :
    ∃ after, router.Router.end_waits portRoom routeRoom slotRoom rule dev
        self port lost reason = ok after ∧ Inv after := by
  unfold router.Router.end_waits
  obtain ⟨first, hfirst, hfv⟩ := hc.first self hinv
  cases reason with
  | NoAnswer =>
    obtain ⟨wa, hwa⟩ := hmay self port lost hinv
    obtain ⟨after, hloop, hinvA⟩ :=
      end_waits_loop_ok portRoom routeRoom slotRoom rule dev hc hleads hfail
        first self port lost wa 0#usize hinv hfv
    exact ⟨after, by simp only [hwa, Std.bind_ok, hfirst, hloop], hinvA⟩
  | NoSource =>
    obtain ⟨wa, hwa⟩ := hns self port hinv
    obtain ⟨after, hloop, hinvA⟩ :=
      end_waits_loop_ok portRoom routeRoom slotRoom rule dev hc hleads hfail
        first self port lost wa 0#usize hinv hfv
    exact ⟨after, by simp only [hwa, Std.bind_ok, hfirst, hloop], hinvA⟩
  | PlaceNeeded =>
    obtain ⟨after, hloop, hinvA⟩ :=
      end_waits_loop_ok portRoom routeRoom slotRoom rule dev hc hleads hfail
        first self port lost false 0#usize hinv hfv
    exact ⟨after, by simp only [Std.bind_ok, hfirst, hloop], hinvA⟩

end Common

section Alone

unseal Counted.C
attribute [local implicit_reducible] Counted.C

private theorem run_bind_of {α : Type _} {β : Type _} {m : Counted.C α} {k : α → Counted.C β}
    {a : α} {b : β} {c1 c2 : Nat}
    (hm : m.run = ok (a, c1)) (hk : (k a).run = ok (b, c2)) :
    (Counted.C.bind m k).run = ok (b, c1 + c2) := by
  simp only [Counted.C.run, Counted.C.bind] at hm hk ⊢
  rw [hm, Std.bind_ok, hk, Std.bind_ok]

private theorem drop_for_dev_eq {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (d1 d2 : fictionet_stack.device.Device D)
    (self : router.Router Ports Routes Slots R) (place : queue.Place) («end» : table.End) :
    Counted.router.Router.drop_for portRoom routeRoom slotRoom rule d1 self place «end» =
    Counted.router.Router.drop_for portRoom routeRoom slotRoom rule d2 self place «end» := by
  unfold Counted.router.Router.drop_for Counted.router.Router.drop_packet
  rfl

private theorem set_rule_loop_dev_run {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (d1 d2 : fictionet_stack.device.Device D) :
    ∀ next self steps,
      Counted.OkThen (Counted.router.Router.set_rule_loop portRoom routeRoom slotRoom rule d1 next self steps).run
        (fun p => (Counted.router.Router.set_rule_loop portRoom routeRoom slotRoom rule d2 next self steps).run = ok p) := by
  apply Counted.router.Router.set_rule_loop.fixpoint_induct
    (motive := fun f => ∀ next self steps,
      Counted.OkThen (f next self steps).run
        (fun p => (Counted.router.Router.set_rule_loop portRoom routeRoom slotRoom rule d2 next self steps).run = ok p))
  · (iterate 2 count_curry_admissible); repeat' (apply Lean.Order.admissible_pi; intro)
    apply Counted.okThen_run_func_admissible
  · intro rec ih next self steps
    rw [Counted.okThen_iff]
    intro ⟨r, c⟩ hp
    rw [Counted.router.Router.set_rule_loop.eq_def]
    cases next with
    | none =>
      try dsimp only at hp ⊢
      exact hp
    | some place =>
      dsimp only at hp ⊢
      obtain ⟨u, c0, c1, h0, h1, rfl⟩ := Counted.run_bind_inv_explicit hp
      obtain ⟨i, c2, c3, h2, h3, rfl⟩ := Counted.run_bind_inv_explicit h1
      refine run_bind_of h0 (run_bind_of h2 ?_)
      by_cases hlt : steps < i
      · rw [ite_eq_left hlt] at h3 ⊢
        obtain ⟨⟨next1, self1⟩, c4, c5, h4, h5, rfl⟩ := Counted.run_bind_inv_explicit h3
        try dsimp only at h5
        obtain ⟨steps1, c6, c7, h6, h7, rfl⟩ := Counted.run_bind_inv_explicit h5
        rw [drop_for_dev_eq portRoom routeRoom slotRoom rule d1 d2] at h4
        refine run_bind_of h4 ?_
        try dsimp only
        exact run_bind_of h6 ((Counted.okThen_iff _ _).mp (ih next1 self1 steps1) (r, c7) h7)
      · rw [ite_eq_right hlt] at h3 ⊢
        exact h3

theorem set_rule_alone {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port (RouterAccept.Recorded D)))
    (routeRoom : room.Room Routes RouterAccept.RouteBy)
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (self : router.Router Ports Routes Slots R) (newRule : R)
    {after : router.Router Ports Routes Slots R} {steps : Nat}
    (d0 : fictionet_stack.device.Device (RouterAccept.Recorded D))
    (h : (Counted.router.Router.set_rule portRoom routeRoom slotRoom rule d0 self newRule).run =
      ok (after, steps)) :
    RouterAccept.Alone (Counted.router.Router.set_rule portRoom routeRoom slotRoom rule · self newRule)
      after steps := by
  intro any
  unfold Counted.router.Router.set_rule at h ⊢
  obtain ⟨u, c0, c1, h0, h1, rfl⟩ := Counted.run_bind_inv_explicit h
  obtain ⟨next, c2, c3, h2, h3, rfl⟩ := Counted.run_bind_inv_explicit h1
  exact run_bind_of h0 (run_bind_of h2 ((Counted.okThen_iff _ _).mp
    (set_rule_loop_dev_run portRoom routeRoom slotRoom rule d0 any next _ 0#usize) (after, c3) h3))

end Alone

end RouterProofs.Effect.Router
