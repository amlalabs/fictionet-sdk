import FictionetRouter.Groups.host_Router_first_for_host_loop
import FictionetRouterCounted.host_Router_first_for_host_loop
import CoreProofs.Lemmas.Loop.For
import RouterAcceptance.Native

/-! # Totality and postcondition of `host::Router::first_for_host`

`first_for_host_loop` walks at most `queue.len()` waiting places and returns
either `none` or a waiting place whose slot carries `Hop.Host`. -/

open Aeneas Aeneas.Std Result fictionet_router

set_option autoImplicit false

namespace RouterProofs.Effect.Host

/-- What `first_for_host` needs from `Queue` to walk its waiting list safely. -/
structure QueueWalkOk {Slots : Type} {MTU : Usize}
    (slotRoom : room.Room Slots (memory.Slot MTU)) (q : queue.Queue Slots)
    (Valid : queue.Place → Prop) (n : Usize) : Prop where
  len : queue.Queue.len slotRoom q = ok n
  slot : ∀ place, Valid place → ∃ s, queue.Queue.slot slotRoom q place.at = ok s
  after : ∀ place, Valid place → ∃ next, queue.Queue.after slotRoom q place = ok next ∧
    ∀ p, next = some p → Valid p

theorem first_for_host_loop_ok {Slots : Type} {MTU : Usize}
    (slotRoom : room.Room Slots (memory.Slot MTU)) (q : queue.Queue Slots)
    (Valid : queue.Place → Prop) (n : Usize) (hw : QueueWalkOk slotRoom q Valid n)
    (next : Option queue.Place) (steps : Usize)
    (hnext : ∀ p, next = some p → Valid p) :
    ∃ res, host.Router.first_for_host_loop slotRoom next q steps = ok res ∧
      ∀ p, res = some p → Valid p ∧ ∃ s, queue.Queue.slot slotRoom q p.at = ok s ∧
        s.held.hop = rules.Hop.Host := by
  generalize hk : n.val - steps.val = k
  induction k using Nat.strong_induction_on generalizing next steps with
  | _ k ih =>
    subst hk
    rw [host.Router.first_for_host_loop.eq_def]
    cases next with
    | none => exact ⟨none, rfl, fun _ h => by cases h⟩
    | some place =>
      dsimp only
      rw [hw.len, Std.bind_ok]
      by_cases hlt : steps < n
      · rw [ite_eq_left hlt]
        have hvalid : Valid place := hnext place rfl
        obtain ⟨s, hs⟩ := hw.slot place hvalid
        rw [hs, Std.bind_ok]
        cases hhop : s.held.hop with
        | Host =>
          exact ⟨some place, by simp, fun p hp => by
            cases hp
            exact ⟨hvalid, s, hs, hhop⟩⟩
        | Port _ _ =>
          obtain ⟨next1, hnext1, hvalid1⟩ := hw.after place hvalid
          obtain ⟨steps1, hsteps1, hsteps1v⟩ := Loop.loopIndex_next steps n hlt
          simp only [Std.bind_ok, Bool.false_eq_true, ↓reduceIte, hnext1, hsteps1]
          exact ih (n.val - steps1.val) (by scalar_tac) next1 steps1 hvalid1 rfl
      · rw [ite_eq_right hlt]
        exact ⟨none, rfl, fun _ h => by cases h⟩

theorem first_for_host_ok {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (dev : fictionet_stack.device.Device D)
    (self : router.Router Ports Routes Slots R)
    (Valid : queue.Place → Prop) (n : Usize)
    (hw : QueueWalkOk slotRoom self.queue Valid n)
    (hfirst : ∃ first, queue.Queue.impl.first slotRoom self.queue = ok first ∧
      ∀ p, first = some p → Valid p) :
    ∃ res, host.Router.first_for_host portRoom routeRoom slotRoom rule dev self = ok res ∧
      ∀ p, res = some p → Valid p ∧ ∃ s, queue.Queue.slot slotRoom self.queue p.at = ok s ∧
        s.held.hop = rules.Hop.Host := by
  unfold host.Router.first_for_host
  obtain ⟨first, hfirst, hvalid⟩ := hfirst
  rw [hfirst, Std.bind_ok]
  exact first_for_host_loop_ok slotRoom self.queue Valid n hw first 0#usize hvalid

/-- Any `some p` returned by `first_for_host` satisfies any walk-closed place
predicate `Valid` (such as `PlaceIn`) and points to a `Hop.Host` slot. -/
theorem first_for_host_post {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (dev : fictionet_stack.device.Device D)
    (self : router.Router Ports Routes Slots R)
    (Valid : queue.Place → Prop) (n : Usize)
    (hw : QueueWalkOk slotRoom self.queue Valid n)
    (hfirst : ∃ first, queue.Queue.impl.first slotRoom self.queue = ok first ∧
      ∀ p, first = some p → Valid p)
    {p : queue.Place}
    (h : host.Router.first_for_host portRoom routeRoom slotRoom rule dev self = ok (some p)) :
    Valid p ∧ ∃ s, queue.Queue.slot slotRoom self.queue p.at = ok s ∧
      s.held.hop = rules.Hop.Host := by
  obtain ⟨res, hres, hpost⟩ := first_for_host_ok portRoom routeRoom slotRoom rule dev self Valid n hw hfirst
  have heq : res = some p := Library.ok_inj (hres.symm.trans h)
  exact hpost p heq

theorem first_for_host_alone {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port (RouterAccept.Recorded D)))
    (routeRoom : room.Room Routes RouterAccept.RouteBy)
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (self : router.Router Ports Routes Slots R)
    {res : Option queue.Place} {steps : Nat}
    (d0 : fictionet_stack.device.Device (RouterAccept.Recorded D))
    (h : (Counted.host.Router.first_for_host portRoom routeRoom slotRoom rule d0 self).run = ok (res, steps)) :
    RouterAccept.Alone (Counted.host.Router.first_for_host portRoom routeRoom slotRoom rule · self) res steps := by
  intro any
  unfold Counted.host.Router.first_for_host at h ⊢
  exact h

end RouterProofs.Effect.Host
