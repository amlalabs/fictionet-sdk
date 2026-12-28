import FictionetRouter.Groups.router_Router_Insts_Fictionet_stackDeviceDevice_receive
import FictionetRouter.Groups.router_Router_Insts_Fictionet_stackDeviceDevice_transmit
import FictionetRouter.Groups.router_Router_Insts_Fictionet_stackDeviceDevice_send
import Library

/-! # Host `Device` methods of `router::Router`

Totality for `receive`, `transmit`, and `send` (with `release` and
`capabilities` in `Simple.lean`). -/

open Aeneas Aeneas.Std Result fictionet_router

set_option autoImplicit false

namespace RouterProofs.Effect.Router

section HostDevice

variable {Ports Routes Slots R D : Type} {MTU : Usize}
  (portRoom : room.Room Ports (interface.Port D))
  (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
  (slotRoom : room.Room Slots (memory.Slot MTU))
  (rule : rules.Rule R) (dev : fictionet_stack.device.Device D)

theorem receive_ok (self : router.Router Ports Routes Slots R) (now : fictionet_stack.time.Instant)
    (hfree : ∃ s1, router.Router.free_read portRoom routeRoom slotRoom rule dev
      { self with table := { self.table with has_net := true } } = ok s1)
    (hadv : ∀ s1, ∃ s2, router.Router.advance portRoom routeRoom slotRoom rule dev s1 now = ok s2)
    (hfirst : ∀ s2, ∃ o, host.Router.first_for_host portRoom routeRoom slotRoom rule dev s2 = ok o)
    (htake : ∀ s2 place,
      host.Router.first_for_host portRoom routeRoom slotRoom rule dev s2 = ok (some place) →
      ∃ sl t q sl1 octs,
        queue.Queue.slot slotRoom s2.queue place.at = ok sl ∧
        table.Table.one_goes portRoom routeRoom s2.table sl.origin = ok t ∧
        (∃ next, queue.Queue.remove slotRoom s2.queue place = ok (next, q)) ∧
        queue.Queue.slot slotRoom q place.at = ok sl1 ∧
        memory.Slot.impl.octets sl1 = ok octs) :
    ∃ pkt after, router.Router.Insts.Fictionet_stackDeviceDevice.receive
      portRoom routeRoom slotRoom rule dev self now = ok (pkt, after) := by
  unfold router.Router.Insts.Fictionet_stackDeviceDevice.receive
  obtain ⟨s1, hs1⟩ := hfree
  obtain ⟨s2, hs2⟩ := hadv s1
  obtain ⟨o, ho⟩ := hfirst s2
  simp only [hs1, hs2, ho, Std.bind_ok]
  cases o with
  | none => exact ⟨none, s2, rfl⟩
  | some place =>
    obtain ⟨sl, t, q, sl1, octs, hsl, ht, ⟨next, hrem⟩, hsl1, hocts⟩ := htake s2 place ho
    exact ⟨some octs, { s2 with table := t, queue := q, read_by_net := some place.at }, by
      simp [hsl, ht, hrem, hsl1, hocts]⟩

theorem transmit_ok (self : router.Router Ports Routes Slots R)
    (now : fictionet_stack.time.Instant) (len : Usize)
    (hadv : ∃ s1, router.Router.advance portRoom routeRoom slotRoom rule dev self now = ok s1)
    (hfree : ∀ s1 : router.Router Ports Routes Slots R, ∃ b, queue.Queue.has_free slotRoom s1.queue = ok b)
    (hbusy : ∀ s1 : router.Router Ports Routes Slots R, ∃ o, table.Table.busiest portRoom routeRoom s1.table rules.Origin.Host = ok o)
    (hhand : ∀ s1 : router.Router Ports Routes Slots R, len.val ≤ MTU.val →
      ∃ slot back1 slot1 s back2,
        queue.Queue.at_hand_mut slotRoom s1.queue = ok (slot, back1) ∧
        memory.Slot.begin slot rules.Origin.Host s1.table.now = ok slot1 ∧
        memory.Slot.room slot1 len = ok (s, back2) ∧
        s.len = len) :
    ∃ lent back,
      router.Router.Insts.Fictionet_stackDeviceDevice.transmit
        portRoom routeRoom slotRoom rule dev self now len = ok (lent, back) ∧
      ∀ s, lent = some s → s.len = len := by
  unfold router.Router.Insts.Fictionet_stackDeviceDevice.transmit
  obtain ⟨s1, hs1⟩ := hadv
  obtain ⟨bf, hbf⟩ := hfree s1
  rw [hs1, Std.bind_ok, hbf, Std.bind_ok]
  have htail : ∀ hr : Bool,
      ∃ lent back,
        (if (hr && decide (len <= MTU)) = true then do
            let (slot, at_hand_mut_back) ← queue.Queue.at_hand_mut slotRoom s1.queue
            let slot1 ← memory.Slot.begin slot rules.Origin.Host s1.table.now
            let (s, room_back) ← memory.Slot.room slot1 len
            let back := fun o =>
              let s1' := match o with | some s2 => s2 | _ => s
              let slot2 := room_back s1'
              let q := at_hand_mut_back slot2
              { s1 with queue := q, is_lent := hr && decide (len <= MTU) }
            ok (some s, back)
          else
            let back := fun _ => { s1 with is_lent := hr && decide (len <= MTU) }
            ok (none, back)) = ok (lent, back) ∧
        ∀ s, lent = some s → s.len = len := by
    intro hr
    by_cases hcond : (hr && decide (len <= MTU)) = true
    · rw [ite_eq_left hcond]
      have hle : len.val ≤ MTU.val := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        scalar_tac
      obtain ⟨slot, back1, slot1, s, back2, hmut, hbeg, hroom, hslen⟩ := hhand s1 hle
      refine ⟨some s, _, by simp only [hmut, hbeg, hroom, Std.bind_ok, Std.uncurry_apply_pair]; rfl, fun s' hs' => ?_⟩
      cases hs'; exact hslen
    · rw [ite_eq_right hcond]
      exact ⟨none, _, rfl, fun _ h => by cases h⟩
  cases bf with
  | true =>
    simp only [↓reduceIte, Std.bind_ok]
    exact htail true
  | false =>
    obtain ⟨o, ho⟩ := hbusy s1
    cases o with
    | Host =>
      simp only [Bool.false_eq_true, ↓reduceIte, ho, Std.bind_ok]
      exact htail false
    | Port _ =>
      simp only [Bool.false_eq_true, ↓reduceIte, ho, Std.bind_ok]
      exact htail true

theorem send_ok (self : router.Router Ports Routes Slots R)
    (hhand : self.is_lent = true →
      ∃ slot back s o,
        queue.Queue.at_hand_mut slotRoom self.queue = ok (slot, back) ∧
        memory.Slot.impl.octets slot = ok s ∧
        header.read s = ok o ∧
        (∀ seen, o = some seen →
          ∃ s2 rback after,
            memory.Slot.room slot (Slice.len seen.octets) = ok (s2, rback) ∧
            router.Router.pass portRoom routeRoom slotRoom rule dev
              { self with queue := back (rback s2), is_lent := false } false = ok after)) :
    ∃ after, router.Router.Insts.Fictionet_stackDeviceDevice.send
      portRoom routeRoom slotRoom rule dev self = ok after := by
  unfold router.Router.Insts.Fictionet_stackDeviceDevice.send
  cases hlent : self.is_lent with
  | false => exact ⟨self, rfl⟩
  | true =>
    obtain ⟨slot, back, s, o, hmut, hoct, hread, hsome⟩ := hhand hlent
    cases ho : o with
    | none => exact ⟨{ self with queue := back slot, is_lent := false }, by simp [hmut, hoct, hread, ho]⟩
    | some seen =>
      obtain ⟨s2, rback, after, hroom, hp⟩ := hsome seen ho
      exact ⟨after, by simp [hmut, hoct, hread, ho, hroom, hp]⟩

theorem receive_post (self : router.Router Ports Routes Slots R) (now : fictionet_stack.time.Instant)
    {pkt : Option (Slice U8)} {after : router.Router Ports Routes Slots R}
    (h : router.Router.Insts.Fictionet_stackDeviceDevice.receive
      portRoom routeRoom slotRoom rule dev self now = ok (pkt, after)) :
    ∃ s1 s2 o,
      router.Router.free_read portRoom routeRoom slotRoom rule dev
        { self with table := { self.table with has_net := true } } = ok s1 ∧
      router.Router.advance portRoom routeRoom slotRoom rule dev s1 now = ok s2 ∧
      host.Router.first_for_host portRoom routeRoom slotRoom rule dev s2 = ok o ∧
      (o = none → pkt = none ∧ after = s2) ∧
      (∀ place, o = some place →
        ∃ sl t q next sl1 octs,
          queue.Queue.slot slotRoom s2.queue place.at = ok sl ∧
          table.Table.one_goes portRoom routeRoom s2.table sl.origin = ok t ∧
          queue.Queue.remove slotRoom s2.queue place = ok (next, q) ∧
          queue.Queue.slot slotRoom q place.at = ok sl1 ∧
          memory.Slot.impl.octets sl1 = ok octs ∧
          pkt = some octs ∧
          after = { s2 with table := t, queue := q, read_by_net := some place.at }) := by
  unfold router.Router.Insts.Fictionet_stackDeviceDevice.receive at h
  obtain ⟨s1, hs1, h1⟩ := Library.bind_ok_inv h
  obtain ⟨s2, hs2, h2⟩ := Library.bind_ok_inv h1
  obtain ⟨o, ho, h3⟩ := Library.bind_ok_inv h2
  refine ⟨s1, s2, o, hs1, hs2, ho, ?_, ?_⟩
  · intro hone
    rw [hone] at h3
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj h3)
    exact ⟨rfl, rfl⟩
  · intro place hsome
    rw [hsome] at h3
    obtain ⟨sl, hsl, h4⟩ := Library.bind_ok_inv h3
    obtain ⟨t, ht, h5⟩ := Library.bind_ok_inv h4
    obtain ⟨⟨next, q⟩, hrem, h6⟩ := Library.bind_ok_inv h5
    obtain ⟨sl1, hsl1, h7⟩ := Library.bind_ok_inv h6
    obtain ⟨octs, hocts, h8⟩ := Library.bind_ok_inv h7
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj h8)
    exact ⟨sl, t, q, next, sl1, octs, hsl, ht, hrem, hsl1, hocts, rfl, rfl⟩

theorem transmit_post (self : router.Router Ports Routes Slots R)
    (now : fictionet_stack.time.Instant) (len : Usize)
    {lent : Option (Slice U8)} {back : Option (Slice U8) → router.Router Ports Routes Slots R}
    (h : router.Router.Insts.Fictionet_stackDeviceDevice.transmit
      portRoom routeRoom slotRoom rule dev self now len = ok (lent, back)) :
    ∃ s1,
      router.Router.advance portRoom routeRoom slotRoom rule dev self now = ok s1 ∧
      (lent = none → ∀ o, back o = { s1 with is_lent := false }) ∧
      (∀ s, lent = some s →
        len.val ≤ MTU.val ∧
        ∃ slot qback slot1 rback,
          queue.Queue.at_hand_mut slotRoom s1.queue = ok (slot, qback) ∧
          memory.Slot.begin slot rules.Origin.Host s1.table.now = ok slot1 ∧
          memory.Slot.room slot1 len = ok (s, rback) ∧
          ∀ o, back o = { s1 with queue := qback (rback (o.getD s)), is_lent := true }) := by
  unfold router.Router.Insts.Fictionet_stackDeviceDevice.transmit at h
  obtain ⟨s1, hs1, h1⟩ := Library.bind_ok_inv h
  obtain ⟨_, _, h2⟩ := Library.bind_ok_inv h1
  obtain ⟨hr, _, h3⟩ := Library.bind_ok_inv h2
  refine ⟨s1, hs1, ?_, ?_⟩
  · intro hlent
    split at h3
    · obtain ⟨⟨slot, qback⟩, _, h4⟩ := Library.bind_ok_inv h3
      obtain ⟨slot1, _, h5⟩ := Library.bind_ok_inv h4
      obtain ⟨⟨s, rback⟩, _, h6⟩ := Library.bind_ok_inv h5
      obtain ⟨heq, _⟩ := Prod.mk.inj (Library.ok_inj h6)
      rw [hlent] at heq
      cases heq
    · rename_i hcond
      have hfalse : (hr && decide (len <= MTU)) = false := by
        cases hc : (hr && decide (len <= MTU)) with
        | false => rfl
        | true => exact (hcond hc).elim
      obtain ⟨_, hbackEq⟩ := Prod.mk.inj (Library.ok_inj h3)
      intro o
      rw [← hbackEq]
      simp only [hfalse]
  · intro s hlent
    split at h3
    · rename_i hcond
      have hle : len.val ≤ MTU.val := by
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        scalar_tac
      obtain ⟨⟨slot, qback⟩, hqmut, h4⟩ := Library.bind_ok_inv h3
      obtain ⟨slot1, hbeg, h5⟩ := Library.bind_ok_inv h4
      obtain ⟨⟨s', rback⟩, hroom, h6⟩ := Library.bind_ok_inv h5
      obtain ⟨heq, hbackEq⟩ := Prod.mk.inj (Library.ok_inj h6)
      rw [hlent] at heq
      obtain rfl := Option.some.inj heq
      refine ⟨hle, slot, qback, slot1, rback, hqmut, hbeg, hroom, fun o => ?_⟩
      rw [← hbackEq]
      cases o <;> simp only [hcond, Option.getD_none, Option.getD_some]
    · obtain ⟨heq, _⟩ := Prod.mk.inj (Library.ok_inj h3)
      rw [hlent] at heq
      cases heq

theorem send_post (self : router.Router Ports Routes Slots R)
    {after : router.Router Ports Routes Slots R}
    (h : router.Router.Insts.Fictionet_stackDeviceDevice.send
      portRoom routeRoom slotRoom rule dev self = ok after) :
    (self.is_lent = false → after = self) ∧
    (self.is_lent = true →
      ∃ slot back s o,
        queue.Queue.at_hand_mut slotRoom self.queue = ok (slot, back) ∧
        memory.Slot.impl.octets slot = ok s ∧
        header.read s = ok o ∧
        (o = none → after = { self with queue := back slot, is_lent := false }) ∧
        (∀ seen, o = some seen →
          ∃ s2 rback,
            memory.Slot.room slot (Slice.len seen.octets) = ok (s2, rback) ∧
            router.Router.pass portRoom routeRoom slotRoom rule dev
              { self with queue := back (rback s2), is_lent := false } false = ok after)) := by
  unfold router.Router.Insts.Fictionet_stackDeviceDevice.send at h
  refine ⟨?_, ?_⟩
  · intro hf
    rw [hf] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    exact (Library.ok_inj h).symm
  · intro ht
    rw [ht] at h
    simp only [↓reduceIte] at h
    obtain ⟨⟨slot, back⟩, hmut, h1⟩ := Library.bind_ok_inv h
    obtain ⟨s, hs, h2⟩ := Library.bind_ok_inv h1
    obtain ⟨o, ho, h3⟩ := Library.bind_ok_inv h2
    refine ⟨slot, back, s, o, hmut, hs, ho, ?_, ?_⟩
    · intro hone
      rw [hone] at h3
      exact (Library.ok_inj h3).symm
    · intro seen hsome
      rw [hsome] at h3
      obtain ⟨⟨s2, rback⟩, hroom, h4⟩ := Library.bind_ok_inv h3
      exact ⟨s2, rback, hroom, h4⟩

end HostDevice

end RouterProofs.Effect.Router
