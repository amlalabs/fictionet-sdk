import FictionetRouter.Groups.router_Router_counts
import FictionetRouter.Groups.router_Router_device_mut
import FictionetRouter.Groups.router_Router_free_read
import FictionetRouter.Groups.router_Router_drop_packet
import FictionetRouter.Groups.router_Router_drop_for
import FictionetRouter.Groups.router_Router_Insts_Fictionet_stackDeviceDevice_capabilities
import FictionetRouter.Groups.router_Router_Insts_Fictionet_stackDeviceDevice_release
import FictionetRouterCounted.router_Router_counts
import FictionetRouterCounted.router_Router_device_mut
import FictionetRouterCounted.router_Router_Insts_Fictionet_stackDeviceDevice_release
import RouterAcceptance.Native

/-! # Non-looping methods of `router::Router`

Totality, frame properties, and device independence (`RouterAccept.Alone`) for
`counts`, `device_mut`, `free_read`, `drop_packet`, `drop_for`, `capabilities`,
and `release`. -/

open Aeneas Aeneas.Std Result fictionet_router

set_option autoImplicit false

namespace RouterProofs.Effect.Router

theorem counts_ok {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (dev : fictionet_stack.device.Device D)
    (self : router.Router Ports Routes Slots R) (port : Usize)
    {o : Option (interface.Used D)}
    (hport : table.Table.port portRoom routeRoom self.table port = ok o) :
    router.Router.counts portRoom routeRoom slotRoom rule dev self port =
      ok (o.map fun used => used.counts) := by
  unfold router.Router.counts
  rw [hport, Std.bind_ok]
  cases o <;> rfl

theorem counts_alone {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port (RouterAccept.Recorded D)))
    (routeRoom : room.Room Routes RouterAccept.RouteBy)
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (self : router.Router Ports Routes Slots R) (port : Usize)
    {res : Option Counts} {steps : Nat}
    (d0 : fictionet_stack.device.Device (RouterAccept.Recorded D))
    (h : (Counted.router.Router.counts portRoom routeRoom slotRoom rule d0 self port).run = ok (res, steps)) :
    RouterAccept.Alone (Counted.router.Router.counts portRoom routeRoom slotRoom rule · self port) res steps := by
  intro any
  unfold Counted.router.Router.counts at h ⊢
  exact h

theorem device_mut_ok {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (dev : fictionet_stack.device.Device D)
    (self : router.Router Ports Routes Slots R) (port : Usize)
    {o : Option (interface.Used D)}
    {back : Option (interface.Used D) → table.Table Ports Routes}
    (hport : table.Table.port_mut portRoom routeRoom self.table port = ok (o, back)) :
    ∃ rback, router.Router.device_mut portRoom routeRoom slotRoom rule dev self port =
      ok (o.map fun used => used.device, rback) ∧
      ∀ d : D, rback (o.map fun _ => d) =
        { self with table := back (o.map fun used => { used with device := d }) } := by
  unfold router.Router.device_mut
  rw [hport, Std.bind_ok]
  dsimp only
  cases o with
  | none => exact ⟨_, rfl, fun _ => rfl⟩
  | some used => exact ⟨_, rfl, fun _ => rfl⟩

theorem device_mut_alone {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port (RouterAccept.Recorded D)))
    (routeRoom : room.Room Routes RouterAccept.RouteBy)
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (self : router.Router Ports Routes Slots R) (port : Usize)
    {lent : Option (RouterAccept.Recorded D)}
    {back : Option (RouterAccept.Recorded D) → router.Router Ports Routes Slots R}
    {steps : Nat}
    (d0 : fictionet_stack.device.Device (RouterAccept.Recorded D))
    (h : (Counted.router.Router.device_mut portRoom routeRoom slotRoom rule d0 self port).run =
      ok ((lent, back), steps)) :
    RouterAccept.Alone (Counted.router.Router.device_mut portRoom routeRoom slotRoom rule · self port)
      (lent, back) steps := by
  intro any
  unfold Counted.router.Router.device_mut at h ⊢
  exact h

theorem capabilities_ok {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (dev : fictionet_stack.device.Device D)
    (self : router.Router Ports Routes Slots R) :
    router.Router.Insts.Fictionet_stackDeviceDevice.capabilities
      portRoom routeRoom slotRoom rule dev self =
      ok { medium := fictionet_stack.device.Medium.Ip, max_transmission_unit := MTU, loopback := false } :=
  rfl

theorem free_read_ok {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (dev : fictionet_stack.device.Device D)
    (self : router.Router Ports Routes Slots R)
    (hgive : ∀ at_, self.read_by_net = some at_ →
      ∃ q', queue.Queue.give_back slotRoom self.queue at_ = ok q') :
    ∃ q', router.Router.free_read portRoom routeRoom slotRoom rule dev self =
      ok { self with queue := q', read_by_net := none } ∧
      (self.read_by_net = none → q' = self.queue) ∧
      (∀ at_, self.read_by_net = some at_ → queue.Queue.give_back slotRoom self.queue at_ = ok q') := by
  unfold router.Router.free_read
  cases h : self.read_by_net with
  | none =>
    refine ⟨self.queue, ?_, fun _ => rfl, fun _ h' => by cases h'⟩
    cases self with
    | mk tbl q rl lent rb =>
      dsimp only at h
      subst h
      rfl
  | some at_ =>
    obtain ⟨q', hq'⟩ := hgive at_ h
    refine ⟨q', by simp [hq'], (fun h' => nomatch h'), fun _ h' => ?_⟩
    cases Option.some.inj h'
    exact hq'

theorem release_eq_free_read {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (dev : fictionet_stack.device.Device D)
    (self : router.Router Ports Routes Slots R) :
    router.Router.Insts.Fictionet_stackDeviceDevice.release
      portRoom routeRoom slotRoom rule dev self =
    router.Router.free_read portRoom routeRoom slotRoom rule dev self :=
  rfl

theorem release_ok {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (dev : fictionet_stack.device.Device D)
    (self : router.Router Ports Routes Slots R)
    (hgive : ∀ at_, self.read_by_net = some at_ →
      ∃ q', queue.Queue.give_back slotRoom self.queue at_ = ok q') :
    ∃ q', router.Router.Insts.Fictionet_stackDeviceDevice.release
      portRoom routeRoom slotRoom rule dev self =
      ok { self with queue := q', read_by_net := none } := by
  unfold router.Router.Insts.Fictionet_stackDeviceDevice.release
  obtain ⟨q', hq', _, _⟩ := free_read_ok portRoom routeRoom slotRoom rule dev self hgive
  exact ⟨q', hq'⟩

theorem release_alone {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port (RouterAccept.Recorded D)))
    (routeRoom : room.Room Routes RouterAccept.RouteBy)
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (self : router.Router Ports Routes Slots R)
    {after : router.Router Ports Routes Slots R} {steps : Nat}
    (d0 : fictionet_stack.device.Device (RouterAccept.Recorded D))
    (h : (Counted.router.Router.Insts.Fictionet_stackDeviceDevice.release
      portRoom routeRoom slotRoom rule d0 self).run = ok (after, steps)) :
    RouterAccept.Alone (Counted.router.Router.Insts.Fictionet_stackDeviceDevice.release
      portRoom routeRoom slotRoom rule · self) after steps := by
  intro any
  unfold Counted.router.Router.Insts.Fictionet_stackDeviceDevice.release Counted.router.Router.free_read at h ⊢
  exact h

theorem drop_packet_ok {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (dev : fictionet_stack.device.Device D)
    (self : router.Router Ports Routes Slots R) (place : queue.Place)
    {s : memory.Slot MTU} {t : table.Table Ports Routes}
    {next : Option queue.Place} {q q1 : queue.Queue Slots}
    (hslot : queue.Queue.slot slotRoom self.queue place.at = ok s)
    (hgoes : table.Table.one_goes portRoom routeRoom self.table s.origin = ok t)
    (hrem : queue.Queue.remove slotRoom self.queue place = ok (next, q))
    (hgive : queue.Queue.give_back slotRoom q place.at = ok q1) :
    router.Router.drop_packet portRoom routeRoom slotRoom rule dev self place =
      ok (next, { self with table := t, queue := q1 }) := by
  unfold router.Router.drop_packet
  simp [hslot, hgoes, hrem, hgive]

theorem drop_for_ok {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port D))
    (routeRoom : room.Room Routes (Usize × fictionet_net.iface.types.Route))
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (dev : fictionet_stack.device.Device D)
    (self : router.Router Ports Routes Slots R) (place : queue.Place) («end» : table.End)
    {s : memory.Slot MTU}
    (hslot : queue.Queue.slot slotRoom self.queue place.at = ok s)
    (hcount : s.held.is_made = false → ∃ t0, table.Table.count portRoom routeRoom self.table s.origin «end» = ok t0)
    (hdrop : ∀ t0,
      (s.held.is_made = true → t0 = self.table) →
      (s.held.is_made = false → table.Table.count portRoom routeRoom self.table s.origin «end» = ok t0) →
      ∃ next self', router.Router.drop_packet portRoom routeRoom slotRoom rule dev { self with table := t0 } place =
        ok (next, self')) :
    ∃ next self', router.Router.drop_for portRoom routeRoom slotRoom rule dev self place «end» =
      ok (next, self') := by
  unfold router.Router.drop_for
  rw [hslot, Std.bind_ok]
  cases hmade : s.held.is_made with
  | true =>
    simp only [↓reduceIte, Std.bind_ok]
    exact hdrop self.table (fun _ => rfl) (fun h => Bool.noConfusion (hmade.symm.trans h))
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    obtain ⟨t0, ht0⟩ := hcount hmade
    rw [ht0, Std.bind_ok]
    exact hdrop t0 (fun h => Bool.noConfusion (hmade.symm.trans h)) (fun _ => ht0)

end RouterProofs.Effect.Router
