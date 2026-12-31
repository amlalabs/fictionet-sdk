import FictionetRouter.Groups.router_Router_poll_loop0
import FictionetRouter.Groups.router_Router_run_timers_loop
import FictionetRouter.Groups.router_Router_take_all_loop
import FictionetRouter.Groups.router_Router_take
import FictionetRouter.Groups.router_Router_receive_frame
import FictionetRouter.Groups.router_Router_serve
import FictionetRouter.Groups.router_Router_send_waiting
import FictionetRouter.Groups.router_Router_send_waiting_for_loop
import FictionetRouter.Groups.router_Router_send_from_loop
import FictionetRouter.Groups.router_Router_send_own_loop
import RouterAcceptance.Native
import RouterProofs.Effect.Interface.PlacesInv
import LinkLayer.Effect.Wake
import CoreProofs.Lemmas.Counted
import CoreProofs.Lemmas.Loop.For
import Library

/-! # Quiet-poll settling base definitions, contract, and phases 1–2

Defines the link/port settling predicates (`PortTimersSettled`, `PortLinkSettled`,
`PortAfterQuietPoll`), the table/link `SettleContract`, port-frame helpers, and
the settling proofs for `run_timers` (`poll_loop0`) and quiet `take_all`
(`poll_loop1`). -/

open Aeneas Aeneas.Std Result fictionet_router

set_option autoImplicit false

namespace RouterProofs.Effect.Router

/-- Default relaxed link state right after `run_timers` at millisecond `ms`:
the link invariant holds, its clock is at most `ms < U64.max - 1`, and it owes
no upward notices (`owed_up_len = 0`). -/
structure PortTimersSettled (ms : Nat) (link : Effect.Interface.PlacesLink) : Prop where
  inv : Effect.Interface.PlacesLinkInv link
  now_le : link.now.val ≤ ms
  now_lt_max : ms < U64.max - 1
  owed_up_zero : link.owed_up_len.val = 0

/-- A router port's link right after `run_timers` and `serve` at millisecond `ms`. -/
abbrev PortLinkSettled := Effect.Interface.PlacesLinkSettled

/-- An active port right after a quiet poll at millisecond `ms`. -/
structure PortAfterQuietPoll {D : Type _} (ms : Nat) (used : interface.Used D) : Prop where
  no_more : used.has_more = false
  wake_gt : ms < used.wake.val
  link : PortLinkSettled ms used.link

theorem u64_saturating_add_one_gt (ms : U64) (hlt : ms.val < U64.max - 1) :
    ms.val < (core.num.U64.saturating_add ms 1#u64).val := by
  have hval := Library.u64_saturating_add_val ms 1#u64
  have h1 : (1#u64 : U64).val = 1 := rfl
  have hmax : U64.max = 2 ^ 64 - 1 := by simp [U64.max, U64.numBits, UScalarTy.numBits]
  omega

theorem u64_max_gt (ms : Nat) (hlt : ms < U64.max - 1) :
    ms < core.num.U64.MAX.val := by
  have hmax : core.num.U64.MAX.val = U64.max := by
    simp [core.num.U64.MAX, U64.max, U64.rMax, U64.numBits, UScalarTy.numBits]
  omega

/-- Pointwise active-port predicate on a port list. -/
def ActiveAt {D : Type} (ps : List (interface.Port D)) (j : Nat) (P : interface.Used D → Prop) : Prop :=
  ∀ (p : interface.Port D) (used : interface.Used D), ps[j]? = some p → p.used = some used → P used

/-- Frame and link-layer postconditions needed to prove `quiet_poll_settled`,
parameterized by the incoming port-link invariant `LinkPre` and the post-`run_timers`
predicate `TimersSettled` established by `Used::unanswered = none`. -/
structure SettleContract {Ports Routes Slots R D : Type} {MTU : Usize}
    (portRoom : room.Room Ports (interface.Port (RouterAccept.Recorded D)))
    (routeRoom : room.Room Routes RouterAccept.RouteBy)
    (slotRoom : room.Room Slots (memory.Slot MTU))
    (rule : rules.Rule R) (driver : fictionet_stack.device.Device D)
    (portsIn : Ports → List (interface.Port (RouterAccept.Recorded D)))
    (LinkPre TimersSettled : Nat → Effect.Interface.PlacesLink → Prop) : Prop where
  all_eq : ∀ p (s : Slice (interface.Port (RouterAccept.Recorded D))), portRoom.all p = ok s → s.val = portsIn p
  port_mut_none : ∀ (t : table.Table Ports Routes) (port : Usize)
    (back : Option (interface.Used (RouterAccept.Recorded D)) → table.Table Ports Routes),
    table.Table.port_mut portRoom routeRoom t port = ok (none, back) →
    (back none).now = t.now ∧
    portsIn (back none).ports = portsIn t.ports ∧
    ∀ (p : interface.Port (RouterAccept.Recorded D)) (u : interface.Used (RouterAccept.Recorded D)),
      (portsIn t.ports)[port.val]? = some p → p.used = some u → False
  port_mut_some : ∀ (t : table.Table Ports Routes) (port : Usize)
    (u : interface.Used (RouterAccept.Recorded D))
    (back : Option (interface.Used (RouterAccept.Recorded D)) → table.Table Ports Routes),
    table.Table.port_mut portRoom routeRoom t port = ok (some u, back) →
    (∃ p : interface.Port (RouterAccept.Recorded D), (portsIn t.ports)[port.val]? = some p ∧ p.used = some u) ∧
    ∀ u', (back (some u')).now = t.now ∧
      (portsIn (back (some u')).ports).length = (portsIn t.ports).length ∧
      (portsIn (back (some u')).ports)[port.val]? = some ⟨some u'⟩ ∧
      ∀ j, j ≠ port.val → (portsIn (back (some u')).ports)[j]? = (portsIn t.ports)[j]?
  now_ms_ok : ∀ (t : table.Table Ports Routes),
    ∃ ms, table.Table.now_ms portRoom routeRoom t = ok ms
  now_ms_det : ∀ (t : table.Table Ports Routes) (ms1 ms2 : U64),
    table.Table.now_ms portRoom routeRoom t = ok ms1 →
    table.Table.now_ms portRoom routeRoom t = ok ms2 → ms1 = ms2
  now_ms_of_now_eq : ∀ (t1 t2 : table.Table Ports Routes) (ms : U64),
    t1.now = t2.now →
    table.Table.now_ms portRoom routeRoom t1 = ok ms →
    table.Table.now_ms portRoom routeRoom t2 = ok ms
  now_ms_lt_max : ∀ (t : table.Table Ports Routes) (ms : U64),
    table.Table.now_ms portRoom routeRoom t = ok ms → ms.val < U64.max - 1
  unanswered_none : ∀ (u u' : interface.Used (RouterAccept.Recorded D)) (ms : U64),
    LinkPre ms.val u.link → ms.val < U64.max - 1 →
    interface.Used.unanswered u ms = ok (none, u') →
    u'.device = u.device ∧ TimersSettled ms.val u'.link
  unanswered_some : ∀ (u u' : interface.Used (RouterAccept.Recorded D)) (ms : U64) hop,
    LinkPre ms.val u.link → ms.val < U64.max - 1 →
    interface.Used.unanswered u ms = ok (some hop, u') →
    LinkPre ms.val u'.link
  free_read_preserves_links : ∀ (s s' : router.Router Ports Routes Slots R),
    router.Router.free_read portRoom routeRoom slotRoom rule (RouterAccept.recording driver) s = ok s' →
    s'.table.now = s.table.now ∧ (portsIn s'.table.ports).length = (portsIn s.table.ports).length ∧
    ((∀ n, queue.Queue.len slotRoom s.queue = ok n → 1 ≤ n.val) →
      ∀ n, queue.Queue.len slotRoom s'.queue = ok n → 1 ≤ n.val) ∧
    ∀ (P : Effect.Interface.PlacesLink → Prop) j, ActiveAt (portsIn s.table.ports) j (fun u => P u.link) →
      ActiveAt (portsIn s'.table.ports) j (fun u => P u.link)
  advance_preserves_links : ∀ (s : router.Router Ports Routes Slots R) now (s' : router.Router Ports Routes Slots R),
    router.Router.advance portRoom routeRoom slotRoom rule (RouterAccept.recording driver) s now = ok s' →
    now.micros.val.toNat / 1000 ≤ s'.table.now.micros.val.toNat / 1000 ∧
    s.table.now.micros.val.toNat / 1000 ≤ s'.table.now.micros.val.toNat / 1000 ∧
    (portsIn s'.table.ports).length = (portsIn s.table.ports).length ∧
    ((∀ n, queue.Queue.len slotRoom s.queue = ok n → 1 ≤ n.val) →
      ∀ n, queue.Queue.len slotRoom s'.queue = ok n → 1 ≤ n.val) ∧
    ∀ (P : Effect.Interface.PlacesLink → Prop) j, ActiveAt (portsIn s.table.ports) j (fun u => P u.link) →
      ActiveAt (portsIn s'.table.ports) j (fun u => P u.link)
  end_waits_preserves_links : ∀ (s s' : router.Router Ports Routes Slots R) port lost reason,
    router.Router.end_waits portRoom routeRoom slotRoom rule (RouterAccept.recording driver) s port lost reason = ok s' →
    s'.table.now = s.table.now ∧ (portsIn s'.table.ports).length = (portsIn s.table.ports).length ∧
    ((∀ n, queue.Queue.len slotRoom s.queue = ok n → 1 ≤ n.val) →
      ∀ n, queue.Queue.len slotRoom s'.queue = ok n → 1 ≤ n.val) ∧
    ∀ (P : Effect.Interface.PlacesLink → Prop) j, ActiveAt (portsIn s.table.ports) j (fun u => P u.link) →
      ActiveAt (portsIn s'.table.ports) j (fun u => P u.link)
  count_preserves : ∀ (t t' : table.Table Ports Routes) orig e,
    table.Table.count portRoom routeRoom t orig e = ok t' →
    t'.now = t.now ∧
    (portsIn t'.ports).length = (portsIn t.ports).length ∧
    (∀ p, (RouterAccept.recordAt (portsIn t.ports) p).1.length ≤
      (RouterAccept.recordAt (portsIn t'.ports) p).1.length) ∧
    ∀ (j : Nat) (p1 p2 : interface.Port (RouterAccept.Recorded D)),
      (portsIn t.ports)[j]? = some p1 → (portsIn t'.ports)[j]? = some p2 →
      match p1.used, p2.used with
      | none, none => True
      | some u1, some u2 => u2.has_more = u1.has_more ∧ u2.wake = u1.wake ∧ u2.link = u1.link
      | _, _ => False
  one_goes_preserves : ∀ (t t' : table.Table Ports Routes) orig,
    table.Table.one_goes portRoom routeRoom t orig = ok t' →
    t'.now = t.now ∧
    (portsIn t'.ports).length = (portsIn t.ports).length ∧
    ∀ (j : Nat) (p1 p2 : interface.Port (RouterAccept.Recorded D)),
      (portsIn t.ports)[j]? = some p1 → (portsIn t'.ports)[j]? = some p2 →
      match p1.used, p2.used with
      | none, none => True
      | some u1, some u2 => u2.has_more = u1.has_more ∧ u2.wake = u1.wake ∧ u2.link = u1.link
      | _, _ => False
  came_mono_free_read : ∀ (s s' : router.Router Ports Routes Slots R),
    router.Router.free_read portRoom routeRoom slotRoom rule (RouterAccept.recording driver) s = ok s' →
    ∀ p, (RouterAccept.recordAt (portsIn s.table.ports) p).1.length ≤
      (RouterAccept.recordAt (portsIn s'.table.ports) p).1.length
  came_mono_advance : ∀ (s : router.Router Ports Routes Slots R) now (s' : router.Router Ports Routes Slots R),
    router.Router.advance portRoom routeRoom slotRoom rule (RouterAccept.recording driver) s now = ok s' →
    ∀ p, (RouterAccept.recordAt (portsIn s.table.ports) p).1.length ≤
      (RouterAccept.recordAt (portsIn s'.table.ports) p).1.length
  came_mono_poll_loop0 : ∀ ports (s : router.Router Ports Routes Slots R) port (s' : router.Router Ports Routes Slots R),
    router.Router.poll_loop0 portRoom routeRoom slotRoom rule (RouterAccept.recording driver) s ports port = ok s' →
    ∀ p, (RouterAccept.recordAt (portsIn s.table.ports) p).1.length ≤
      (RouterAccept.recordAt (portsIn s'.table.ports) p).1.length
  came_mono_take_all_loop : ∀ port most (s : router.Router Ports Routes Slots R) taken hm
    (s' : router.Router Ports Routes Slots R) hm',
    router.Router.take_all_loop portRoom routeRoom slotRoom rule (RouterAccept.recording driver)
      s port most taken hm = ok (s', hm') →
    ∀ p, (RouterAccept.recordAt (portsIn s.table.ports) p).1.length ≤
      (RouterAccept.recordAt (portsIn s'.table.ports) p).1.length
  came_mono_take_all : ∀ (s : router.Router Ports Routes Slots R) port (s' : router.Router Ports Routes Slots R),
    router.Router.take_all portRoom routeRoom slotRoom rule (RouterAccept.recording driver) s port = ok s' →
    ∀ p, (RouterAccept.recordAt (portsIn s.table.ports) p).1.length ≤
      (RouterAccept.recordAt (portsIn s'.table.ports) p).1.length
  came_mono_pass : ∀ (s : router.Router Ports Routes Slots R) (atOnce : Bool) (s' : router.Router Ports Routes Slots R),
    router.Router.pass portRoom routeRoom slotRoom rule (RouterAccept.recording driver) s atOnce = ok s' →
    ∀ p, (RouterAccept.recordAt (portsIn s.table.ports) p).1.length ≤
      (RouterAccept.recordAt (portsIn s'.table.ports) p).1.length
  came_mono_poll_loop1 : ∀ ports (s : router.Router Ports Routes Slots R) port (s' : router.Router Ports Routes Slots R),
    router.Router.poll_loop1 portRoom routeRoom slotRoom rule (RouterAccept.recording driver) s ports port = ok s' →
    ∀ p, (RouterAccept.recordAt (portsIn s.table.ports) p).1.length ≤
      (RouterAccept.recordAt (portsIn s'.table.ports) p).1.length
  came_mono_poll_loop2 : ∀ ports (s : router.Router Ports Routes Slots R) port (s' : router.Router Ports Routes Slots R),
    router.Router.poll_loop2 portRoom routeRoom slotRoom rule (RouterAccept.recording driver) s ports port = ok s' →
    ∀ p, (RouterAccept.recordAt (portsIn s.table.ports) p).1.length ≤
      (RouterAccept.recordAt (portsIn s'.table.ports) p).1.length
  link_unblocked : ∀ (l l' : Effect.Interface.PlacesLink) (ms : Nat),
    TimersSettled ms l →
    fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.unblocked Effect.Places.placesMem l = ok l' →
    TimersSettled ms l'
  link_advance : ∀ (l l' : Effect.Interface.PlacesLink) (ms : U64),
    TimersSettled ms.val l →
    fictionet_layer_link.Link.advance Effect.Places.placesMem l ms = ok l' →
    TimersSettled ms.val l'
  link_header : ∀ (l l' : Effect.Interface.PlacesLink) (ms : Nat) f s1,
    TimersSettled ms l →
    fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.header Effect.Places.placesMem l f = ok (s1, l') →
    TimersSettled ms l'
  link_wrap : ∀ (l l' : Effect.Interface.PlacesLink) (ms : U64) f out out',
    TimersSettled ms.val l →
    fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.wrap Effect.Places.placesMem l ms f out = ok (l', out') →
    TimersSettled ms.val l'
  link_want : ∀ (l l' : Effect.Interface.PlacesLink) (ms : U64) f,
    TimersSettled ms.val l →
    fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.want Effect.Places.placesMem l ms f = ok l' →
    TimersSettled ms.val l'
  link_deferred : ∀ (l l' : Effect.Interface.PlacesLink) (ms : U64),
    TimersSettled ms.val l →
    fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.deferred Effect.Places.placesMem l ms = ok l' →
    TimersSettled ms.val l' ∧ PortLinkSettled ms.val l'
  link_prepare_none : ∀ (l l' : Effect.Interface.PlacesLink) (ms : U64),
    TimersSettled ms.val l →
    fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare Effect.Places.placesMem l ms = ok (none, l') →
    PortLinkSettled ms.val l'
  link_prepare_some : ∀ (l l' : Effect.Interface.PlacesLink) (ms : U64) own,
    TimersSettled ms.val l →
    fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.prepare Effect.Places.placesMem l ms = ok (some own, l') →
    TimersSettled ms.val l'
  link_emit : ∀ (l l' : Effect.Interface.PlacesLink) (ms : U64) s s',
    TimersSettled ms.val l →
    fictionet_layer_link.Link.Insts.Fictionet_coreLayerLayerFrameU32DeviceSendRefusal.emit Effect.Places.placesMem l ms s = ok (l', s') →
    TimersSettled ms.val l'

section PollSettleBase

variable {Ports Routes Slots R D : Type} {MTU : Usize}
  (portRoom : room.Room Ports (interface.Port (RouterAccept.Recorded D)))
  (routeRoom : room.Room Routes RouterAccept.RouteBy)
  (slotRoom : room.Room Slots (memory.Slot MTU))
  (rule : rules.Rule R) (driver : fictionet_stack.device.Device D)
  (portsIn : Ports → List (interface.Port (RouterAccept.Recorded D)))
  {LinkPre TimersSettled : Nat → Effect.Interface.PlacesLink → Prop}
  (hc : SettleContract portRoom routeRoom slotRoom rule driver portsIn LinkPre TimersSettled)

theorem activeAt_of_preserves {t t' : table.Table Ports Routes}
    {P : interface.Used (RouterAccept.Recorded D) → Prop}
    (hP : ∀ (u1 u2 : interface.Used (RouterAccept.Recorded D)),
      u2.has_more = u1.has_more → u2.wake = u1.wake → u2.link = u1.link → P u1 → P u2)
    (hlen : (portsIn t'.ports).length = (portsIn t.ports).length)
    (hpres : ∀ (j : Nat) (p1 p2 : interface.Port (RouterAccept.Recorded D)),
      (portsIn t.ports)[j]? = some p1 → (portsIn t'.ports)[j]? = some p2 →
      match p1.used, p2.used with
      | none, none => True
      | some u1, some u2 => u2.has_more = u1.has_more ∧ u2.wake = u1.wake ∧ u2.link = u1.link
      | _, _ => False)
    {j : Nat} (hj : ActiveAt (portsIn t.ports) j P) :
    ActiveAt (portsIn t'.ports) j P := by
  intro p2 u2 hp2 hu2
  have hjLt : j < (portsIn t'.ports).length := by
    by_contra hge
    rw [List.getElem?_eq_none (Nat.le_of_not_lt hge)] at hp2
    cases hp2
  have hjLt1 : j < (portsIn t.ports).length := hlen ▸ hjLt
  have hp1 : (portsIn t.ports)[j]? = some (portsIn t.ports)[j] := List.getElem?_eq_getElem hjLt1
  have hm := hpres j _ p2 hp1 hp2
  cases hu1 : (portsIn t.ports)[j].used with
  | none => rw [hu1, hu2] at hm; exact hm.elim
  | some u1 =>
    rw [hu1, hu2] at hm
    exact hP u1 u2 hm.1 hm.2.1 hm.2.2 (hj _ u1 hp1 hu1)

include hc

theorem activeAt_of_port_mut_some_same {t : table.Table Ports Routes}
    {port : Usize} {u u' : interface.Used (RouterAccept.Recorded D)}
    {back : Option (interface.Used (RouterAccept.Recorded D)) → table.Table Ports Routes}
    {P : interface.Used (RouterAccept.Recorded D) → Prop}
    (hpm : table.Table.port_mut portRoom routeRoom t port = ok (some u, back))
    (hu' : P u') :
    ActiveAt (portsIn (back (some u')).ports) port.val P := by
  intro p u0 hp hu0
  have hspec := (hc.port_mut_some t port u back hpm).2 u'
  rw [hspec.2.2.1] at hp
  obtain rfl := Option.some.inj hp
  obtain rfl := Option.some.inj hu0
  exact hu'

theorem activeAt_of_port_mut_some_other {t : table.Table Ports Routes}
    {port : Usize} {u u' : interface.Used (RouterAccept.Recorded D)}
    {back : Option (interface.Used (RouterAccept.Recorded D)) → table.Table Ports Routes}
    {P : interface.Used (RouterAccept.Recorded D) → Prop}
    (hpm : table.Table.port_mut portRoom routeRoom t port = ok (some u, back))
    {j : Nat} (hne : j ≠ port.val)
    (hj : ActiveAt (portsIn t.ports) j P) :
    ActiveAt (portsIn (back (some u')).ports) j P := by
  intro p u0 hp hu0
  have hspec := (hc.port_mut_some t port u back hpm).2 u'
  rw [hspec.2.2.2 j hne] at hp
  exact hj p u0 hp hu0

theorem activeAt_of_port_mut_none_same {t : table.Table Ports Routes}
    {port : Usize}
    {back : Option (interface.Used (RouterAccept.Recorded D)) → table.Table Ports Routes}
    {P : interface.Used (RouterAccept.Recorded D) → Prop}
    (hpm : table.Table.port_mut portRoom routeRoom t port = ok (none, back)) :
    ActiveAt (portsIn (back none).ports) port.val P := by
  intro p u0 hp hu0
  have hmn := hc.port_mut_none t port back hpm
  rw [hmn.2.1] at hp
  exact (hmn.2.2 p u0 hp hu0).elim

theorem activeAt_of_port_mut_none_other {t : table.Table Ports Routes}
    {port : Usize}
    {back : Option (interface.Used (RouterAccept.Recorded D)) → table.Table Ports Routes}
    {P : interface.Used (RouterAccept.Recorded D) → Prop}
    (hpm : table.Table.port_mut portRoom routeRoom t port = ok (none, back))
    {j : Nat} (hj : ActiveAt (portsIn t.ports) j P) :
    ActiveAt (portsIn (back none).ports) j P := by
  intro p u0 hp hu0
  rw [(hc.port_mut_none t port back hpm).2.1] at hp
  exact hj p u0 hp hu0

theorem drop_packet_preserves_state {self after : router.Router Ports Routes Slots R}
    {place : queue.Place} {next : Option queue.Place}
    {P : interface.Used (RouterAccept.Recorded D) → Prop}
    (hP : ∀ (u1 u2 : interface.Used (RouterAccept.Recorded D)),
      u2.has_more = u1.has_more → u2.wake = u1.wake → u2.link = u1.link → P u1 → P u2)
    (h : router.Router.drop_packet portRoom routeRoom slotRoom rule (RouterAccept.recording driver) self place =
      ok (next, after)) :
    after.table.now = self.table.now ∧
    (portsIn after.table.ports).length = (portsIn self.table.ports).length ∧
    ∀ j, ActiveAt (portsIn self.table.ports) j P → ActiveAt (portsIn after.table.ports) j P := by
  unfold router.Router.drop_packet at h
  obtain ⟨s, _, h1⟩ := Library.bind_ok_inv h
  obtain ⟨t, ht, h2⟩ := Library.bind_ok_inv h1
  obtain ⟨⟨_, _⟩, _, h3⟩ := Library.bind_ok_inv h2
  obtain ⟨_, _, h4⟩ := Library.bind_ok_inv h3
  obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj h4)
  obtain ⟨hnow, hlen, hpres⟩ := hc.one_goes_preserves self.table t s.origin ht
  exact ⟨hnow, hlen, fun j hj => activeAt_of_preserves portsIn hP hlen hpres hj⟩

theorem drop_for_preserves_state {self after : router.Router Ports Routes Slots R}
    {place : queue.Place} {«end» : table.End} {next : Option queue.Place}
    {P : interface.Used (RouterAccept.Recorded D) → Prop}
    (hP : ∀ (u1 u2 : interface.Used (RouterAccept.Recorded D)),
      u2.has_more = u1.has_more → u2.wake = u1.wake → u2.link = u1.link → P u1 → P u2)
    (h : router.Router.drop_for portRoom routeRoom slotRoom rule (RouterAccept.recording driver) self place «end» =
      ok (next, after)) :
    after.table.now = self.table.now ∧
    (portsIn after.table.ports).length = (portsIn self.table.ports).length ∧
    ∀ j, ActiveAt (portsIn self.table.ports) j P → ActiveAt (portsIn after.table.ports) j P := by
  unfold router.Router.drop_for at h
  obtain ⟨s, _, h1⟩ := Library.bind_ok_inv h
  obtain ⟨t, ht, h2⟩ := Library.bind_ok_inv h1
  have hmid : t.now = self.table.now ∧ (portsIn t.ports).length = (portsIn self.table.ports).length ∧
      ∀ j, ActiveAt (portsIn self.table.ports) j P → ActiveAt (portsIn t.ports) j P := by
    cases hm : s.held.is_made with
    | true =>
      rw [hm] at ht
      simp only [↓reduceIte] at ht
      obtain rfl := Library.ok_inj ht
      exact ⟨rfl, rfl, fun _ hj => hj⟩
    | false =>
      rw [hm] at ht
      simp only [Bool.false_eq_true, ↓reduceIte] at ht
      obtain ⟨hnow, hlen, _, hpres⟩ := hc.count_preserves self.table t s.origin «end» ht
      exact ⟨hnow, hlen, fun j hj => activeAt_of_preserves portsIn hP hlen hpres hj⟩
  obtain ⟨hnow2, hlen2, hact2⟩ := drop_packet_preserves_state portRoom routeRoom slotRoom rule driver portsIn hc hP h2
  exact ⟨hnow2.trans hmid.1, hlen2.trans hmid.2.1, fun j hj => hact2 j (hmid.2.2 j hj)⟩

/-! ### Phase 1: `run_timers` and `poll_loop0` -/

theorem run_timers_loop_settled (ms : U64) (port : Usize) (known6 : Std.Array U128 8#usize)
    (hms : ms.val < U64.max - 1) :
    ∀ (self : router.Router Ports Routes Slots R),
      (∀ n, queue.Queue.len slotRoom self.queue = ok n → 1 ≤ n.val) →
      ActiveAt (portsIn self.table.ports) port.val (fun u => LinkPre ms.val u.link) →
      Counted.OkThen (router.Router.run_timers_loop portRoom routeRoom slotRoom rule
          (RouterAccept.recording driver) ms self port known6)
        (fun after =>
          after.table.now = self.table.now ∧
          (portsIn after.table.ports).length = (portsIn self.table.ports).length ∧
          (∀ n, queue.Queue.len slotRoom after.queue = ok n → 1 ≤ n.val) ∧
          (∀ (P : Effect.Interface.PlacesLink → Prop) j, j ≠ port.val →
            ActiveAt (portsIn self.table.ports) j (fun u => P u.link) →
            ActiveAt (portsIn after.table.ports) j (fun u => P u.link)) ∧
          ActiveAt (portsIn after.table.ports) port.val (fun u => TimersSettled ms.val u.link)) := by
  apply router.Router.run_timers_loop.fixpoint_induct
    (motive := fun f => ∀ self,
      (∀ n, queue.Queue.len slotRoom self.queue = ok n → 1 ≤ n.val) →
      ActiveAt (portsIn self.table.ports) port.val (fun u => LinkPre ms.val u.link) →
      Counted.OkThen (f self)
        (fun after =>
          after.table.now = self.table.now ∧
          (portsIn after.table.ports).length = (portsIn self.table.ports).length ∧
          (∀ n, queue.Queue.len slotRoom after.queue = ok n → 1 ≤ n.val) ∧
          (∀ (P : Effect.Interface.PlacesLink → Prop) j, j ≠ port.val →
            ActiveAt (portsIn self.table.ports) j (fun u => P u.link) →
            ActiveAt (portsIn after.table.ports) j (fun u => P u.link)) ∧
          ActiveAt (portsIn after.table.ports) port.val (fun u => TimersSettled ms.val u.link)))
  · repeat' (apply Lean.Order.admissible_pi; intro)
    apply Counted.okThen_func_admissible
  · intro rec ih self hpos hpre
    rw [Counted.okThen_iff]
    intro after h
    obtain ⟨⟨o, s1⟩, hun, h1⟩ := Library.bind_ok_inv h
    unfold router.Router.unanswered at hun
    obtain ⟨⟨ou, back⟩, hpm, hun1⟩ := Library.bind_ok_inv hun
    cases ou with
    | none =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hun1)
      obtain rfl := Library.ok_inj h1
      have hmn := hc.port_mut_none self.table port back hpm
      exact ⟨hmn.1, by rw [hmn.2.1], hpos,
        fun _ j _ hj => activeAt_of_port_mut_none_other portRoom routeRoom slotRoom rule driver portsIn hc hpm hj,
        activeAt_of_port_mut_none_same portRoom routeRoom slotRoom rule driver portsIn hc hpm⟩
    | some used =>
      obtain ⟨p0, hp0, hu0⟩ := (hc.port_mut_some self.table port used back hpm).1
      have hpre0 := hpre p0 used hp0 hu0
      obtain ⟨⟨o1, used1⟩, hu1, hun2⟩ := Library.bind_ok_inv hun1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hun2)
      have hms1 := (hc.port_mut_some self.table port used back hpm).2 used1
      cases o1 with
      | none =>
        obtain rfl := Library.ok_inj h1
        have hts := (hc.unanswered_none used used1 ms hpre0 hms hu1).2
        exact ⟨hms1.1, hms1.2.1, hpos,
          fun _ j hne hj => activeAt_of_port_mut_some_other portRoom routeRoom slotRoom rule driver portsIn hc hpm hne hj,
          activeAt_of_port_mut_some_same portRoom routeRoom slotRoom rule driver portsIn hc hpm hts⟩
      | some p =>
        obtain ⟨hop, silent⟩ := p
        have hpre1 := hc.unanswered_some used used1 ms (hop, silent) hpre0 hms hu1
        have hcont : ∀ s2, (router.Router.end_waits portRoom routeRoom slotRoom rule
            (RouterAccept.recording driver) { self with table := back (some used1) } port hop silent = ok s2) →
            rec s2 = ok after →
            after.table.now = self.table.now ∧
            (portsIn after.table.ports).length = (portsIn self.table.ports).length ∧
            (∀ n, queue.Queue.len slotRoom after.queue = ok n → 1 ≤ n.val) ∧
            (∀ (P : Effect.Interface.PlacesLink → Prop) j, j ≠ port.val →
              ActiveAt (portsIn self.table.ports) j (fun u => P u.link) →
              ActiveAt (portsIn after.table.ports) j (fun u => P u.link)) ∧
            ActiveAt (portsIn after.table.ports) port.val (fun u => TimersSettled ms.val u.link) := fun s2 hew h2 => by
          have hewSpec := hc.end_waits_preserves_links _ s2 port hop silent hew
          have hpos2 := hewSpec.2.2.1 hpos
          have hpre2 := hewSpec.2.2.2 (LinkPre ms.val) port.val
            (activeAt_of_port_mut_some_same portRoom routeRoom slotRoom rule driver portsIn hc hpm hpre1)
          obtain ⟨hnowIh, hlenIh, hposIh, hotherIh, hportIh⟩ := (Counted.okThen_iff _ _).mp (ih s2 hpos2 hpre2) after h2
          refine ⟨hnowIh.trans (hewSpec.1.trans hms1.1), hlenIh.trans (hewSpec.2.1.trans hms1.2.1), hposIh, ?_, hportIh⟩
          intro P j hne hj
          exact hotherIh P j hne (hewSpec.2.2.2 P j
            (activeAt_of_port_mut_some_other portRoom routeRoom slotRoom rule driver portsIn hc hpm hne hj))
        obtain ⟨b, hb, h1⟩ := Library.bind_ok_inv h1
        cases b with
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at h1
          obtain ⟨s2, hew, h2⟩ := Library.bind_ok_inv h1
          exact hcont s2 hew h2
        | true =>
          simp only [↓reduceIte] at h1
          obtain ⟨b1, _, h1⟩ := Library.bind_ok_inv h1
          cases b1 with
          | true =>
            simp only [↓reduceIte] at h1
            have hpre1' : ActiveAt (portsIn (back (some used1)).ports) port.val (fun u => LinkPre ms.val u.link) :=
              activeAt_of_port_mut_some_same portRoom routeRoom slotRoom rule driver portsIn hc hpm hpre1
            obtain ⟨hnowIh, hlenIh, hposIh, hotherIh, hportIh⟩ :=
              (Counted.okThen_iff _ _).mp (ih { self with table := back (some used1) } hpos hpre1') after h1
            refine ⟨hnowIh.trans hms1.1, hlenIh.trans hms1.2.1, hposIh, ?_, hportIh⟩
            intro P j hne hj
            exact hotherIh P j hne
              (activeAt_of_port_mut_some_other portRoom routeRoom slotRoom rule driver portsIn hc hpm hne hj)
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at h1
            obtain ⟨s2, hew, h2⟩ := Library.bind_ok_inv h1
            exact hcont s2 hew h2

theorem poll_loop0_settled (ports : Usize) (ms : U64) :
    ∀ (self : router.Router Ports Routes Slots R) (port : Usize),
      table.Table.now_ms portRoom routeRoom self.table = ok ms →
      (∀ n, queue.Queue.len slotRoom self.queue = ok n → 1 ≤ n.val) →
      (∀ j, j < port.val → ActiveAt (portsIn self.table.ports) j (fun u => TimersSettled ms.val u.link)) →
      (∀ j, port.val ≤ j → j < ports.val → ActiveAt (portsIn self.table.ports) j (fun u => LinkPre ms.val u.link)) →
      Counted.OkThen (router.Router.poll_loop0 portRoom routeRoom slotRoom rule
          (RouterAccept.recording driver) self ports port)
        (fun after =>
          after.table.now = self.table.now ∧
          (portsIn after.table.ports).length = (portsIn self.table.ports).length ∧
          (∀ n, queue.Queue.len slotRoom after.queue = ok n → 1 ≤ n.val) ∧
          ∀ j, j < ports.val → ActiveAt (portsIn after.table.ports) j (fun u => TimersSettled ms.val u.link)) := by
  apply router.Router.poll_loop0.fixpoint_induct
    (motive := fun f => ∀ (self : router.Router Ports Routes Slots R) (port : Usize),
      table.Table.now_ms portRoom routeRoom self.table = ok ms →
      (∀ n, queue.Queue.len slotRoom self.queue = ok n → 1 ≤ n.val) →
      (∀ j, j < port.val → ActiveAt (portsIn self.table.ports) j (fun u => TimersSettled ms.val u.link)) →
      (∀ j, port.val ≤ j → j < ports.val → ActiveAt (portsIn self.table.ports) j (fun u => LinkPre ms.val u.link)) →
      Counted.OkThen (f self port)
        (fun after =>
          after.table.now = self.table.now ∧
          (portsIn after.table.ports).length = (portsIn self.table.ports).length ∧
          (∀ n, queue.Queue.len slotRoom after.queue = ok n → 1 ≤ n.val) ∧
          ∀ j, j < ports.val → ActiveAt (portsIn after.table.ports) j (fun u => TimersSettled ms.val u.link)))
  · (iterate 1 count_curry_admissible); repeat' (apply Lean.Order.admissible_pi; intro)
    apply Counted.okThen_func_admissible
  · intro rec ih self port hms hpos hprev htodo
    rw [Counted.okThen_iff]
    intro after h
    dsimp only at h
    by_cases hlt : port < ports
    · rw [ite_eq_left hlt] at h
      obtain ⟨self1, hrt, h1⟩ := Library.bind_ok_inv h
      obtain ⟨port1, hport1, h2⟩ := Library.bind_ok_inv h1
      obtain ⟨z, hz, hp1v⟩ := Loop.loopIndex_next port ports hlt
      obtain rfl := Library.ok_inj (hport1.symm.trans hz)
      unfold router.Router.run_timers at hrt
      obtain ⟨ms0, hms0, hrt1⟩ := Library.bind_ok_inv hrt
      obtain rfl := hc.now_ms_det self.table ms ms0 hms hms0
      obtain ⟨⟨o0, back0⟩, hpm0, hrt2⟩ := Library.bind_ok_inv hrt1
      obtain ⟨⟨t0, known6⟩, ht0, hrtLoop⟩ := Library.bind_ok_inv hrt2
      have ht0Step : t0.now = self.table.now ∧ (portsIn t0.ports).length = (portsIn self.table.ports).length ∧
          ∀ (P : Effect.Interface.PlacesLink → Prop) j, ActiveAt (portsIn self.table.ports) j (fun u => P u.link) →
            ActiveAt (portsIn t0.ports) j (fun u => P u.link) := by
        cases o0 with
        | none =>
          obtain ⟨rfl, _⟩ := Prod.mk.inj (Library.ok_inj ht0)
          have hmn0 := hc.port_mut_none self.table port back0 hpm0
          exact ⟨hmn0.1, by rw [hmn0.2.1], fun _ j hj =>
            activeAt_of_port_mut_none_other portRoom routeRoom slotRoom rule driver portsIn hc hpm0 hj⟩
        | some used0 =>
          try dsimp only at ht0
          obtain ⟨p0, hp0, hu0⟩ := (hc.port_mut_some self.table port used0 back0 hpm0).1
          obtain ⟨⟨wk0, blk0⟩, hwb0, ht0⟩ := Library.bind_ok_inv ht0
          have ht0_eq : t0 = back0 (some { used0 with wake := wk0, is_blocked := blk0 }) := by
            split at ht0
            · obtain ⟨_, _, ht0⟩ := Library.bind_ok_inv ht0; exact (Prod.mk.inj (Library.ok_inj ht0)).1.symm
            · exact (Prod.mk.inj (Library.ok_inj ht0)).1.symm
          subst ht0_eq
          let u0 := { used0 with wake := wk0, is_blocked := blk0 }
          have hms0' := (hc.port_mut_some self.table port used0 back0 hpm0).2 u0
          refine ⟨hms0'.1, hms0'.2.1, fun P j hj => ?_⟩
          by_cases heq : j = port.val
          · subst heq
            exact activeAt_of_port_mut_some_same portRoom routeRoom slotRoom rule driver portsIn hc hpm0
              (u' := u0) (hj p0 used0 hp0 hu0)
          · exact activeAt_of_port_mut_some_other portRoom routeRoom slotRoom rule driver portsIn hc hpm0 heq hj
      have hportPre0 := ht0Step.2.2 (LinkPre ms.val) port.val (htodo port.val (Nat.le_refl _) (by scalar_tac))
      obtain ⟨hnow1, hlen1, hpos1, hother1, hport1Set⟩ := (Counted.okThen_iff _ _).mp
        (run_timers_loop_settled portRoom routeRoom slotRoom rule driver portsIn hc ms port known6
          (hc.now_ms_lt_max self.table ms hms) { self with table := t0 } hpos hportPre0) self1 hrtLoop
      have hnow01 : self1.table.now = self.table.now := hnow1.trans ht0Step.1
      have hlen01 : (portsIn self1.table.ports).length = (portsIn self.table.ports).length := hlen1.trans ht0Step.2.1
      have hms1 : table.Table.now_ms portRoom routeRoom self1.table = ok ms :=
        hc.now_ms_of_now_eq self.table self1.table ms hnow01.symm hms
      have hprev1 : ∀ j, j < port1.val →
          ActiveAt (portsIn self1.table.ports) j (fun u => TimersSettled ms.val u.link) := by
        intro j hj
        by_cases heq : j = port.val
        · exact heq ▸ hport1Set
        · exact hother1 (TimersSettled ms.val) j heq (ht0Step.2.2 _ j (hprev j (by omega)))
      have htodo1 : ∀ j, port1.val ≤ j → j < ports.val →
          ActiveAt (portsIn self1.table.ports) j (fun u => LinkPre ms.val u.link) := by
        intro j hge hltj
        exact hother1 (LinkPre ms.val) j (by omega) (ht0Step.2.2 _ j (htodo j (by omega) hltj))
      obtain ⟨hnow2, hlen2, hpos2, hall2⟩ := (Counted.okThen_iff _ _).mp (ih self1 port1 hms1 hpos1 hprev1 htodo1) after h2
      exact ⟨hnow2.trans hnow01, hlen2.trans hlen01, hpos2, hall2⟩
    · rw [ite_eq_right hlt] at h
      obtain rfl := Library.ok_inj h
      exact ⟨rfl, rfl, hpos, fun j hj => hprev j (by scalar_tac)⟩

/-! ### Phase 2: Quiet `take_all` and `poll_loop1` -/

theorem receive_frame_quiet {self after : router.Router Ports Routes Slots R}
    {port : Usize} {came : router.Came}
    (h : router.Router.receive_frame portRoom routeRoom slotRoom rule (RouterAccept.recording driver) self port =
      ok (came, after))
    (hquiet : (RouterAccept.recordAt (portsIn after.table.ports) port.val).1.length ≤
      (RouterAccept.recordAt (portsIn self.table.ports) port.val).1.length) :
    came = .NoFrame ∧
    after.queue = self.queue ∧
    after.table.now = self.table.now ∧
    (portsIn after.table.ports).length = (portsIn self.table.ports).length ∧
    ∀ j (P : interface.Used (RouterAccept.Recorded D) → Prop),
      (∀ (u1 u2 : interface.Used (RouterAccept.Recorded D)),
        u2.has_more = u1.has_more → u2.wake = u1.wake → u2.link = u1.link → P u1 → P u2) →
      ActiveAt (portsIn self.table.ports) j P → ActiveAt (portsIn after.table.ports) j P := by
  unfold router.Router.receive_frame at h
  obtain ⟨_, _, h1⟩ := Library.bind_ok_inv h
  obtain ⟨⟨o, back⟩, hpm, h2⟩ := Library.bind_ok_inv h1
  cases o with
  | none =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj h2)
    have hmn := hc.port_mut_none self.table port back hpm
    exact ⟨rfl, rfl, hmn.1, by rw [hmn.2.1], fun j P _ hj =>
      activeAt_of_port_mut_none_other portRoom routeRoom slotRoom rule driver portsIn hc hpm hj⟩
  | some used =>
    obtain ⟨⟨o1, d1⟩, hrecv, h3⟩ := Library.bind_ok_inv h2
    cases o1 with
    | none =>
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj h3)
      have hms := (hc.port_mut_some self.table port used back hpm).2 { used with device := d1 }
      refine ⟨rfl, rfl, hms.1, hms.2.1, fun j P hP hj => ?_⟩
      by_cases heq : j = port.val
      · subst heq
        obtain ⟨p0, hp0, hu0⟩ := (hc.port_mut_some self.table port used back hpm).1
        exact activeAt_of_port_mut_some_same portRoom routeRoom slotRoom rule driver portsIn hc hpm
          (hP used { used with device := d1 } rfl rfl rfl (hj p0 used hp0 hu0))
      · exact activeAt_of_port_mut_some_other portRoom routeRoom slotRoom rule driver portsIn hc hpm heq hj
    | some bytes =>
      obtain ⟨⟨_, _⟩, _, h4⟩ := Library.bind_ok_inv h3
      obtain ⟨⟨_, l⟩, _, h5⟩ := Library.bind_ok_inv h4
      obtain ⟨⟨_, _⟩, _, h6⟩ := Library.bind_ok_inv h5
      obtain ⟨d2, hrel, h7⟩ := Library.bind_ok_inv h6
      obtain ⟨_, _, h8⟩ := Library.bind_ok_inv h7
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj h8)
      exfalso
      unfold RouterAccept.recording at hrecv hrel
      dsimp only at hrecv hrel
      obtain ⟨⟨f, d1'⟩, _, hrecvEq⟩ := Library.bind_ok_inv hrecv
      obtain ⟨hfEq, hd1Eq⟩ := Prod.mk.inj (Library.ok_inj hrecvEq)
      subst hfEq; subst hd1Eq
      obtain ⟨d2', _, hrelEq⟩ := Library.bind_ok_inv hrel
      obtain rfl := Library.ok_inj hrelEq
      obtain ⟨p0, hp0, hu0⟩ := (hc.port_mut_some self.table port used back hpm).1
      cases p0 with
      | mk p0u =>
        dsimp only at hu0
        subst hu0
        let dRec2 := { used.device with device := d2', came := used.device.came ++ [bytes.val] }
        have hms := (hc.port_mut_some self.table port used back hpm).2 { used with device := dRec2, link := l }
        unfold RouterAccept.recordAt at hquiet
        simp only [Option.toList, List.map_cons, List.map_nil] at hquiet
        rw [hp0, hms.2.2.1] at hquiet
        simp only [dRec2, List.length_append, List.length_singleton] at hquiet
        omega

theorem take_all_quiet {self after : router.Router Ports Routes Slots R}
    {port : Usize} {ms : Nat}
    (h : router.Router.take_all portRoom routeRoom slotRoom rule (RouterAccept.recording driver) self port = ok after)
    (hpos : ∀ n, queue.Queue.len slotRoom self.queue = ok n → 1 ≤ n.val)
    (hquiet : (RouterAccept.recordAt (portsIn after.table.ports) port.val).1.length ≤
      (RouterAccept.recordAt (portsIn self.table.ports) port.val).1.length)
    (htimers : ∀ j, j < (portsIn self.table.ports).length →
      ActiveAt (portsIn self.table.ports) j (fun u => TimersSettled ms u.link)) :
    after.queue = self.queue ∧
    after.table.now = self.table.now ∧
    (portsIn after.table.ports).length = (portsIn self.table.ports).length ∧
    (∀ j, j < (portsIn after.table.ports).length →
      ActiveAt (portsIn after.table.ports) j (fun u => TimersSettled ms u.link)) ∧
    (∀ j, j ≠ port.val →
      ActiveAt (portsIn self.table.ports) j (fun u => u.has_more = false) →
      ActiveAt (portsIn after.table.ports) j (fun u => u.has_more = false)) ∧
    ActiveAt (portsIn after.table.ports) port.val (fun u => u.has_more = false) := by
  unfold router.Router.take_all at h
  obtain ⟨most, hmost, h1⟩ := Library.bind_ok_inv h
  have hmostPos : 1 ≤ most.val := hpos most hmost
  obtain ⟨⟨self1, hm⟩, hloop, h2⟩ := Library.bind_ok_inv h1
  obtain ⟨⟨o, back⟩, hpm, h3⟩ := Library.bind_ok_inv h2
  have hafterMono : (RouterAccept.recordAt (portsIn self1.table.ports) port.val).1.length ≤
      (RouterAccept.recordAt (portsIn after.table.ports) port.val).1.length := by
    cases o with
    | none =>
      obtain rfl := Library.ok_inj h3
      rw [(hc.port_mut_none self1.table port back hpm).2.1]
    | some used =>
      obtain rfl := Library.ok_inj h3
      obtain ⟨p0, hp0, hu0⟩ := (hc.port_mut_some self1.table port used back hpm).1
      cases p0 with
      | mk p0u =>
        dsimp only at hu0
        subst hu0
        have hms := (hc.port_mut_some self1.table port used back hpm).2 { used with has_more := hm }
        unfold RouterAccept.recordAt
        rw [hp0, hms.2.2.1]
  rw [router.Router.take_all_loop.eq_def] at hloop
  have hlt0 : (0#usize : Usize) < most := by scalar_tac
  rw [ite_eq_left hlt0] at hloop
  simp only [↓reduceIte] at hloop
  obtain ⟨⟨hm1, sTake⟩, htake, hloop1⟩ := Library.bind_ok_inv hloop
  obtain ⟨t1, _, hloop2⟩ := Library.bind_ok_inv hloop1
  have htakeMono := hc.came_mono_take_all_loop port most sTake t1 hm1 self1 hm hloop2 port.val
  unfold router.Router.take at htake
  obtain ⟨⟨came, sRf⟩, hrf, htake1⟩ := Library.bind_ok_inv htake
  simp only [Std.uncurry_apply_pair] at htake1
  have hrfQuiet : (RouterAccept.recordAt (portsIn sRf.table.ports) port.val).1.length ≤
      (RouterAccept.recordAt (portsIn self.table.ports) port.val).1.length := by
    have hrem : (RouterAccept.recordAt (portsIn sRf.table.ports) port.val).1.length ≤
        (RouterAccept.recordAt (portsIn sTake.table.ports) port.val).1.length := by
      cases came with
      | NoFrame =>
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj htake1)
        exact Nat.le_refl _
      | Nothing =>
        obtain ⟨sMg, hmg, htake2⟩ := Library.bind_ok_inv htake1
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj htake2)
        unfold router.Router.may_go at hmg
        obtain ⟨⟨oM, backM⟩, hpmM, hmg1⟩ := Library.bind_ok_inv hmg
        cases oM with
        | none =>
          obtain rfl := Library.ok_inj hmg1
          rw [(hc.port_mut_none sRf.table port backM hpmM).2.1]
        | some usedM =>
          obtain rfl := Library.ok_inj hmg1
          obtain ⟨pM, hpM, huM⟩ := (hc.port_mut_some sRf.table port usedM backM hpmM).1
          cases pM with
          | mk pMu =>
            dsimp only at huM
            subst huM
            have hmsM := (hc.port_mut_some sRf.table port usedM backM hpmM).2 { usedM with wake := 0#u64 }
            unfold RouterAccept.recordAt
            rw [hpM, hmsM.2.2.1]
      | Malformed =>
        obtain ⟨t', hcnt, htake2⟩ := Library.bind_ok_inv htake1
        obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj htake2)
        exact (hc.count_preserves sRf.table t' (rules.Origin.Port port) table.End.Malformed hcnt).2.2.1 port.val
      | Packet isForOne =>
        cases isForOne with
        | true =>
          simp only [↓reduceIte] at htake1
          obtain ⟨sPass, hp, htake2⟩ := Library.bind_ok_inv htake1
          obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj htake2)
          exact hc.came_mono_pass sRf true sPass hp port.val
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at htake1
          obtain ⟨bm, _, htake2⟩ := Library.bind_ok_inv htake1
          cases bm with
          | true =>
            simp only [↓reduceIte] at htake2
            obtain ⟨sPass, hp, htake3⟩ := Library.bind_ok_inv htake2
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj htake3)
            exact hc.came_mono_pass sRf true sPass hp port.val
          | false =>
            simp only [Bool.false_eq_true, ↓reduceIte] at htake2
            obtain ⟨t', hcnt, htake3⟩ := Library.bind_ok_inv htake2
            obtain ⟨_, rfl⟩ := Prod.mk.inj (Library.ok_inj htake3)
            exact (hc.count_preserves sRf.table t' (rules.Origin.Port port) table.End.Unrouted hcnt).2.2.1 port.val
    omega
  obtain ⟨rfl, hqRf, hnowRf, hlenRf, hpresRf⟩ :=
    receive_frame_quiet portRoom routeRoom slotRoom rule driver portsIn hc hrf hrfQuiet
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj htake1)
  rw [router.Router.take_all_loop.eq_def] at hloop2
  have hs1Eq : sRf = self1 ∧ hm = false := by
    by_cases hlt1 : t1 < most
    · rw [ite_eq_left hlt1] at hloop2
      simp only [Bool.false_eq_true, ↓reduceIte] at hloop2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hloop2)
      exact ⟨rfl, rfl⟩
    · rw [ite_eq_right hlt1] at hloop2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Library.ok_inj hloop2)
      exact ⟨rfl, rfl⟩
  obtain ⟨rfl, rfl⟩ := hs1Eq
  cases o with
  | none =>
    obtain rfl := Library.ok_inj h3
    have hmn := hc.port_mut_none sRf.table port back hpm
    refine ⟨hqRf, hmn.1.trans hnowRf, by rw [hmn.2.1, hlenRf], ?_, ?_, ?_⟩
    · intro j hj
      rw [hmn.2.1] at hj
      exact activeAt_of_port_mut_none_other portRoom routeRoom slotRoom rule driver portsIn hc hpm
        (hpresRf j _ (fun _ _ _ _ hl h => hl ▸ h) (htimers j (hlenRf ▸ hj)))
    · intro j _ hj
      exact activeAt_of_port_mut_none_other portRoom routeRoom slotRoom rule driver portsIn hc hpm
        (hpresRf j _ (fun _ _ hm' _ _ h => hm' ▸ h) hj)
    · exact activeAt_of_port_mut_none_same portRoom routeRoom slotRoom rule driver portsIn hc hpm
  | some used =>
    obtain rfl := Library.ok_inj h3
    have hms := (hc.port_mut_some sRf.table port used back hpm).2 { used with has_more := false }
    refine ⟨hqRf, hms.1.trans hnowRf, hms.2.1.trans hlenRf, ?_, ?_, ?_⟩
    · intro j hj
      by_cases heq : j = port.val
      · subst heq
        obtain ⟨p0, hp0, hu0⟩ := (hc.port_mut_some sRf.table port used back hpm).1
        have hj0 : port.val < (portsIn self.table.ports).length := hlenRf ▸ (hms.2.1 ▸ hj)
        have hts := hpresRf port.val _ (fun _ _ _ _ hl h => hl ▸ h) (htimers port.val hj0) p0 used hp0 hu0
        exact activeAt_of_port_mut_some_same portRoom routeRoom slotRoom rule driver portsIn hc hpm hts
      · exact activeAt_of_port_mut_some_other portRoom routeRoom slotRoom rule driver portsIn hc hpm heq
          (hpresRf j _ (fun _ _ _ _ hl h => hl ▸ h) (htimers j (hlenRf ▸ (hms.2.1 ▸ hj))))
    · intro j hne hj
      exact activeAt_of_port_mut_some_other portRoom routeRoom slotRoom rule driver portsIn hc hpm hne
        (hpresRf j _ (fun _ _ hm' _ _ h => hm' ▸ h) hj)
    · exact activeAt_of_port_mut_some_same portRoom routeRoom slotRoom rule driver portsIn hc hpm rfl

end PollSettleBase

end RouterProofs.Effect.Router
