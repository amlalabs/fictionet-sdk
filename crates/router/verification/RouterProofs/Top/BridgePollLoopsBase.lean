import RouterProofs.Top.BridgeSimpleBounds
import RouterProofs.Top.GlueSettleInv
import RouterProofs.Work.RouterPass
import RouterProofs.Work.RouterPoll
import RouterProofs.Work.RouterSend
import RouterProofs.Work.Header
import RouterProofs.Work.Interface.SourceAndNeighbor

/-! # Counted run helpers and queue/port adapters for poll and send loops

Provides `pollRunPureInv`, `pollRunTickInv`, `pollRunLiftInv`, `pollRunStorageInv`,
`queue_len_val_of_inv`, `validPlace_*_of_run`, `came_drop_of_extends`,
`port_mut_at_port`, and `port_mut_some_link_inv` shared by `Top/BridgePollLoops`
and `Top/BridgePollBounds`. -/

open Aeneas Aeneas.Std Result Counted fictionet_router fictionet_router.interface RouterAccept

open RouterProofs.Effect.Interface (PlacesLinkInv)

set_option autoImplicit false

namespace RouterProofs.Top

section RunHelpers

unseal _root_.Counted.C
attribute [local implicit_reducible] _root_.Counted.C

theorem pollRunPureInv {α : Type _} {a r : α} {c : Nat}
    (h : (_root_.Counted.C.pure a).run = ok (r, c)) : r = a ∧ c = 0 := by
  simp only [_root_.Counted.C.run, _root_.Counted.C.pure, ok.injEq, Prod.mk.injEq] at h
  exact ⟨h.1.symm, h.2.symm⟩

theorem pollRunTickInv {u : PUnit.{1}} {c : Nat}
    (h : _root_.Counted.tick.run = ok (u, c)) : c = 1 := by
  simp only [_root_.Counted.C.run, _root_.Counted.tick, ok.injEq, Prod.mk.injEq] at h
  exact h.2.symm

theorem pollRunLiftInv {α : Type _} {m : Result α} {a : α} {c : Nat}
    (h : (_root_.Counted.lift m).run = ok (a, c)) : m = ok a ∧ c = 0 := by
  simp only [_root_.Counted.C.run, _root_.Counted.lift] at h
  obtain ⟨x, hx, he⟩ := _root_.Counted.bind_ok_inv h
  simp only [ok.injEq, Prod.mk.injEq] at he
  exact ⟨he.1 ▸ hx, he.2.symm⟩

theorem pollRunStorageInv {α : Type _} {m : Result α} {a : α} {c : Nat}
    (h : (_root_.Counted.storage m).run = ok (a, c)) : m = ok a ∧ c = 1 := by
  simp only [_root_.Counted.C.run, _root_.Counted.storage, _root_.Counted.costed] at h
  obtain ⟨x, hx, he⟩ := _root_.Counted.bind_ok_inv h
  simp only [ok.injEq, Prod.mk.injEq] at he
  exact ⟨he.1 ▸ hx, he.2.symm⟩

end RunHelpers

section PollLoopHelpers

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

theorem queue_len_val_of_inv (hSlots : Keeps slotRoom slotsIn)
    {s : router.Router Ports Routes Slots R} (hs : RouterBaseInv portsIn slotsIn slots s)
    {i : Usize} {c : Nat}
    (hrun : (Counted.queue.Queue.len slotRoom s.queue).run = ok (i, c)) :
    i.val = (slotsIn slots).length := by
  have hnat := (Counted.queue.Queue.len.erase slotRoom s.queue i).mpr ⟨c, hrun⟩
  obtain ⟨m, hm, hmv⟩ := Queue.len_spec hSlots s.queue
  obtain rfl : i = m := Library.ok_inj (hnat.symm.trans hm)
  exact hmv.trans hs.slots_len

include driver routeRoom routesIn rule in
theorem validPlace_first_of_run (hPorts : Keeps portRoom portsIn) (hSlots : Keeps slotRoom slotsIn)
    {s : router.Router Ports Routes Slots R} (hs : RouterBaseInv portsIn slotsIn slots s)
    {next : Option queue.Place} {c : Nat}
    (hrun : (Counted.queue.Queue.impl.first slotRoom s.queue).run = ok (next, c)) :
    ∀ p, next = some p → ValidPlace slotsIn s p := by
  obtain ⟨_, _, _, _, hlen0⟩ := Room.all_spec hSlots slots
  have hqc := queueStepContract driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
    hPorts hSlots (numPorts := (portsIn s.table.ports).length)
    (numRoutes := (routesIn s.table.routes).length) hlen0
  obtain ⟨n1, hn1, hvp⟩ := hqc.first s (qStateInv_of_base portsIn routesIn slotsIn slots hs)
  have hnat := (Counted.queue.Queue.impl.first.erase slotRoom s.queue next).mpr ⟨c, hrun⟩
  obtain rfl := Library.ok_inj (hnat.symm.trans hn1)
  exact hvp

theorem validPlace_slot_of_run (hSlots : Keeps slotRoom slotsIn)
    {s : router.Router Ports Routes Slots R} {place : queue.Place}
    (hvp : ValidPlace slotsIn s place)
    {sl : memory.Slot MTU} {c : Nat}
    (hrun : (Counted.queue.Queue.slot slotRoom s.queue place.at).run = ok (sl, c)) :
    (slotsIn s.queue.slots)[place.at.val]? = some sl := by
  obtain ⟨w, _, _, hv, hpin⟩ := hvp
  have hmem : place.at.val ∈ w := by
    cases hpin with | head _ => exact List.mem_cons_self .. | after _ _ => simp
  have hlt := Queue.chain_lt hv.wait_chain _ hmem
  have hspec := Queue.slot_spec hSlots s.queue place.at hlt
  have hnat := (Counted.queue.Queue.slot.erase slotRoom s.queue place.at sl).mpr ⟨c, hrun⟩
  obtain rfl := Library.ok_inj (hnat.symm.trans hspec)
  exact List.getElem?_eq_getElem hlt

include driver routeRoom routesIn rule in
theorem validPlace_after_of_run (hPorts : Keeps portRoom portsIn) (hSlots : Keeps slotRoom slotsIn)
    {s : router.Router Ports Routes Slots R} (hs : RouterBaseInv portsIn slotsIn slots s)
    {place : queue.Place} (hvp : ValidPlace slotsIn s place)
    {next1 : Option queue.Place} {c : Nat}
    (hrun : (Counted.queue.Queue.after slotRoom s.queue place).run = ok (next1, c)) :
    ∀ p, next1 = some p → ValidPlace slotsIn s p := by
  obtain ⟨_, _, _, _, hlen0⟩ := Room.all_spec hSlots slots
  have hqc := queueStepContract driver portRoom routeRoom slotRoom portsIn routesIn slotsIn slots rule
    hPorts hSlots (numPorts := (portsIn s.table.ports).length)
    (numRoutes := (routesIn s.table.routes).length) hlen0
  obtain ⟨n1, hn1, hvp1⟩ := hqc.after s place (qStateInv_of_base portsIn routesIn slotsIn slots hs) hvp
  have hnat := (Counted.queue.Queue.after.erase slotRoom s.queue place next1).mpr ⟨c, hrun⟩
  obtain rfl := Library.ok_inj (hnat.symm.trans hn1)
  exact hvp1

theorem came_drop_of_extends {ps0 ps1 ps2 ps3 : List (Port (Recorded D))} {p L : Nat}
    (h01 : Recording.PortsExtends ps0 ps1)
    (h12 : Recording.PortsExtends ps1 ps2)
    (h23 : Recording.PortsExtends ps2 ps3)
    (hall : ∀ f ∈ (recordAt ps3 p).1.drop (recordAt ps0 p).1.length, f.length ≤ L) :
    ∀ f ∈ (recordAt ps2 p).1.drop (recordAt ps1 p).1.length, f.length ≤ L := by
  obtain ⟨c1, _, h1⟩ := Recording.exists_passed_of_portsExtends h01
  obtain ⟨c2, _, h2⟩ := Recording.exists_passed_of_portsExtends h12
  obtain ⟨c3, _, h3⟩ := Recording.exists_passed_of_portsExtends h23
  have h1' : (recordAt ps1 p).1 = (recordAt ps0 p).1 ++ c1 p := congrArg Prod.fst (h1 p)
  have h2' : (recordAt ps2 p).1 = (recordAt ps1 p).1 ++ c2 p := congrArg Prod.fst (h2 p)
  have h3' : (recordAt ps3 p).1 = (recordAt ps2 p).1 ++ c3 p := congrArg Prod.fst (h3 p)
  intro f hf
  rw [h2', List.drop_left] at hf
  apply hall f
  rw [h3', h2', h1', List.append_assoc, List.append_assoc, List.drop_left]
  exact List.mem_append_right _ (List.mem_append_left _ hf)

theorem port_mut_at_port (hPorts : Keeps portRoom portsIn)
    (t : table.Table Ports Routes) (port : Usize)
    {o : Option (interface.Used (Recorded D))}
    {back : Option (interface.Used (Recorded D)) → table.Table Ports Routes}
    (hpm : table.Table.port_mut portRoom routeRoom t port = ok (o, back)) :
    o = ((portsIn t.ports)[port.val]?).bind (·.used) ∧
    ∀ o', ((portsIn (back o').ports)[port.val]?).bind (·.used) =
      match o with
      | none => none
      | some u => some (o'.getD u) := by
  obtain ⟨sl, _, cur, _, _, hslVal, hat_ok, hpm0, hpm_back⟩ :=
    Table.port_mut_spec hPorts routeRoom t port (fun sl' => at_mut_len_ok sl' port)
  obtain ⟨hcurEq, hbackEq⟩ := Library.ok_pair_inj (hpm.symm.trans hpm0)
  obtain ⟨c1, b1, hok1, hc1, hb1⟩ := Effect.Interface.at_mut_ok sl port
  obtain ⟨hc1Eq, hb1Eq⟩ := Library.ok_pair_inj (hat_ok.symm.trans hok1)
  have ho : o = ((portsIn t.ports)[port.val]?).bind (·.used) := by
    rw [hcurEq, hc1Eq, hc1, hslVal]
  refine ⟨ho, fun o' => ?_⟩
  have hports' : portsIn (back o').ports = (b1 o').val := by
    rw [hbackEq, ← hb1Eq]; exact (hpm_back o').1
  rw [hports', (hb1 o').2.1, hslVal]
  cases hg : (portsIn t.ports)[port.val]? with
  | none =>
    rw [hg] at ho
    cases o with
    | none => rfl
    | some _ => cases ho
  | some pt =>
    rw [hg, Option.bind_some] at ho
    cases hpt : pt.used with
    | none =>
      rw [hpt] at ho
      cases o with
      | none => simp [hpt]
      | some _ => cases ho
    | some u =>
      rw [hpt] at ho
      cases o with
      | none => cases ho
      | some u' =>
        obtain rfl := Option.some.inj ho
        simp [hpt]

theorem port_mut_some_link_inv (hPorts : Keeps portRoom portsIn)
    {s : router.Router Ports Routes Slots R} (hs : RouterBaseInv portsIn slotsIn slots s)
    {port : Usize} {used : interface.Used (Recorded D)}
    {back : Option (interface.Used (Recorded D)) → table.Table Ports Routes}
    (hpm : table.Table.port_mut portRoom routeRoom s.table port = ok (some used, back)) :
    PlacesLinkInv used.link := by
  have hcur := (port_mut_at_port portRoom routeRoom portsIn hPorts s.table port hpm).1
  cases hg : (portsIn s.table.ports)[port.val]? with
  | none => rw [hg] at hcur; cases hcur
  | some prt =>
    rw [hg, Option.bind_some] at hcur
    exact (hs.ports_inv prt (List.mem_of_getElem? hg) used hcur.symm).2

theorem port_mut_some_extra_inv (hPorts : Keeps portRoom portsIn)
    {s : router.Router Ports Routes Slots R}
    (hex : ∀ p ∈ portsIn s.table.ports, ∀ u, p.used = some u → ExtraSettleInv u.link)
    {port : Usize} {used : interface.Used (Recorded D)}
    {back : Option (interface.Used (Recorded D)) → table.Table Ports Routes}
    (hpm : table.Table.port_mut portRoom routeRoom s.table port = ok (some used, back)) :
    ExtraSettleInv used.link := by
  have hcur := (port_mut_at_port portRoom routeRoom portsIn hPorts s.table port hpm).1
  cases hg : (portsIn s.table.ports)[port.val]? with
  | none => rw [hg] at hcur; cases hcur
  | some prt =>
    rw [hg, Option.bind_some] at hcur
    exact hex prt (List.mem_of_getElem? hg) used hcur.symm

end PollLoopHelpers

end RouterProofs.Top
